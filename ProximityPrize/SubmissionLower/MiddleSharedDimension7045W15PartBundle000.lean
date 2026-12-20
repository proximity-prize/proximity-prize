import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15GeometryArithmetic7045_0_0 : triRankChunk 203 89 89 42 70 207 0 = 766561 := by decide +kernel
private theorem w15GeometryArithmetic7045_0_1 : triRankChunk 203 89 89 42 70 137 766561 = 6336189 := by decide +kernel
private theorem w15GeometryArithmetic7045_0_2 : triRankChunk 203 89 89 42 70 67 6336189 = 20741221 := by decide +kernel
private theorem w15GeometryArithmetic7045_0_3 : triRankChunk 203 89 89 42 67 0 20741221 = 28224355 := by decide +kernel
theorem w15GeometryArithmetic7045_0 : triRankFastB 203 276 89 89 42 = 28224355 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_0_0]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_0_1]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_0_2]
  exact w15GeometryArithmetic7045_0_3

private def cML_w15GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061, 2063]
private def rIL_w15GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022]
private theorem cMF_w15GeometryArithmetic7045_1 : cFastB 89 89 42 365 89 89 = 2064 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_1 : Nat.sqrt 2064 = 45 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_1 : buildCMid 89 89 42 365 (nmin (276 + 1) 89) 0 = cML_w15GeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_1 : buildRInf 1 2064 200 1 = rIL_w15GeometryArithmetic7045_1 := by decide +kernel
private theorem w15GeometryArithmetic7045_1_0 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 428 0 0 = (456232, 1744812) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_1 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 402 456232 1744812 = (3213324, 19323951) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_2 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 376 3213324 19323951 = (10048649, 82755915) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_3 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 350 10048649 82755915 = (21261105, 233604289) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_4 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 324 21261105 233604289 = (32384060, 515334725) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_5 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 298 32384060 515334725 = (42473584, 960592998) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_6 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 272 42473584 960592998 = (51255285, 1559479602) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_7 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 246 51255285 1559479602 = (58645239, 2254040092) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_8 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 220 58645239 2254040092 = (64639929, 2972202446) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_9 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 194 64639929 2972202446 = (69239355, 3641412936) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_10 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 168 69239355 3641412936 = (72444102, 4189226644) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_11 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 142 72444102 4189226644 = (74303505, 4553491898) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_12 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 116 74303505 4553491898 = (75054944, 4719361017) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_13 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 90 75054944 4719361017 = (75164180, 4746174016) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_14 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 64 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_15 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 38 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_16 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 26 12 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
private theorem w15GeometryArithmetic7045_1_17 : pluckerChunk 276 89 89 42 365 1 45 cML_w15GeometryArithmetic7045_1 rIL_w15GeometryArithmetic7045_1 2064 12 0 75164180 4746174016 = (75164180, 4746174016) := by decide +kernel
theorem w15GeometryArithmetic7045_1 : pluckerUGFast 276 89 89 42 365 1 = (75164180, 4746174016) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_1 root_w15GeometryArithmetic7045_1 cm_w15GeometryArithmetic7045_1 rl_w15GeometryArithmetic7045_1
  rw [show 89 + 365 = 26 + 428 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_0]
  rw [show 428 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_1]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_2]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_3]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_4]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_5]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_6]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_7]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_8]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_9]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_10]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_11]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_12]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_13]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_14]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_15]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_1_16]
  exact w15GeometryArithmetic7045_1_17

private theorem w15GeometryArithmetic7045_2_0 : triRankChunk 208 91 91 43 70 214 0 = 770649 := by decide +kernel
private theorem w15GeometryArithmetic7045_2_1 : triRankChunk 208 91 91 43 70 144 770649 = 6414955 := by decide +kernel
private theorem w15GeometryArithmetic7045_2_2 : triRankChunk 208 91 91 43 70 74 6414955 = 21314615 := by decide +kernel
private theorem w15GeometryArithmetic7045_2_3 : triRankChunk 208 91 91 43 70 4 21314615 = 30965990 := by decide +kernel
private theorem w15GeometryArithmetic7045_2_4 : triRankChunk 208 91 91 43 4 0 30965990 = 30970105 := by decide +kernel
theorem w15GeometryArithmetic7045_2 : triRankFastB 208 283 91 91 43 = 30970105 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 70 + 214 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_2_0]
  rw [show 214 = 70 + 144 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_2_1]
  rw [show 144 = 70 + 74 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_2_2]
  rw [show 74 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_2_3]
  exact w15GeometryArithmetic7045_2_4

private def cML_w15GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1253, 1295, 1336, 1376, 1415, 1453, 1490, 1526, 1561, 1595, 1628, 1660, 1691, 1721, 1750, 1778, 1805, 1831, 1856, 1880, 1903, 1925, 1946, 1966, 1985, 2003, 2020, 2036, 2051, 2065, 2078, 2090, 2101, 2111, 2120, 2128, 2135, 2141, 2146, 2150, 2153, 2155]
private def rIL_w15GeometryArithmetic7045_3 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153]
private theorem cMF_w15GeometryArithmetic7045_3 : cFastB 91 91 43 374 91 91 = 2156 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_3 : Nat.sqrt 2156 = 46 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_3 : buildCMid 91 91 43 374 (nmin (283 + 1) 91) 0 = cML_w15GeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_3 : buildRInf 2 2156 200 1 = rIL_w15GeometryArithmetic7045_3 := by decide +kernel
private theorem w15GeometryArithmetic7045_3_0 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 439 0 0 = (466606, 2250982) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_1 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 413 466606 2250982 = (3289842, 23070579) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_2 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 387 3289842 23070579 = (10299809, 95098310) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_3 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 361 10299809 95098310 = (22083477, 262628066) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_4 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 335 22083477 262628066 = (34007271, 571492630) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_5 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 309 34007271 571492630 = (44853187, 1056169467) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_6 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 283 44853187 1056169467 = (54337939, 1707471847) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_7 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 257 54337939 1707471847 = (62369937, 2466060041) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_8 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 231 62369937 2466060041 = (68944479, 3256815019) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_9 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 205 68944479 3256815019 = (74061565, 4003949069) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_10 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 179 74061565 4003949069 = (77721233, 4631681547) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_11 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 153 77721233 4631681547 = (79953684, 5070601320) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_12 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 127 79953684 5070601320 = (80960547, 5293576916) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_13 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 101 80960547 5293576916 = (81172434, 5345823231) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_14 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 75 81172434 5345823231 = (81173395, 5346086935) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_15 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 49 81173395 5346086935 = (81173395, 5346086935) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_16 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 26 23 81173395 5346086935 = (81173395, 5346086935) := by decide +kernel
private theorem w15GeometryArithmetic7045_3_17 : pluckerChunk 283 91 91 43 374 2 46 cML_w15GeometryArithmetic7045_3 rIL_w15GeometryArithmetic7045_3 2156 23 0 81173395 5346086935 = (81173395, 5346086935) := by decide +kernel
theorem w15GeometryArithmetic7045_3 : pluckerUGFast 283 91 91 43 374 2 = (81173395, 5346086935) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_3 root_w15GeometryArithmetic7045_3 cm_w15GeometryArithmetic7045_3 rl_w15GeometryArithmetic7045_3
  rw [show 91 + 374 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_0]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_1]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_2]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_3]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_4]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_5]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_6]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_7]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_8]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_9]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_10]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_11]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_12]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_13]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_14]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_15]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_3_16]
  exact w15GeometryArithmetic7045_3_17

private theorem w15GeometryArithmetic7045_4_0 : triRankChunk 330 145 145 68 70 380 0 = 1239525 := by decide +kernel
private theorem w15GeometryArithmetic7045_4_1 : triRankChunk 330 145 145 68 70 310 1239525 = 9796675 := by decide +kernel
private theorem w15GeometryArithmetic7045_4_2 : triRankChunk 330 145 145 68 70 240 9796675 = 33997530 := by decide +kernel
private theorem w15GeometryArithmetic7045_4_3 : triRankChunk 330 145 145 68 70 170 33997530 = 81419646 := by decide +kernel
private theorem w15GeometryArithmetic7045_4_4 : triRankChunk 330 145 145 68 70 100 81419646 = 151521231 := by decide +kernel
private theorem w15GeometryArithmetic7045_4_5 : triRankChunk 330 145 145 68 70 30 151521231 = 192125160 := by decide +kernel
private theorem w15GeometryArithmetic7045_4_6 : triRankChunk 330 145 145 68 30 0 192125160 = 193654080 := by decide +kernel
theorem w15GeometryArithmetic7045_4 : triRankFastB 330 449 145 145 68 = 193654080 := by
  apply triRankFastB_of_chunk
  rw [show 449 + 1 = 70 + 380 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_4_0]
  rw [show 380 = 70 + 310 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_4_1]
  rw [show 310 = 70 + 240 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_4_2]
  rw [show 240 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_4_3]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_4_4]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_4_5]
  exact w15GeometryArithmetic7045_4_6

private def cML_w15GeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2967, 3036, 3104, 3171, 3237, 3302, 3366, 3429, 3491, 3552, 3612, 3671, 3729, 3786, 3842, 3897, 3951, 4004, 4056, 4107, 4157, 4206, 4254, 4301, 4347, 4392, 4436, 4479, 4521, 4562, 4602, 4641, 4679, 4716, 4752, 4787, 4821, 4854, 4886, 4917, 4947, 4976, 5004, 5031, 5057, 5082, 5106, 5129, 5151, 5172, 5192, 5211, 5229, 5246, 5262, 5277, 5291, 5304, 5316, 5327, 5337, 5346, 5354, 5361, 5367, 5372, 5376, 5379, 5381]
private def rIL_w15GeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792, 4862, 4933, 5004, 5076, 5148, 5221, 5294, 5368]
private theorem cMF_w15GeometryArithmetic7045_5 : cFastB 145 145 68 594 145 145 = 5382 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_5 : Nat.sqrt 5382 = 73 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_5 : buildCMid 145 145 68 594 (nmin (449 + 1) 145) 0 = cML_w15GeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_5 : buildRInf 8 5382 200 1 = rIL_w15GeometryArithmetic7045_5 := by decide +kernel
private theorem w15GeometryArithmetic7045_5_0 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 713 0 0 = (743246, 8042138) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_1 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 687 743246 8042138 = (5330322, 69273951) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_2 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 661 5330322 69273951 = (16997409, 258249324) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_3 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 635 16997409 258249324 = (38561793, 671287824) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_4 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 609 38561793 671287824 = (72421866, 1422403784) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_5 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 583 72421866 1422403784 = (119055370, 2637646417) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_6 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 557 119055370 2637646417 = (166669661, 4430807080) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_7 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 531 166669661 4430807080 = (211857379, 6900322979) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_8 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 505 211857379 6900322979 = (254048486, 10095118701) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_9 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 479 254048486 10095118701 = (292839614, 13965870116) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_10 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 453 292839614 13965870116 = (328031518, 18378876085) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_11 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 427 328031518 18378876085 = (359585378, 23153807740) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_12 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 401 359585378 23153807740 = (387501006, 28101513503) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_13 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 375 387501006 28101513503 = (411778402, 33032805310) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_14 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 349 411778402 33032805310 = (432417566, 37758495097) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_15 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 323 432417566 37758495097 = (449418498, 42089394800) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_16 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 297 449418498 42089394800 = (462781198, 45836316355) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_17 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 271 462781198 45836316355 = (472534036, 48819166508) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_18 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 245 472534036 48819166508 = (478921872, 50934640338) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_19 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 219 478921872 50934640338 = (482445496, 52192109194) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_20 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 193 482445496 52192109194 = (483834312, 52725287430) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_21 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 167 483834312 52725287430 = (484046212, 52812628998) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_22 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 141 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_23 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 115 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_24 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 89 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_25 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 63 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_26 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 37 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_27 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 26 11 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
private theorem w15GeometryArithmetic7045_5_28 : pluckerChunk 449 145 145 68 594 8 73 cML_w15GeometryArithmetic7045_5 rIL_w15GeometryArithmetic7045_5 5382 11 0 484046212 52812628998 = (484046212, 52812628998) := by decide +kernel
theorem w15GeometryArithmetic7045_5 : pluckerUGFast 449 145 145 68 594 8 = (484046212, 52812628998) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_5 root_w15GeometryArithmetic7045_5 cm_w15GeometryArithmetic7045_5 rl_w15GeometryArithmetic7045_5
  rw [show 145 + 594 = 26 + 713 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_0]
  rw [show 713 = 26 + 687 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_1]
  rw [show 687 = 26 + 661 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_2]
  rw [show 661 = 26 + 635 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_3]
  rw [show 635 = 26 + 609 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_4]
  rw [show 609 = 26 + 583 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_5]
  rw [show 583 = 26 + 557 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_6]
  rw [show 557 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_7]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_8]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_9]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_10]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_11]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_12]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_13]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_14]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_15]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_16]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_17]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_18]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_19]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_20]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_21]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_22]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_23]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_24]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_25]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_26]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_5_27]
  exact w15GeometryArithmetic7045_5_28

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15GeometryArithmetic7045_6_0 : triRankChunk 330 146 146 68 70 380 0 = 1289581 := by decide +kernel
private theorem w15GeometryArithmetic7045_6_1 : triRankChunk 330 146 146 68 70 310 1289581 = 10025542 := by decide +kernel
private theorem w15GeometryArithmetic7045_6_2 : triRankChunk 330 146 146 68 70 240 10025542 = 34590660 := by decide +kernel
private theorem w15GeometryArithmetic7045_6_3 : triRankChunk 330 146 146 68 70 170 34590660 = 82629220 := by decide +kernel
private theorem w15GeometryArithmetic7045_6_4 : triRankChunk 330 146 146 68 70 100 82629220 = 153442655 := by decide +kernel
private theorem w15GeometryArithmetic7045_6_5 : triRankChunk 330 146 146 68 70 30 153442655 = 194106798 := by decide +kernel
private theorem w15GeometryArithmetic7045_6_6 : triRankChunk 330 146 146 68 30 0 194106798 = 195635718 := by decide +kernel
theorem w15GeometryArithmetic7045_6 : triRankFastB 330 449 146 146 68 = 195635718 := by
  apply triRankFastB_of_chunk
  rw [show 449 + 1 = 70 + 380 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_6_0]
  rw [show 380 = 70 + 310 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_6_1]
  rw [show 310 = 70 + 240 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_6_2]
  rw [show 240 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_6_3]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_6_4]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_6_5]
  exact w15GeometryArithmetic7045_6_6

private def cML_w15GeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2967, 3036, 3105, 3173, 3240, 3306, 3371, 3435, 3498, 3560, 3621, 3681, 3740, 3798, 3855, 3911, 3966, 4020, 4073, 4125, 4176, 4226, 4275, 4323, 4370, 4416, 4461, 4505, 4548, 4590, 4631, 4671, 4710, 4748, 4785, 4821, 4856, 4890, 4923, 4955, 4986, 5016, 5045, 5073, 5100, 5126, 5151, 5175, 5198, 5220, 5241, 5261, 5280, 5298, 5315, 5331, 5346, 5360, 5373, 5385, 5396, 5406, 5415, 5423, 5430, 5436, 5441, 5445, 5448, 5450]
private def rIL_w15GeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415]
private theorem cMF_w15GeometryArithmetic7045_7 : cFastB 146 146 68 595 146 146 = 5451 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_7 : Nat.sqrt 5451 = 73 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_7 : buildCMid 146 146 68 595 (nmin (449 + 1) 146) 0 = cML_w15GeometryArithmetic7045_7 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_7 : buildRInf 9 5451 200 1 = rIL_w15GeometryArithmetic7045_7 := by decide +kernel
private theorem w15GeometryArithmetic7045_7_0 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 715 0 0 = (741517, 8764958) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_1 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 689 741517 8764958 = (5317569, 74426118) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_2 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 663 5317569 74426118 = (16955549, 274571422) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_3 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 637 16955549 274571422 = (38463955, 708059436) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_4 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 611 38463955 708059436 = (72232391, 1490948436) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_5 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 585 72232391 1490948436 = (118963031, 2750990285) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_6 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 559 118963031 2750990285 = (166994378, 4602112251) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_7 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 533 166994378 4602112251 = (212539072, 7140641858) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_8 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 507 212539072 7140641858 = (255029951, 10410179354) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_9 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 481 255029951 10410179354 = (294070954, 14355536233) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_10 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 455 294070954 14355536233 = (329464433, 18839541563) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_11 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 429 329464433 18839541563 = (361173162, 23678985133) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_12 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 403 361173162 23678985133 = (389197015, 28682277583) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_13 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 377 389197015 28682277583 = (413535992, 33657805361) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_14 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 351 413535992 33657805361 = (434190093, 38413954915) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_15 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 325 434190093 38413954915 = (451159318, 42759112693) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_16 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 299 451159318 42759112693 = (464443668, 46501665439) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_17 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 273 464443668 46501665439 = (474076711, 49460788226) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_18 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 247 474076711 49460788226 = (480325993, 51539046697) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_19 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 221 480325993 51539046697 = (483718668, 52754847586) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_20 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 195 483718668 52754847586 = (485010504, 53252974926) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_21 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 169 485010504 53252974926 = (485185718, 53325496412) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_22 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 143 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_23 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 117 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_24 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 91 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_25 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 65 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_26 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 39 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_27 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 26 13 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
private theorem w15GeometryArithmetic7045_7_28 : pluckerChunk 449 146 146 68 595 9 73 cML_w15GeometryArithmetic7045_7 rIL_w15GeometryArithmetic7045_7 5451 13 0 485185718 53325496412 = (485185718, 53325496412) := by decide +kernel
theorem w15GeometryArithmetic7045_7 : pluckerUGFast 449 146 146 68 595 9 = (485185718, 53325496412) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_7 root_w15GeometryArithmetic7045_7 cm_w15GeometryArithmetic7045_7 rl_w15GeometryArithmetic7045_7
  rw [show 146 + 595 = 26 + 715 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_0]
  rw [show 715 = 26 + 689 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_1]
  rw [show 689 = 26 + 663 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_2]
  rw [show 663 = 26 + 637 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_3]
  rw [show 637 = 26 + 611 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_4]
  rw [show 611 = 26 + 585 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_5]
  rw [show 585 = 26 + 559 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_6]
  rw [show 559 = 26 + 533 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_7]
  rw [show 533 = 26 + 507 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_8]
  rw [show 507 = 26 + 481 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_9]
  rw [show 481 = 26 + 455 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_10]
  rw [show 455 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_11]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_12]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_13]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_14]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_15]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_16]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_17]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_18]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_19]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_20]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_21]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_22]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_23]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_24]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_25]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_26]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_7_27]
  exact w15GeometryArithmetic7045_7_28

private theorem w15GeometryArithmetic7045_8_0 : triRankChunk 340 153 153 71 70 392 0 = 1565199 := by decide +kernel
private theorem w15GeometryArithmetic7045_8_1 : triRankChunk 340 153 153 71 70 322 1565199 = 11321756 := by decide +kernel
private theorem w15GeometryArithmetic7045_8_2 : triRankChunk 340 153 153 71 70 252 11321756 = 38059337 := by decide +kernel
private theorem w15GeometryArithmetic7045_8_3 : triRankChunk 340 153 153 71 70 182 38059337 = 89993073 := by decide +kernel
private theorem w15GeometryArithmetic7045_8_4 : triRankChunk 340 153 153 71 70 112 89993073 = 168247655 := by decide +kernel
private theorem w15GeometryArithmetic7045_8_5 : triRankChunk 340 153 153 71 70 42 168247655 = 222089410 := by decide +kernel
private theorem w15GeometryArithmetic7045_8_6 : triRankChunk 340 153 153 71 42 0 222089410 = 226185117 := by decide +kernel
theorem w15GeometryArithmetic7045_8 : triRankFastB 340 461 153 153 71 = 226185117 := by
  apply triRankFastB_of_chunk
  rw [show 461 + 1 = 70 + 392 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_8_0]
  rw [show 392 = 70 + 322 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_8_1]
  rw [show 322 = 70 + 252 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_8_2]
  rw [show 252 = 70 + 182 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_8_3]
  rw [show 182 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_8_4]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_8_5]
  exact w15GeometryArithmetic7045_8_6

private def cML_w15GeometryArithmetic7045_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2700, 2772, 2844, 2916, 2988, 3060, 3132, 3204, 3276, 3348, 3420, 3491, 3561, 3630, 3698, 3765, 3831, 3896, 3960, 4023, 4085, 4146, 4206, 4265, 4323, 4380, 4436, 4491, 4545, 4598, 4650, 4701, 4751, 4800, 4848, 4895, 4941, 4986, 5030, 5073, 5115, 5156, 5196, 5235, 5273, 5310, 5346, 5381, 5415, 5448, 5480, 5511, 5541, 5570, 5598, 5625, 5651, 5676, 5700, 5723, 5745, 5766, 5786, 5805, 5823, 5840, 5856, 5871, 5885, 5898, 5910, 5921, 5931, 5940, 5948, 5955, 5961, 5966, 5970, 5973, 5975]
private def rIL_w15GeometryArithmetic7045_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091, 5164, 5237, 5311, 5385, 5460, 5535, 5611, 5687, 5764, 5841, 5919]
private theorem cMF_w15GeometryArithmetic7045_9 : cFastB 153 153 71 614 153 153 = 5976 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_9 : Nat.sqrt 5976 = 77 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_9 : buildCMid 153 153 71 614 (nmin (461 + 1) 153) 0 = cML_w15GeometryArithmetic7045_9 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_9 : buildRInf 10 5976 200 1 = rIL_w15GeometryArithmetic7045_9 := by decide +kernel
private theorem w15GeometryArithmetic7045_9_0 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 741 0 0 = (760536, 9750180) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_1 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 715 760536 9750180 = (5457852, 81843675) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_2 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 689 5457852 81843675 = (17416009, 299415852) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_3 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 663 17416009 299415852 = (39540173, 767291600) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_4 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 637 39540173 767291600 = (74316616, 1607914406) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_5 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 611 74316616 1607914406 = (123660247, 2957111163) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_6 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 585 123660247 2957111163 = (177969018, 4941379900) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_7 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 559 177969018 4941379900 = (229725460, 7665735908) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_8 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 533 229725460 7665735908 = (278313901, 11196598048) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_9 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 507 278313901 11196598048 = (323248968, 15505966446) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_10 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 481 323248968 15505966446 = (364246934, 20470349709) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_11 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 455 364246934 20470349709 = (401209522, 25903582995) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_12 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 429 401209522 25903582995 = (434132334, 31596503033) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_13 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 403 434132334 31596503033 = (463015370, 37339041471) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_14 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 377 463015370 37339041471 = (487858630, 42921129957) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_15 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 351 487858630 42921129957 = (508662114, 48132700139) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_16 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 325 508662114 48132700139 = (525425822, 52763683665) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_17 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 299 525425822 52763683665 = (538154904, 56605643642) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_18 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 273 538154904 56605643642 = (547001209, 59500475103) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_19 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 247 547001209 59500475103 = (552407350, 61407749598) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_20 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 221 552407350 61407749598 = (555050003, 62409927788) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_21 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 195 555050003 62409927788 = (555834332, 62729603110) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_22 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 169 555834332 62729603110 = (555875023, 62747374683) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_23 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 143 555875023 62747374683 = (555875023, 62747374683) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_24 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 117 555875023 62747374683 = (555875023, 62747374683) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_25 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 91 555875023 62747374683 = (555875023, 62747374683) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_26 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 65 555875023 62747374683 = (555875023, 62747374683) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_27 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 39 555875023 62747374683 = (555875023, 62747374683) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_28 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 26 13 555875023 62747374683 = (555875023, 62747374683) := by decide +kernel
private theorem w15GeometryArithmetic7045_9_29 : pluckerChunk 461 153 153 71 614 10 77 cML_w15GeometryArithmetic7045_9 rIL_w15GeometryArithmetic7045_9 5976 13 0 555875023 62747374683 = (555875023, 62747374683) := by decide +kernel
theorem w15GeometryArithmetic7045_9 : pluckerUGFast 461 153 153 71 614 10 = (555875023, 62747374683) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_9 root_w15GeometryArithmetic7045_9 cm_w15GeometryArithmetic7045_9 rl_w15GeometryArithmetic7045_9
  rw [show 153 + 614 = 26 + 741 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_0]
  rw [show 741 = 26 + 715 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_1]
  rw [show 715 = 26 + 689 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_2]
  rw [show 689 = 26 + 663 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_3]
  rw [show 663 = 26 + 637 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_4]
  rw [show 637 = 26 + 611 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_5]
  rw [show 611 = 26 + 585 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_6]
  rw [show 585 = 26 + 559 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_7]
  rw [show 559 = 26 + 533 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_8]
  rw [show 533 = 26 + 507 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_9]
  rw [show 507 = 26 + 481 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_10]
  rw [show 481 = 26 + 455 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_11]
  rw [show 455 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_12]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_13]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_14]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_15]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_16]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_17]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_18]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_19]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_20]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_21]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_22]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_23]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_24]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_25]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_26]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_27]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_9_28]
  exact w15GeometryArithmetic7045_9_29

private theorem w15GeometryArithmetic7045_10_0 : triRankChunk 304 136 136 64 70 344 0 = 1284075 := by decide +kernel
private theorem w15GeometryArithmetic7045_10_1 : triRankChunk 304 136 136 64 70 274 1284075 = 9786450 := by decide +kernel
private theorem w15GeometryArithmetic7045_10_2 : triRankChunk 304 136 136 64 70 204 9786450 = 33333141 := by decide +kernel
private theorem w15GeometryArithmetic7045_10_3 : triRankChunk 304 136 136 64 70 134 33333141 = 78366126 := by decide +kernel
private theorem w15GeometryArithmetic7045_10_4 : triRankChunk 304 136 136 64 70 64 78366126 = 132236530 := by decide +kernel
private theorem w15GeometryArithmetic7045_10_5 : triRankChunk 304 136 136 64 64 0 132236530 = 143985410 := by decide +kernel
theorem w15GeometryArithmetic7045_10 : triRankFastB 304 413 136 136 64 = 143985410 := by
  apply triRankFastB_of_chunk
  rw [show 413 + 1 = 70 + 344 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_10_0]
  rw [show 344 = 70 + 274 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_10_1]
  rw [show 274 = 70 + 204 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_10_2]
  rw [show 204 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_10_3]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_10_4]
  exact w15GeometryArithmetic7045_10_5

private def cML_w15GeometryArithmetic7045_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2729, 2792, 2854, 2915, 2975, 3034, 3092, 3149, 3205, 3260, 3314, 3367, 3419, 3470, 3520, 3569, 3617, 3664, 3710, 3755, 3799, 3842, 3884, 3925, 3965, 4004, 4042, 4079, 4115, 4150, 4184, 4217, 4249, 4280, 4310, 4339, 4367, 4394, 4420, 4445, 4469, 4492, 4514, 4535, 4555, 4574, 4592, 4609, 4625, 4640, 4654, 4667, 4679, 4690, 4700, 4709, 4717, 4724, 4730, 4735, 4739, 4742, 4744]
private def rIL_w15GeometryArithmetic7045_11 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743]
private theorem cMF_w15GeometryArithmetic7045_11 : cFastB 136 136 64 549 136 136 = 4745 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_11 : Nat.sqrt 4745 = 68 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_11 : buildCMid 136 136 64 549 (nmin (413 + 1) 136) 0 = cML_w15GeometryArithmetic7045_11 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_11 : buildRInf 3 4745 200 1 = rIL_w15GeometryArithmetic7045_11 := by decide +kernel
private theorem w15GeometryArithmetic7045_11_0 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 659 0 0 = (689647, 4014296) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_1 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 633 689647 4014296 = (4934979, 39471594) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_2 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 607 4934979 39471594 = (15699749, 160113598) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_3 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 581 15699749 160113598 = (35528815, 441181116) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_4 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 555 35528815 441181116 = (66548141, 975343170) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_5 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 529 66548141 975343170 = (106135432, 1865136752) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_6 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 503 106135432 1865136752 = (144558008, 3206121164) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_7 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 477 144558008 3206121164 = (180862709, 5082153208) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_8 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 451 180862709 5082153208 = (214512521, 7532319195) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_9 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 425 214512521 7532319195 = (245131794, 10506530313) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_10 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 399 245131794 10506530313 = (272562967, 13876800876) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_11 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 373 272562967 13876800876 = (296786530, 17480256641) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_12 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 347 296786530 17480256641 = (317802473, 21150103042) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_13 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 321 317802473 21150103042 = (335610796, 24719543839) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_14 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 295 335610796 24719543839 = (350211499, 28021782792) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_15 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 269 350211499 28021782792 = (361604662, 30890045021) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_16 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 243 361604662 30890045021 = (369828176, 33168612837) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_17 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 217 369828176 33168612837 = (375107879, 34764455880) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_18 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 191 375107879 34764455880 = (377900747, 35680009831) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_19 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 165 377900747 35680009831 = (378892244, 36031760435) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_20 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 139 378892244 36031760435 = (378994951, 36071041510) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_21 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 113 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_22 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 87 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_23 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 61 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_24 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 35 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_25 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 26 9 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem w15GeometryArithmetic7045_11_26 : pluckerChunk 413 136 136 64 549 3 68 cML_w15GeometryArithmetic7045_11 rIL_w15GeometryArithmetic7045_11 4745 9 0 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
theorem w15GeometryArithmetic7045_11 : pluckerUGFast 413 136 136 64 549 3 = (378994951, 36071041510) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_11 root_w15GeometryArithmetic7045_11 cm_w15GeometryArithmetic7045_11 rl_w15GeometryArithmetic7045_11
  rw [show 136 + 549 = 26 + 659 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_0]
  rw [show 659 = 26 + 633 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_1]
  rw [show 633 = 26 + 607 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_2]
  rw [show 607 = 26 + 581 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_3]
  rw [show 581 = 26 + 555 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_4]
  rw [show 555 = 26 + 529 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_5]
  rw [show 529 = 26 + 503 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_6]
  rw [show 503 = 26 + 477 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_7]
  rw [show 477 = 26 + 451 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_8]
  rw [show 451 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_9]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_10]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_11]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_12]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_13]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_14]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_15]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_16]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_17]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_18]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_19]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_20]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_21]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_22]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_23]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_24]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_11_25]
  exact w15GeometryArithmetic7045_11_26

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15GeometryArithmetic7045_12_0 : triRankChunk 64 27 27 12 70 18 0 = 235700 := by decide +kernel
private theorem w15GeometryArithmetic7045_12_1 : triRankChunk 64 27 27 12 18 0 235700 = 292256 := by decide +kernel
theorem w15GeometryArithmetic7045_12 : triRankFastB 64 87 27 27 12 = 292256 := by
  apply triRankFastB_of_chunk
  rw [show 87 + 1 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_12_0]
  exact w15GeometryArithmetic7045_12_1

private def cML_w15GeometryArithmetic7045_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w15GeometryArithmetic7045_13 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195]
private theorem cMF_w15GeometryArithmetic7045_13 : cFastB 27 27 12 114 27 27 = 208 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_13 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_13 : buildCMid 27 27 12 114 (nmin (87 + 1) 27) 0 = cML_w15GeometryArithmetic7045_13 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_13 : buildRInf 4 208 200 1 = rIL_w15GeometryArithmetic7045_13 := by decide +kernel
private theorem w15GeometryArithmetic7045_13_0 : pluckerChunk 87 27 27 12 114 4 14 cML_w15GeometryArithmetic7045_13 rIL_w15GeometryArithmetic7045_13 208 26 115 0 0 = (124264, 851556) := by decide +kernel
private theorem w15GeometryArithmetic7045_13_1 : pluckerChunk 87 27 27 12 114 4 14 cML_w15GeometryArithmetic7045_13 rIL_w15GeometryArithmetic7045_13 208 26 89 124264 851556 = (431178, 6033613) := by decide +kernel
private theorem w15GeometryArithmetic7045_13_2 : pluckerChunk 87 27 27 12 114 4 14 cML_w15GeometryArithmetic7045_13 rIL_w15GeometryArithmetic7045_13 208 26 63 431178 6033613 = (601374, 13063519) := by decide +kernel
private theorem w15GeometryArithmetic7045_13_3 : pluckerChunk 87 27 27 12 114 4 14 cML_w15GeometryArithmetic7045_13 rIL_w15GeometryArithmetic7045_13 208 26 37 601374 13063519 = (640057, 15516111) := by decide +kernel
private theorem w15GeometryArithmetic7045_13_4 : pluckerChunk 87 27 27 12 114 4 14 cML_w15GeometryArithmetic7045_13 rIL_w15GeometryArithmetic7045_13 208 26 11 640057 15516111 = (640057, 15516111) := by decide +kernel
private theorem w15GeometryArithmetic7045_13_5 : pluckerChunk 87 27 27 12 114 4 14 cML_w15GeometryArithmetic7045_13 rIL_w15GeometryArithmetic7045_13 208 11 0 640057 15516111 = (640057, 15516111) := by decide +kernel
theorem w15GeometryArithmetic7045_13 : pluckerUGFast 87 27 27 12 114 4 = (640057, 15516111) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_13 root_w15GeometryArithmetic7045_13 cm_w15GeometryArithmetic7045_13 rl_w15GeometryArithmetic7045_13
  rw [show 27 + 114 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_13_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_13_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_13_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_13_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_13_4]
  exact w15GeometryArithmetic7045_13_5

private theorem w15GeometryArithmetic7045_14_0 : triRankChunk 153 66 66 29 70 139 0 = 557369 := by decide +kernel
private theorem w15GeometryArithmetic7045_14_1 : triRankChunk 153 66 66 29 70 69 557369 = 4617840 := by decide +kernel
private theorem w15GeometryArithmetic7045_14_2 : triRankChunk 153 66 66 29 69 0 4617840 = 8935685 := by decide +kernel
theorem w15GeometryArithmetic7045_14 : triRankFastB 153 208 66 66 29 = 8935685 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 70 + 139 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_14_0]
  rw [show 139 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_14_1]
  exact w15GeometryArithmetic7045_14_2

private def cML_w15GeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_w15GeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_w15GeometryArithmetic7045_15 : cFastB 66 66 29 274 66 66 = 1140 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_15 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_15 : buildCMid 66 66 29 274 (nmin (208 + 1) 66) 0 = cML_w15GeometryArithmetic7045_15 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_15 : buildRInf 48 1140 200 1 = rIL_w15GeometryArithmetic7045_15 := by decide +kernel
private theorem w15GeometryArithmetic7045_15_0 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 314 0 0 = (257397, 13084161) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_1 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 288 257397 13084161 = (1746729, 92665149) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_2 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 262 1746729 92665149 = (4899870, 278570884) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_3 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 236 4899870 278570884 = (7715176, 506626972) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_4 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 210 7715176 506626972 = (9759842, 725409692) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_5 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 184 9759842 725409692 = (11033868, 894845758) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_6 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 158 11033868 894845758 = (11551895, 977165143) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_7 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 132 11551895 977165143 = (11594311, 984968181) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_8 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 106 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_9 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 80 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_10 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 54 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_11 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 28 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_12 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 26 2 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem w15GeometryArithmetic7045_15_13 : pluckerChunk 208 66 66 29 274 48 33 cML_w15GeometryArithmetic7045_15 rIL_w15GeometryArithmetic7045_15 1140 2 0 11594311 984968181 = (11594311, 984968181) := by decide +kernel
theorem w15GeometryArithmetic7045_15 : pluckerUGFast 208 66 66 29 274 48 = (11594311, 984968181) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_15 root_w15GeometryArithmetic7045_15 cm_w15GeometryArithmetic7045_15 rl_w15GeometryArithmetic7045_15
  rw [show 66 + 274 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_0]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_1]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_2]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_3]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_4]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_5]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_6]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_7]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_8]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_9]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_10]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_11]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_15_12]
  exact w15GeometryArithmetic7045_15_13

private def cML_w15GeometryArithmetic7045_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_w15GeometryArithmetic7045_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125]
private theorem cMF_w15GeometryArithmetic7045_16 : cFastB 66 66 29 274 66 66 = 1140 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_16 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_16 : buildCMid 66 66 29 274 (nmin (208 + 1) 66) 0 = cML_w15GeometryArithmetic7045_16 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_16 : buildRInf 9 1140 200 1 = rIL_w15GeometryArithmetic7045_16 := by decide +kernel
private theorem w15GeometryArithmetic7045_16_0 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 314 0 0 = (324828, 3842292) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_1 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 288 324828 3842292 = (2244096, 31490763) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_2 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 262 2244096 31490763 = (6458395, 111213943) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_3 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 236 6458395 111213943 = (10593274, 261327783) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_4 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 210 10593274 261327783 = (13983509, 468806175) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_5 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 184 13983509 468806175 = (16603139, 696905995) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_6 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 158 16603139 696905995 = (18452129, 905557295) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_7 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 132 18452129 905557295 = (19530889, 1054748238) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_8 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 106 19530889 1054748238 = (19914428, 1117291955) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_9 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 80 19914428 1117291955 = (19943939, 1122794809) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_10 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 54 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_11 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 28 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_12 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 26 2 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem w15GeometryArithmetic7045_16_13 : pluckerChunk 208 66 66 29 274 9 33 cML_w15GeometryArithmetic7045_16 rIL_w15GeometryArithmetic7045_16 1140 2 0 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
theorem w15GeometryArithmetic7045_16 : pluckerUGFast 208 66 66 29 274 9 = (19943939, 1122794809) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_16 root_w15GeometryArithmetic7045_16 cm_w15GeometryArithmetic7045_16 rl_w15GeometryArithmetic7045_16
  rw [show 66 + 274 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_0]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_1]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_2]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_3]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_4]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_5]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_6]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_7]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_8]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_9]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_10]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_11]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_16_12]
  exact w15GeometryArithmetic7045_16_13

private theorem w15GeometryArithmetic7045_17_0 : triRankChunk 134 57 57 26 70 114 0 = 463879 := by decide +kernel
private theorem w15GeometryArithmetic7045_17_1 : triRankChunk 134 57 57 26 70 44 463879 = 3811140 := by decide +kernel
private theorem w15GeometryArithmetic7045_17_2 : triRankChunk 134 57 57 26 44 0 3811140 = 5229525 := by decide +kernel
theorem w15GeometryArithmetic7045_17 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_17_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_17_1]
  exact w15GeometryArithmetic7045_17_2

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w15GeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem cMF_w15GeometryArithmetic7045_18 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_18 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_18 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_w15GeometryArithmetic7045_18 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_18 : buildRInf 28 864 200 1 = rIL_w15GeometryArithmetic7045_18 := by decide +kernel
private theorem w15GeometryArithmetic7045_18_0 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 271 0 0 = (248752, 7669836) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_1 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 245 248752 7669836 = (1682964, 55628259) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_2 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 219 1682964 55628259 = (4160483, 163048890) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_3 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 193 4160483 163048890 = (6107129, 296708000) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_4 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 167 6107129 296708000 = (7469711, 425585086) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_5 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 141 7469711 425585086 = (8248229, 519308568) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_6 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 115 8248229 519308568 = (8475898, 552422597) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_7 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 89 8475898 552422597 = (8478730, 552907970) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_8 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 63 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_9 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 37 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_10 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 26 11 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem w15GeometryArithmetic7045_18_11 : pluckerChunk 183 57 57 26 240 28 29 cML_w15GeometryArithmetic7045_18 rIL_w15GeometryArithmetic7045_18 864 11 0 8478730 552907970 = (8478730, 552907970) := by decide +kernel
theorem w15GeometryArithmetic7045_18 : pluckerUGFast 183 57 57 26 240 28 = (8478730, 552907970) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_18 root_w15GeometryArithmetic7045_18 cm_w15GeometryArithmetic7045_18 rl_w15GeometryArithmetic7045_18
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_18_10]
  exact w15GeometryArithmetic7045_18_11

private def cML_w15GeometryArithmetic7045_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w15GeometryArithmetic7045_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841]
private theorem cMF_w15GeometryArithmetic7045_19 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_19 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_19 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_w15GeometryArithmetic7045_19 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_19 : buildRInf 14 864 200 1 = rIL_w15GeometryArithmetic7045_19 := by decide +kernel
private theorem w15GeometryArithmetic7045_19_0 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 271 0 0 = (272958, 4594302) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_1 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 245 272958 4594302 = (1861506, 35453643) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_2 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 219 1861506 35453643 = (4672311, 114931134) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_3 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 193 4672311 114931134 = (6978756, 236079139) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_4 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 167 6978756 236079139 = (8701152, 371154131) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_5 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 141 8701152 371154131 = (9839484, 489786099) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_6 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 115 9839484 489786099 = (10395537, 561845251) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_7 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 89 10395537 561845251 = (10493596, 576895103) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_8 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 63 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_9 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 37 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_10 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 26 11 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem w15GeometryArithmetic7045_19_11 : pluckerChunk 183 57 57 26 240 14 29 cML_w15GeometryArithmetic7045_19 rIL_w15GeometryArithmetic7045_19 864 11 0 10493596 576895103 = (10493596, 576895103) := by decide +kernel
theorem w15GeometryArithmetic7045_19 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_19 root_w15GeometryArithmetic7045_19 cm_w15GeometryArithmetic7045_19 rl_w15GeometryArithmetic7045_19
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_19_10]
  exact w15GeometryArithmetic7045_19_11

private theorem w15GeometryArithmetic7045_20_0 : triRankChunk 127 54 54 25 70 104 0 = 454136 := by decide +kernel
private theorem w15GeometryArithmetic7045_20_1 : triRankChunk 127 54 54 25 70 34 454136 = 3527715 := by decide +kernel
private theorem w15GeometryArithmetic7045_20_2 : triRankChunk 127 54 54 25 34 0 3527715 = 4244395 := by decide +kernel
theorem w15GeometryArithmetic7045_20 : triRankFastB 127 173 54 54 25 = 4244395 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 70 + 104 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_20_0]
  rw [show 104 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_20_1]
  exact w15GeometryArithmetic7045_20_2

private def cML_w15GeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w15GeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772]
private theorem cMF_w15GeometryArithmetic7045_21 : cFastB 54 54 25 227 54 54 = 780 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_21 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_21 : buildCMid 54 54 25 227 (nmin (173 + 1) 54) 0 = cML_w15GeometryArithmetic7045_21 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_21 : buildRInf 23 780 200 1 = rIL_w15GeometryArithmetic7045_21 := by decide +kernel
private theorem w15GeometryArithmetic7045_21_0 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 255 0 0 = (240107, 6202916) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_1 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 229 240107 6202916 = (1619199, 45429954) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_2 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 203 1619199 45429954 = (3772333, 132179749) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_3 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 177 3772333 132179749 = (5408097, 240269055) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_4 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 151 5408097 240269055 = (6516581, 342198649) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_5 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 125 6516581 342198649 = (7097866, 410558357) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_6 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 99 7097866 410558357 = (7217035, 427456058) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_7 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 73 7217035 427456058 = (7217043, 427457431) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_8 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 47 7217043 427457431 = (7217043, 427457431) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_9 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 26 21 7217043 427457431 = (7217043, 427457431) := by decide +kernel
private theorem w15GeometryArithmetic7045_21_10 : pluckerChunk 173 54 54 25 227 23 27 cML_w15GeometryArithmetic7045_21 rIL_w15GeometryArithmetic7045_21 780 21 0 7217043 427457431 = (7217043, 427457431) := by decide +kernel
theorem w15GeometryArithmetic7045_21 : pluckerUGFast 173 54 54 25 227 23 = (7217043, 427457431) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_21 root_w15GeometryArithmetic7045_21 cm_w15GeometryArithmetic7045_21 rl_w15GeometryArithmetic7045_21
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_21_9]
  exact w15GeometryArithmetic7045_21_10

private def cML_w15GeometryArithmetic7045_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_w15GeometryArithmetic7045_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762]
private theorem cMF_w15GeometryArithmetic7045_22 : cFastB 54 54 25 227 54 54 = 780 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_22 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_22 : buildCMid 54 54 25 227 (nmin (173 + 1) 54) 0 = cML_w15GeometryArithmetic7045_22 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_22 : buildRInf 15 780 200 1 = rIL_w15GeometryArithmetic7045_22 := by decide +kernel
private theorem w15GeometryArithmetic7045_22_0 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 255 0 0 = (253939, 4528460) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_1 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 229 253939 4528460 = (1721223, 34513746) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_2 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 203 1721223 34513746 = (4053018, 107869965) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_3 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 177 4053018 107869965 = (5875904, 211371493) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_4 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 151 5875904 211371493 = (7171510, 318443653) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_5 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 125 7171510 318443653 = (7939836, 401667884) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_6 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 99 7939836 401667884 = (8201408, 436487953) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_7 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 73 8201408 436487953 = (8211955, 438140318) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_8 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 47 8211955 438140318 = (8211955, 438140318) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_9 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 26 21 8211955 438140318 = (8211955, 438140318) := by decide +kernel
private theorem w15GeometryArithmetic7045_22_10 : pluckerChunk 173 54 54 25 227 15 27 cML_w15GeometryArithmetic7045_22 rIL_w15GeometryArithmetic7045_22 780 21 0 8211955 438140318 = (8211955, 438140318) := by decide +kernel
theorem w15GeometryArithmetic7045_22 : pluckerUGFast 173 54 54 25 227 15 = (8211955, 438140318) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_22 root_w15GeometryArithmetic7045_22 cm_w15GeometryArithmetic7045_22 rl_w15GeometryArithmetic7045_22
  rw [show 54 + 227 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_0]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_1]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_2]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_3]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_4]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_5]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_6]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_7]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_8]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_22_9]
  exact w15GeometryArithmetic7045_22_10

private theorem w15GeometryArithmetic7045_23_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem w15GeometryArithmetic7045_23_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem w15GeometryArithmetic7045_23_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
theorem w15GeometryArithmetic7045_23 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_23_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_23_1]
  exact w15GeometryArithmetic7045_23_2

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w15GeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852]
private theorem cMF_w15GeometryArithmetic7045_24 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_24 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_24 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_w15GeometryArithmetic7045_24 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_24 : buildRInf 20 864 200 1 = rIL_w15GeometryArithmetic7045_24 := by decide +kernel
private theorem w15GeometryArithmetic7045_24_0 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 272 0 0 = (264313, 6034825) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_1 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 246 264313 6034825 = (1797741, 45030489) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_2 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 220 1797741 45030489 = (4481807, 138973074) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_3 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 194 4481807 138973074 = (6643161, 268811536) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_4 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 168 6643161 268811536 = (8220451, 404448726) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_5 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 142 8220451 404448726 = (9213677, 515513316) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_6 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 116 9213677 515513316 = (9629400, 572553209) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_7 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 90 9629400 572553209 = (9666557, 578537626) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_8 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 64 9666557 578537626 = (9666557, 578537626) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_9 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 38 9666557 578537626 = (9666557, 578537626) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_10 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 26 12 9666557 578537626 = (9666557, 578537626) := by decide +kernel
private theorem w15GeometryArithmetic7045_24_11 : pluckerChunk 184 57 57 26 241 20 29 cML_w15GeometryArithmetic7045_24 rIL_w15GeometryArithmetic7045_24 864 12 0 9666557 578537626 = (9666557, 578537626) := by decide +kernel
theorem w15GeometryArithmetic7045_24 : pluckerUGFast 184 57 57 26 241 20 = (9666557, 578537626) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_24 root_w15GeometryArithmetic7045_24 cm_w15GeometryArithmetic7045_24 rl_w15GeometryArithmetic7045_24
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_24_10]
  exact w15GeometryArithmetic7045_24_11

private def cML_w15GeometryArithmetic7045_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w15GeometryArithmetic7045_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_w15GeometryArithmetic7045_25 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_25 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_25 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_w15GeometryArithmetic7045_25 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_25 : buildRInf 21 864 200 1 = rIL_w15GeometryArithmetic7045_25 := by decide +kernel
private theorem w15GeometryArithmetic7045_25_0 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_1 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_2 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_3 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_4 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_5 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_6 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_7 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_8 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_9 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_10 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem w15GeometryArithmetic7045_25_11 : pluckerChunk 184 57 57 26 241 21 29 cML_w15GeometryArithmetic7045_25 rIL_w15GeometryArithmetic7045_25 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
theorem w15GeometryArithmetic7045_25 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_25 root_w15GeometryArithmetic7045_25 cm_w15GeometryArithmetic7045_25 rl_w15GeometryArithmetic7045_25
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_25_10]
  exact w15GeometryArithmetic7045_25_11

private theorem w15GeometryArithmetic7045_26_0 : triRankChunk 131 54 54 21 70 110 0 = 398362 := by decide +kernel
private theorem w15GeometryArithmetic7045_26_1 : triRankChunk 131 54 54 21 70 40 398362 = 3326886 := by decide +kernel
private theorem w15GeometryArithmetic7045_26_2 : triRankChunk 131 54 54 21 40 0 3326886 = 4380029 := by decide +kernel
theorem w15GeometryArithmetic7045_26 : triRankFastB 131 179 54 54 21 = 4380029 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_26_0]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_26_1]
  exact w15GeometryArithmetic7045_26_2

private def cML_w15GeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_w15GeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_w15GeometryArithmetic7045_27 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_27 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_27 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_w15GeometryArithmetic7045_27 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_27 : buildRInf 22 748 200 1 = rIL_w15GeometryArithmetic7045_27 := by decide +kernel
private theorem w15GeometryArithmetic7045_27_0 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 261 0 0 = (252210, 6263130) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_1 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 235 252210 6263130 = (1698680, 46060139) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_2 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 209 1698680 46060139 = (3891765, 133273531) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_3 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 183 3891765 133273531 = (5588499, 244501453) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_4 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 157 5588499 244501453 = (6779585, 353448551) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_5 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 131 6779585 353448551 = (7465023, 433821073) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_6 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 105 7465023 433821073 = (7669226, 462863567) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_7 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 79 7669226 462863567 = (7672030, 463333341) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_8 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 53 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_9 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 27 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_10 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 26 1 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem w15GeometryArithmetic7045_27_11 : pluckerChunk 179 54 54 21 233 22 27 cML_w15GeometryArithmetic7045_27 rIL_w15GeometryArithmetic7045_27 748 1 0 7672030 463333341 = (7672030, 463333341) := by decide +kernel
theorem w15GeometryArithmetic7045_27 : pluckerUGFast 179 54 54 21 233 22 = (7672030, 463333341) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_27 root_w15GeometryArithmetic7045_27 cm_w15GeometryArithmetic7045_27 rl_w15GeometryArithmetic7045_27
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_27_10]
  exact w15GeometryArithmetic7045_27_11

private def cML_w15GeometryArithmetic7045_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_w15GeometryArithmetic7045_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem cMF_w15GeometryArithmetic7045_28 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_28 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_28 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_w15GeometryArithmetic7045_28 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_28 : buildRInf 21 748 200 1 = rIL_w15GeometryArithmetic7045_28 := by decide +kernel
private theorem w15GeometryArithmetic7045_28_0 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 261 0 0 = (253939, 6052094) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_1 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 235 253939 6052094 = (1711363, 44691630) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_2 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 209 1711363 44691630 = (3924931, 130381012) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_3 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 183 3924931 130381012 = (5642543, 241127232) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_4 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 157 5642543 241127232 = (6854507, 350678284) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_5 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 131 6854507 350678284 = (7560823, 432740451) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_6 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 105 7560823 432740451 = (7782226, 464005033) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_7 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 79 7782226 464005033 = (7786548, 464722895) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_8 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 53 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_9 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 27 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_10 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 26 1 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem w15GeometryArithmetic7045_28_11 : pluckerChunk 179 54 54 21 233 21 27 cML_w15GeometryArithmetic7045_28 rIL_w15GeometryArithmetic7045_28 748 1 0 7786548 464722895 = (7786548, 464722895) := by decide +kernel
theorem w15GeometryArithmetic7045_28 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_28 root_w15GeometryArithmetic7045_28 cm_w15GeometryArithmetic7045_28 rl_w15GeometryArithmetic7045_28
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_28_10]
  exact w15GeometryArithmetic7045_28_11

private theorem w15GeometryArithmetic7045_29_0 : triRankChunk 121 50 50 18 70 96 0 = 375086 := by decide +kernel
private theorem w15GeometryArithmetic7045_29_1 : triRankChunk 121 50 50 18 70 26 375086 = 2808427 := by decide +kernel
private theorem w15GeometryArithmetic7045_29_2 : triRankChunk 121 50 50 18 26 0 2808427 = 3135208 := by decide +kernel
theorem w15GeometryArithmetic7045_29 : triRankFastB 121 165 50 50 18 = 3135208 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_29_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_29_1]
  exact w15GeometryArithmetic7045_29_2

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 474, 491, 507, 522, 536, 549, 561, 572, 582, 591, 599, 606, 612, 617, 621, 624, 626]
private def rIL_w15GeometryArithmetic7045_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609]
private theorem cMF_w15GeometryArithmetic7045_30 : cFastB 50 50 18 215 50 50 = 627 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_30 : Nat.sqrt 627 = 25 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_30 : buildCMid 50 50 18 215 (nmin (165 + 1) 50) 0 = cML_w15GeometryArithmetic7045_30 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_30 : buildRInf 18 627 200 1 = rIL_w15GeometryArithmetic7045_30 := by decide +kernel
private theorem w15GeometryArithmetic7045_30_0 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 239 0 0 = (234920, 4894420) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_1 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 213 234920 4894420 = (1538768, 35914148) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_2 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 187 1538768 35914148 = (3195310, 100808347) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_3 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 161 3195310 100808347 = (4428399, 181043281) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_4 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 135 4428399 181043281 = (5237636, 254615559) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_5 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 109 5237636 254615559 = (5623431, 299530844) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_6 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 83 5623431 299530844 = (5674779, 306718336) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_7 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 57 5674779 306718336 = (5674779, 306718336) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_8 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 31 5674779 306718336 = (5674779, 306718336) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_9 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 26 5 5674779 306718336 = (5674779, 306718336) := by decide +kernel
private theorem w15GeometryArithmetic7045_30_10 : pluckerChunk 165 50 50 18 215 18 25 cML_w15GeometryArithmetic7045_30 rIL_w15GeometryArithmetic7045_30 627 5 0 5674779 306718336 = (5674779, 306718336) := by decide +kernel
theorem w15GeometryArithmetic7045_30 : pluckerUGFast 165 50 50 18 215 18 = (5674779, 306718336) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_30 root_w15GeometryArithmetic7045_30 cm_w15GeometryArithmetic7045_30 rl_w15GeometryArithmetic7045_30
  rw [show 50 + 215 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_30_9]
  exact w15GeometryArithmetic7045_30_10

private theorem w15GeometryArithmetic7045_31_0 : triRankChunk 112 46 46 17 70 84 0 = 347574 := by decide +kernel
private theorem w15GeometryArithmetic7045_31_1 : triRankChunk 112 46 46 17 70 14 347574 = 2263243 := by decide +kernel
private theorem w15GeometryArithmetic7045_31_2 : triRankChunk 112 46 46 17 14 0 2263243 = 2320503 := by decide +kernel
theorem w15GeometryArithmetic7045_31 : triRankFastB 112 153 46 46 17 = 2320503 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_31_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_31_1]
  exact w15GeometryArithmetic7045_31_2

private def cML_w15GeometryArithmetic7045_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w15GeometryArithmetic7045_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem cMF_w15GeometryArithmetic7045_32 : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_32 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_32 : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_w15GeometryArithmetic7045_32 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_32 : buildRInf 14 540 200 1 = rIL_w15GeometryArithmetic7045_32 := by decide +kernel
private theorem w15GeometryArithmetic7045_32_0 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 219 0 0 = (221088, 3722172) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_1 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 193 221088 3722172 = (1394519, 27578264) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_2 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 167 1394519 27578264 = (2695017, 77062371) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_3 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 141 2695017 77062371 = (3630757, 136851711) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_4 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 115 3630757 136851711 = (4201457, 187988251) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_5 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 89 4201457 187988251 = (4412336, 212115850) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_6 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 63 4412336 212115850 = (4421302, 213348267) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_7 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 37 4421302 213348267 = (4421302, 213348267) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_8 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 26 11 4421302 213348267 = (4421302, 213348267) := by decide +kernel
private theorem w15GeometryArithmetic7045_32_9 : pluckerChunk 153 46 46 17 199 14 23 cML_w15GeometryArithmetic7045_32 rIL_w15GeometryArithmetic7045_32 540 11 0 4421302 213348267 = (4421302, 213348267) := by decide +kernel
theorem w15GeometryArithmetic7045_32 : pluckerUGFast 153 46 46 17 199 14 = (4421302, 213348267) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_32 root_w15GeometryArithmetic7045_32 cm_w15GeometryArithmetic7045_32 rl_w15GeometryArithmetic7045_32
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_32_8]
  exact w15GeometryArithmetic7045_32_9

private def cML_w15GeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w15GeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w15GeometryArithmetic7045_33 : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_33 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_33 : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_w15GeometryArithmetic7045_33 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_33 : buildRInf 17 540 200 1 = rIL_w15GeometryArithmetic7045_33 := by decide +kernel
private theorem w15GeometryArithmetic7045_33_0 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 219 0 0 = (215901, 4282662) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_1 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 193 215901 4282662 = (1357930, 30979326) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_2 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 167 1357930 30979326 = (2610085, 82951309) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_3 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 141 2610085 82951309 = (3497231, 142723203) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_4 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 115 3497231 142723203 = (4019337, 191315409) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_5 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 89 4019337 191315409 = (4186402, 210971566) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_6 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 63 4186402 210971566 = (4189212, 211369626) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_7 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 37 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_8 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 26 11 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem w15GeometryArithmetic7045_33_9 : pluckerChunk 153 46 46 17 199 17 23 cML_w15GeometryArithmetic7045_33 rIL_w15GeometryArithmetic7045_33 540 11 0 4189212 211369626 = (4189212, 211369626) := by decide +kernel
theorem w15GeometryArithmetic7045_33 : pluckerUGFast 153 46 46 17 199 17 = (4189212, 211369626) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_33 root_w15GeometryArithmetic7045_33 cm_w15GeometryArithmetic7045_33 rl_w15GeometryArithmetic7045_33
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_33_8]
  exact w15GeometryArithmetic7045_33_9

private theorem w15GeometryArithmetic7045_34_0 : triRankChunk 104 43 43 16 70 73 0 = 336508 := by decide +kernel
private theorem w15GeometryArithmetic7045_34_1 : triRankChunk 104 43 43 16 70 3 336508 = 1760596 := by decide +kernel
private theorem w15GeometryArithmetic7045_34_2 : triRankChunk 104 43 43 16 3 0 1760596 = 1761621 := by decide +kernel
theorem w15GeometryArithmetic7045_34 : triRankFastB 104 142 43 43 16 = 1761621 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_34_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_34_1]
  exact w15GeometryArithmetic7045_34_2

private def cML_w15GeometryArithmetic7045_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w15GeometryArithmetic7045_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem cMF_w15GeometryArithmetic7045_35 : cFastB 43 43 16 185 43 43 = 476 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_35 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_35 : buildCMid 43 43 16 185 (nmin (142 + 1) 43) 0 = cML_w15GeometryArithmetic7045_35 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_35 : buildRInf 13 476 200 1 = rIL_w15GeometryArithmetic7045_35 := by decide +kernel
private theorem w15GeometryArithmetic7045_35_0 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 202 0 0 = (203798, 3227664) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_1 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 176 203798 3227664 = (1219695, 23588442) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_2 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 150 1219695 23588442 = (2228668, 63501637) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_3 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 124 2228668 63501637 = (2915900, 108418691) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_4 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 98 2915900 108418691 = (3281356, 141609793) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_5 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 72 3281356 141609793 = (3356886, 150231041) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_6 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 46 3356886 150231041 = (3356886, 150231041) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_7 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 26 20 3356886 150231041 = (3356886, 150231041) := by decide +kernel
private theorem w15GeometryArithmetic7045_35_8 : pluckerChunk 142 43 43 16 185 13 21 cML_w15GeometryArithmetic7045_35 rIL_w15GeometryArithmetic7045_35 476 20 0 3356886 150231041 = (3356886, 150231041) := by decide +kernel
theorem w15GeometryArithmetic7045_35 : pluckerUGFast 142 43 43 16 185 13 = (3356886, 150231041) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_35 root_w15GeometryArithmetic7045_35 cm_w15GeometryArithmetic7045_35 rl_w15GeometryArithmetic7045_35
  rw [show 43 + 185 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_0]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_1]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_2]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_3]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_4]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_5]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_6]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_35_7]
  exact w15GeometryArithmetic7045_35_8

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w15GeometryArithmetic7045_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem cMF_w15GeometryArithmetic7045_36 : cFastB 43 43 16 185 43 43 = 476 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_36 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_36 : buildCMid 43 43 16 185 (nmin (142 + 1) 43) 0 = cML_w15GeometryArithmetic7045_36 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_36 : buildRInf 16 476 200 1 = rIL_w15GeometryArithmetic7045_36 := by decide +kernel
private theorem w15GeometryArithmetic7045_36_0 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 202 0 0 = (198611, 3741471) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_1 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 176 198611 3741471 = (1184173, 26542127) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_2 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 150 1184173 26542127 = (2150359, 68117947) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_3 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 124 2150359 68117947 = (2794769, 112473479) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_4 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 98 2794769 112473479 = (3117419, 142877490) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_5 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 72 3117419 142877490 = (3167304, 148721428) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_6 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 46 3167304 148721428 = (3167304, 148721428) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_7 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 26 20 3167304 148721428 = (3167304, 148721428) := by decide +kernel
private theorem w15GeometryArithmetic7045_36_8 : pluckerChunk 142 43 43 16 185 16 21 cML_w15GeometryArithmetic7045_36 rIL_w15GeometryArithmetic7045_36 476 20 0 3167304 148721428 = (3167304, 148721428) := by decide +kernel
theorem w15GeometryArithmetic7045_36 : pluckerUGFast 142 43 43 16 185 16 = (3167304, 148721428) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_36 root_w15GeometryArithmetic7045_36 cm_w15GeometryArithmetic7045_36 rl_w15GeometryArithmetic7045_36
  rw [show 43 + 185 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_0]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_1]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_2]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_3]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_4]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_5]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_6]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_36_7]
  exact w15GeometryArithmetic7045_36_8

private theorem w15GeometryArithmetic7045_37_0 : triRankChunk 100 40 40 15 70 68 0 = 296259 := by decide +kernel
private theorem w15GeometryArithmetic7045_37_1 : triRankChunk 100 40 40 15 68 0 296259 = 1440676 := by decide +kernel
theorem w15GeometryArithmetic7045_37 : triRankFastB 100 137 40 40 15 = 1440676 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_37_0]
  exact w15GeometryArithmetic7045_37_1

private def cML_w15GeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_w15GeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403]
private theorem cMF_w15GeometryArithmetic7045_38 : cFastB 40 40 15 177 40 40 = 416 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_38 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_38 : buildCMid 40 40 15 177 (nmin (137 + 1) 40) 0 = cML_w15GeometryArithmetic7045_38 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_38 : buildRInf 13 416 200 1 = rIL_w15GeometryArithmetic7045_38 := by decide +kernel
private theorem w15GeometryArithmetic7045_38_0 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 191 0 0 = (195153, 3090954) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_1 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 165 195153 3090954 = (1095303, 22007774) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_2 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 139 1095303 22007774 = (1908869, 56422258) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_3 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 113 1908869 56422258 = (2441219, 92647070) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_4 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 87 2441219 92647070 = (2692434, 116066439) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_5 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 61 2692434 116066439 = (2721733, 119451840) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_6 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 35 2721733 119451840 = (2721733, 119451840) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_7 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 26 9 2721733 119451840 = (2721733, 119451840) := by decide +kernel
private theorem w15GeometryArithmetic7045_38_8 : pluckerChunk 137 40 40 15 177 13 20 cML_w15GeometryArithmetic7045_38 rIL_w15GeometryArithmetic7045_38 416 9 0 2721733 119451840 = (2721733, 119451840) := by decide +kernel
theorem w15GeometryArithmetic7045_38 : pluckerUGFast 137 40 40 15 177 13 = (2721733, 119451840) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_38 root_w15GeometryArithmetic7045_38 cm_w15GeometryArithmetic7045_38 rl_w15GeometryArithmetic7045_38
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_38_7]
  exact w15GeometryArithmetic7045_38_8

private def cML_w15GeometryArithmetic7045_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_w15GeometryArithmetic7045_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_w15GeometryArithmetic7045_39 : cFastB 40 40 15 177 40 40 = 416 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_39 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_39 : buildCMid 40 40 15 177 (nmin (137 + 1) 40) 0 = cML_w15GeometryArithmetic7045_39 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_39 : buildRInf 15 416 200 1 = rIL_w15GeometryArithmetic7045_39 := by decide +kernel
private theorem w15GeometryArithmetic7045_39_0 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 191 0 0 = (191695, 3419660) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_1 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 165 191695 3419660 = (1072697, 23773512) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_2 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 139 1072697 23773512 = (1861693, 58945116) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_3 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 113 1861693 58945116 = (2369473, 94649408) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_4 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 87 2369473 94649408 = (2596293, 116288210) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_5 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 61 2596293 116288210 = (2616211, 118632131) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_6 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 35 2616211 118632131 = (2616211, 118632131) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_7 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 26 9 2616211 118632131 = (2616211, 118632131) := by decide +kernel
private theorem w15GeometryArithmetic7045_39_8 : pluckerChunk 137 40 40 15 177 15 20 cML_w15GeometryArithmetic7045_39 rIL_w15GeometryArithmetic7045_39 416 9 0 2616211 118632131 = (2616211, 118632131) := by decide +kernel
theorem w15GeometryArithmetic7045_39 : pluckerUGFast 137 40 40 15 177 15 = (2616211, 118632131) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_39 root_w15GeometryArithmetic7045_39 cm_w15GeometryArithmetic7045_39 rl_w15GeometryArithmetic7045_39
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_39_7]
  exact w15GeometryArithmetic7045_39_8

private theorem w15GeometryArithmetic7045_40_0 : triRankChunk 95 39 39 16 70 61 0 = 314061 := by decide +kernel
private theorem w15GeometryArithmetic7045_40_1 : triRankChunk 95 39 39 16 61 0 314061 = 1264246 := by decide +kernel
theorem w15GeometryArithmetic7045_40 : triRankFastB 95 130 39 39 16 = 1264246 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_40_0]
  exact w15GeometryArithmetic7045_40_1

private def cML_w15GeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w15GeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387]
private theorem cMF_w15GeometryArithmetic7045_41 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_41 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_41 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_w15GeometryArithmetic7045_41 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_41 : buildRInf 10 408 200 1 = rIL_w15GeometryArithmetic7045_41 := by decide +kernel
private theorem w15GeometryArithmetic7045_41_0 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 182 0 0 = (188237, 2416875) := by decide +kernel
private theorem w15GeometryArithmetic7045_41_1 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 156 188237 2416875 = (1048587, 17909863) := by decide +kernel
private theorem w15GeometryArithmetic7045_41_2 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 130 1048587 17909863 = (1809810, 47716148) := by decide +kernel
private theorem w15GeometryArithmetic7045_41_3 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 104 1809810 47716148 = (2295230, 79182362) := by decide +kernel
private theorem w15GeometryArithmetic7045_41_4 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 78 2295230 79182362 = (2505467, 98028073) := by decide +kernel
private theorem w15GeometryArithmetic7045_41_5 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 52 2505467 98028073 = (2522927, 99974301) := by decide +kernel
private theorem w15GeometryArithmetic7045_41_6 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 26 2522927 99974301 = (2522927, 99974301) := by decide +kernel
private theorem w15GeometryArithmetic7045_41_7 : pluckerChunk 130 39 39 16 169 10 20 cML_w15GeometryArithmetic7045_41 rIL_w15GeometryArithmetic7045_41 408 26 0 2522927 99974301 = (2522927, 99974301) := by decide +kernel
theorem w15GeometryArithmetic7045_41 : pluckerUGFast 130 39 39 16 169 10 = (2522927, 99974301) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_41 root_w15GeometryArithmetic7045_41 cm_w15GeometryArithmetic7045_41 rl_w15GeometryArithmetic7045_41
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_41_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_41_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_41_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_41_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_41_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_41_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_41_6]
  exact w15GeometryArithmetic7045_41_7

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w15GeometryArithmetic7045_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_w15GeometryArithmetic7045_42 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_42 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_42 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_w15GeometryArithmetic7045_42 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_42 : buildRInf 16 408 200 1 = rIL_w15GeometryArithmetic7045_42 := by decide +kernel
private theorem w15GeometryArithmetic7045_42_0 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 182 0 0 = (177863, 3351123) := by decide +kernel
private theorem w15GeometryArithmetic7045_42_1 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 156 177863 3351123 = (980238, 22897945) := by decide +kernel
private theorem w15GeometryArithmetic7045_42_2 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 130 980238 22897945 = (1666482, 54632817) := by decide +kernel
private theorem w15GeometryArithmetic7045_42_3 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 104 1666482 54632817 = (2076918, 84128777) := by decide +kernel
private theorem w15GeometryArithmetic7045_42_4 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 78 2076918 84128777 = (2215642, 97467313) := by decide +kernel
private theorem w15GeometryArithmetic7045_42_5 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 52 2215642 97467313 = (2218092, 97759205) := by decide +kernel
private theorem w15GeometryArithmetic7045_42_6 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 26 2218092 97759205 = (2218092, 97759205) := by decide +kernel
private theorem w15GeometryArithmetic7045_42_7 : pluckerChunk 130 39 39 16 169 16 20 cML_w15GeometryArithmetic7045_42 rIL_w15GeometryArithmetic7045_42 408 26 0 2218092 97759205 = (2218092, 97759205) := by decide +kernel
theorem w15GeometryArithmetic7045_42 : pluckerUGFast 130 39 39 16 169 16 = (2218092, 97759205) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_42 root_w15GeometryArithmetic7045_42 cm_w15GeometryArithmetic7045_42 rl_w15GeometryArithmetic7045_42
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_42_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_42_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_42_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_42_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_42_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_42_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_42_6]
  exact w15GeometryArithmetic7045_42_7

private theorem w15GeometryArithmetic7045_43_0 : triRankChunk 88 36 36 14 70 51 0 = 294445 := by decide +kernel
private theorem w15GeometryArithmetic7045_43_1 : triRankChunk 88 36 36 14 51 0 294445 = 920045 := by decide +kernel
theorem w15GeometryArithmetic7045_43 : triRankFastB 88 120 36 36 14 = 920045 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_43_0]
  exact w15GeometryArithmetic7045_43_1

private def cML_w15GeometryArithmetic7045_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_w15GeometryArithmetic7045_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327]
private theorem cMF_w15GeometryArithmetic7045_44 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_44 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_44 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_w15GeometryArithmetic7045_44 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_44 : buildRInf 9 345 200 1 = rIL_w15GeometryArithmetic7045_44 := by decide +kernel
private theorem w15GeometryArithmetic7045_44_0 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 26 166 0 0 = (172676, 2044804) := by decide +kernel
private theorem w15GeometryArithmetic7045_44_1 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 26 140 172676 2044804 = (868299, 14728774) := by decide +kernel
private theorem w15GeometryArithmetic7045_44_2 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 26 114 868299 14728774 = (1419616, 37239522) := by decide +kernel
private theorem w15GeometryArithmetic7045_44_3 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 26 88 1419616 37239522 = (1737713, 58333374) := by decide +kernel
private theorem w15GeometryArithmetic7045_44_4 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 26 62 1737713 58333374 = (1830405, 66665634) := by decide +kernel
private theorem w15GeometryArithmetic7045_44_5 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 26 36 1830405 66665634 = (1831091, 66742872) := by decide +kernel
private theorem w15GeometryArithmetic7045_44_6 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 26 10 1831091 66742872 = (1831091, 66742872) := by decide +kernel
private theorem w15GeometryArithmetic7045_44_7 : pluckerChunk 120 36 36 14 156 9 18 cML_w15GeometryArithmetic7045_44 rIL_w15GeometryArithmetic7045_44 345 10 0 1831091 66742872 = (1831091, 66742872) := by decide +kernel
theorem w15GeometryArithmetic7045_44 : pluckerUGFast 120 36 36 14 156 9 = (1831091, 66742872) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_44 root_w15GeometryArithmetic7045_44 cm_w15GeometryArithmetic7045_44 rl_w15GeometryArithmetic7045_44
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_44_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_44_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_44_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_44_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_44_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_44_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_44_6]
  exact w15GeometryArithmetic7045_44_7

private def cML_w15GeometryArithmetic7045_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_w15GeometryArithmetic7045_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_w15GeometryArithmetic7045_45 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_45 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_45 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_w15GeometryArithmetic7045_45 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_45 : buildRInf 14 345 200 1 = rIL_w15GeometryArithmetic7045_45 := by decide +kernel
private theorem w15GeometryArithmetic7045_45_0 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 26 166 0 0 = (164031, 2762829) := by decide +kernel
private theorem w15GeometryArithmetic7045_45_1 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 26 140 164031 2762829 = (815178, 18162553) := by decide +kernel
private theorem w15GeometryArithmetic7045_45_2 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 26 114 815178 18162553 = (1312883, 41461933) := by decide +kernel
private theorem w15GeometryArithmetic7045_45_3 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 26 88 1312883 41461933 = (1577368, 60556592) := by decide +kernel
private theorem w15GeometryArithmetic7045_45_4 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 26 62 1577368 60556592 = (1629023, 65452399) := by decide +kernel
private theorem w15GeometryArithmetic7045_45_5 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 26 36 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem w15GeometryArithmetic7045_45_6 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 26 10 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem w15GeometryArithmetic7045_45_7 : pluckerChunk 120 36 36 14 156 14 18 cML_w15GeometryArithmetic7045_45 rIL_w15GeometryArithmetic7045_45 345 10 0 1629023 65452399 = (1629023, 65452399) := by decide +kernel
theorem w15GeometryArithmetic7045_45 : pluckerUGFast 120 36 36 14 156 14 = (1629023, 65452399) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_45 root_w15GeometryArithmetic7045_45 cm_w15GeometryArithmetic7045_45 rl_w15GeometryArithmetic7045_45
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_45_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_45_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_45_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_45_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_45_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_45_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_45_6]
  exact w15GeometryArithmetic7045_45_7

private theorem w15GeometryArithmetic7045_46_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem w15GeometryArithmetic7045_46_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
theorem w15GeometryArithmetic7045_46 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_46_0]
  exact w15GeometryArithmetic7045_46_1

private def cML_w15GeometryArithmetic7045_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w15GeometryArithmetic7045_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem cMF_w15GeometryArithmetic7045_47 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_47 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_47 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w15GeometryArithmetic7045_47 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_47 : buildRInf 7 336 200 1 = rIL_w15GeometryArithmetic7045_47 := by decide +kernel
private theorem w15GeometryArithmetic7045_47_0 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 26 160 0 0 = (169218, 1665516) := by decide +kernel
private theorem w15GeometryArithmetic7045_47_1 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 26 134 169218 1665516 = (841120, 12555192) := by decide +kernel
private theorem w15GeometryArithmetic7045_47_2 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 26 108 841120 12555192 = (1365644, 32828900) := by decide +kernel
private theorem w15GeometryArithmetic7045_47_3 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 26 82 1365644 32828900 = (1663032, 51872288) := by decide +kernel
private theorem w15GeometryArithmetic7045_47_4 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 26 56 1663032 51872288 = (1744074, 58941846) := by decide +kernel
private theorem w15GeometryArithmetic7045_47_5 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 26 30 1744074 58941846 = (1744470, 58985303) := by decide +kernel
private theorem w15GeometryArithmetic7045_47_6 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 26 4 1744470 58985303 = (1744470, 58985303) := by decide +kernel
private theorem w15GeometryArithmetic7045_47_7 : pluckerChunk 116 35 35 15 151 7 18 cML_w15GeometryArithmetic7045_47 rIL_w15GeometryArithmetic7045_47 336 4 0 1744470 58985303 = (1744470, 58985303) := by decide +kernel
theorem w15GeometryArithmetic7045_47 : pluckerUGFast 116 35 35 15 151 7 = (1744470, 58985303) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_47 root_w15GeometryArithmetic7045_47 cm_w15GeometryArithmetic7045_47 rl_w15GeometryArithmetic7045_47
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_47_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_47_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_47_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_47_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_47_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_47_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_47_6]
  exact w15GeometryArithmetic7045_47_7

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w15GeometryArithmetic7045_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_w15GeometryArithmetic7045_48 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_48 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_48 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w15GeometryArithmetic7045_48 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_48 : buildRInf 15 336 200 1 = rIL_w15GeometryArithmetic7045_48 := by decide +kernel
private theorem w15GeometryArithmetic7045_48_0 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 26 160 0 0 = (155386, 2772860) := by decide +kernel
private theorem w15GeometryArithmetic7045_48_1 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 26 134 155386 2772860 = (755992, 17790913) := by decide +kernel
private theorem w15GeometryArithmetic7045_48_2 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 26 108 755992 17790913 = (1194586, 39057561) := by decide +kernel
private theorem w15GeometryArithmetic7045_48_3 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 26 82 1194586 39057561 = (1406049, 54625843) := by decide +kernel
private theorem w15GeometryArithmetic7045_48_4 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 26 56 1406049 54625843 = (1431502, 57053578) := by decide +kernel
private theorem w15GeometryArithmetic7045_48_5 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 26 30 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem w15GeometryArithmetic7045_48_6 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 26 4 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem w15GeometryArithmetic7045_48_7 : pluckerChunk 116 35 35 15 151 15 18 cML_w15GeometryArithmetic7045_48 rIL_w15GeometryArithmetic7045_48 336 4 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
theorem w15GeometryArithmetic7045_48 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_48 root_w15GeometryArithmetic7045_48 cm_w15GeometryArithmetic7045_48 rl_w15GeometryArithmetic7045_48
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_48_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_48_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_48_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_48_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_48_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_48_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_48_6]
  exact w15GeometryArithmetic7045_48_7

private theorem w15GeometryArithmetic7045_49_0 : triRankChunk 79 33 33 14 70 39 0 = 284140 := by decide +kernel
private theorem w15GeometryArithmetic7045_49_1 : triRankChunk 79 33 33 14 39 0 284140 = 641240 := by decide +kernel
theorem w15GeometryArithmetic7045_49 : triRankFastB 79 108 33 33 14 = 641240 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_49_0]
  exact w15GeometryArithmetic7045_49_1

private def cML_w15GeometryArithmetic7045_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_w15GeometryArithmetic7045_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298]
private theorem cMF_w15GeometryArithmetic7045_50 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_50 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_50 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_w15GeometryArithmetic7045_50 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_50 : buildRInf 6 300 200 1 = rIL_w15GeometryArithmetic7045_50 := by decide +kernel
private theorem w15GeometryArithmetic7045_50_0 : pluckerChunk 108 33 33 14 141 6 17 cML_w15GeometryArithmetic7045_50 rIL_w15GeometryArithmetic7045_50 300 26 148 0 0 = (157115, 1389625) := by decide +kernel
private theorem w15GeometryArithmetic7045_50_1 : pluckerChunk 108 33 33 14 141 6 17 cML_w15GeometryArithmetic7045_50 rIL_w15GeometryArithmetic7045_50 300 26 122 157115 1389625 = (722872, 10424976) := by decide +kernel
private theorem w15GeometryArithmetic7045_50_2 : pluckerChunk 108 33 33 14 141 6 17 cML_w15GeometryArithmetic7045_50 rIL_w15GeometryArithmetic7045_50 300 26 96 722872 10424976 = (1132190, 26413936) := by decide +kernel
private theorem w15GeometryArithmetic7045_50_3 : pluckerChunk 108 33 33 14 141 6 17 cML_w15GeometryArithmetic7045_50 rIL_w15GeometryArithmetic7045_50 300 26 70 1132190 26413936 = (1338709, 39655705) := by decide +kernel
private theorem w15GeometryArithmetic7045_50_4 : pluckerChunk 108 33 33 14 141 6 17 cML_w15GeometryArithmetic7045_50 rIL_w15GeometryArithmetic7045_50 300 26 44 1338709 39655705 = (1371916, 42505206) := by decide +kernel
private theorem w15GeometryArithmetic7045_50_5 : pluckerChunk 108 33 33 14 141 6 17 cML_w15GeometryArithmetic7045_50 rIL_w15GeometryArithmetic7045_50 300 26 18 1371916 42505206 = (1371916, 42505206) := by decide +kernel
private theorem w15GeometryArithmetic7045_50_6 : pluckerChunk 108 33 33 14 141 6 17 cML_w15GeometryArithmetic7045_50 rIL_w15GeometryArithmetic7045_50 300 18 0 1371916 42505206 = (1371916, 42505206) := by decide +kernel
theorem w15GeometryArithmetic7045_50 : pluckerUGFast 108 33 33 14 141 6 = (1371916, 42505206) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_50 root_w15GeometryArithmetic7045_50 cm_w15GeometryArithmetic7045_50 rl_w15GeometryArithmetic7045_50
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_50_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_50_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_50_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_50_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_50_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_50_5]
  exact w15GeometryArithmetic7045_50_6

private def cML_w15GeometryArithmetic7045_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_w15GeometryArithmetic7045_51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285]
private theorem cMF_w15GeometryArithmetic7045_51 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_51 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_51 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_w15GeometryArithmetic7045_51 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_51 : buildRInf 14 300 200 1 = rIL_w15GeometryArithmetic7045_51 := by decide +kernel
private theorem w15GeometryArithmetic7045_51_0 : pluckerChunk 108 33 33 14 141 14 17 cML_w15GeometryArithmetic7045_51 rIL_w15GeometryArithmetic7045_51 300 26 148 0 0 = (143283, 2413977) := by decide +kernel
private theorem w15GeometryArithmetic7045_51_1 : pluckerChunk 108 33 33 14 141 14 17 cML_w15GeometryArithmetic7045_51 rIL_w15GeometryArithmetic7045_51 300 26 122 143283 2413977 = (641750, 14856630) := by decide +kernel
private theorem w15GeometryArithmetic7045_51_2 : pluckerChunk 108 33 33 14 141 14 17 cML_w15GeometryArithmetic7045_51 rIL_w15GeometryArithmetic7045_51 300 26 96 641750 14856630 = (972730, 31098570) := by decide +kernel
private theorem w15GeometryArithmetic7045_51_3 : pluckerChunk 108 33 33 14 141 14 17 cML_w15GeometryArithmetic7045_51 rIL_w15GeometryArithmetic7045_51 300 26 70 972730 31098570 = (1101535, 40570666) := by decide +kernel
private theorem w15GeometryArithmetic7045_51_4 : pluckerChunk 108 33 33 14 141 14 17 cML_w15GeometryArithmetic7045_51 rIL_w15GeometryArithmetic7045_51 300 26 44 1101535 40570666 = (1106175, 41011980) := by decide +kernel
private theorem w15GeometryArithmetic7045_51_5 : pluckerChunk 108 33 33 14 141 14 17 cML_w15GeometryArithmetic7045_51 rIL_w15GeometryArithmetic7045_51 300 26 18 1106175 41011980 = (1106175, 41011980) := by decide +kernel
private theorem w15GeometryArithmetic7045_51_6 : pluckerChunk 108 33 33 14 141 14 17 cML_w15GeometryArithmetic7045_51 rIL_w15GeometryArithmetic7045_51 300 18 0 1106175 41011980 = (1106175, 41011980) := by decide +kernel
theorem w15GeometryArithmetic7045_51 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_51 root_w15GeometryArithmetic7045_51 cm_w15GeometryArithmetic7045_51 rl_w15GeometryArithmetic7045_51
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_51_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_51_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_51_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_51_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_51_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_51_5]
  exact w15GeometryArithmetic7045_51_6

private theorem w15GeometryArithmetic7045_52_0 : triRankChunk 80 33 33 15 70 40 0 = 287910 := by decide +kernel
private theorem w15GeometryArithmetic7045_52_1 : triRankChunk 80 33 33 15 40 0 287910 = 668974 := by decide +kernel
theorem w15GeometryArithmetic7045_52 : triRankFastB 80 109 33 33 15 = 668974 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_52_0]
  exact w15GeometryArithmetic7045_52_1

private def cML_w15GeometryArithmetic7045_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_w15GeometryArithmetic7045_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298]
private theorem cMF_w15GeometryArithmetic7045_53 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_53 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_53 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_w15GeometryArithmetic7045_53 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_53 : buildRInf 6 304 200 1 = rIL_w15GeometryArithmetic7045_53 := by decide +kernel
private theorem w15GeometryArithmetic7045_53_0 : pluckerChunk 109 33 33 15 142 6 17 cML_w15GeometryArithmetic7045_53 rIL_w15GeometryArithmetic7045_53 304 26 149 0 0 = (158844, 1404864) := by decide +kernel
private theorem w15GeometryArithmetic7045_53_1 : pluckerChunk 109 33 33 15 142 6 17 cML_w15GeometryArithmetic7045_53 rIL_w15GeometryArithmetic7045_53 304 26 123 158844 1404864 = (738949, 10621684) := by decide +kernel
private theorem w15GeometryArithmetic7045_53_2 : pluckerChunk 109 33 33 15 142 6 17 cML_w15GeometryArithmetic7045_53 rIL_w15GeometryArithmetic7045_53 304 26 97 738949 10621684 = (1162671, 27120348) := by decide +kernel
private theorem w15GeometryArithmetic7045_53_3 : pluckerChunk 109 33 33 15 142 6 17 cML_w15GeometryArithmetic7045_53 rIL_w15GeometryArithmetic7045_53 304 26 71 1162671 27120348 = (1380889, 41094827) := by decide +kernel
private theorem w15GeometryArithmetic7045_53_4 : pluckerChunk 109 33 33 15 142 6 17 cML_w15GeometryArithmetic7045_53 rIL_w15GeometryArithmetic7045_53 304 26 45 1380889 41094827 = (1419490, 44409945) := by decide +kernel
private theorem w15GeometryArithmetic7045_53_5 : pluckerChunk 109 33 33 15 142 6 17 cML_w15GeometryArithmetic7045_53 rIL_w15GeometryArithmetic7045_53 304 26 19 1419490 44409945 = (1419490, 44409945) := by decide +kernel
private theorem w15GeometryArithmetic7045_53_6 : pluckerChunk 109 33 33 15 142 6 17 cML_w15GeometryArithmetic7045_53 rIL_w15GeometryArithmetic7045_53 304 19 0 1419490 44409945 = (1419490, 44409945) := by decide +kernel
theorem w15GeometryArithmetic7045_53 : pluckerUGFast 109 33 33 15 142 6 = (1419490, 44409945) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_53 root_w15GeometryArithmetic7045_53 cm_w15GeometryArithmetic7045_53 rl_w15GeometryArithmetic7045_53
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_53_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_53_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_53_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_53_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_53_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_53_5]
  exact w15GeometryArithmetic7045_53_6

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_w15GeometryArithmetic7045_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem cMF_w15GeometryArithmetic7045_54 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_54 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_54 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_w15GeometryArithmetic7045_54 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_54 : buildRInf 15 304 200 1 = rIL_w15GeometryArithmetic7045_54 := by decide +kernel
private theorem w15GeometryArithmetic7045_54_0 : pluckerChunk 109 33 33 15 142 15 17 cML_w15GeometryArithmetic7045_54 rIL_w15GeometryArithmetic7045_54 304 26 149 0 0 = (143283, 2557260) := by decide +kernel
private theorem w15GeometryArithmetic7045_54_1 : pluckerChunk 109 33 33 15 142 15 17 cML_w15GeometryArithmetic7045_54 rIL_w15GeometryArithmetic7045_54 304 26 123 143283 2557260 = (647483, 15630534) := by decide +kernel
private theorem w15GeometryArithmetic7045_54_2 : pluckerChunk 109 33 33 15 142 15 17 cML_w15GeometryArithmetic7045_54 rIL_w15GeometryArithmetic7045_54 304 26 97 647483 15630534 = (983221, 32425416) := by decide +kernel
private theorem w15GeometryArithmetic7045_54_3 : pluckerChunk 109 33 33 15 142 15 17 cML_w15GeometryArithmetic7045_54 rIL_w15GeometryArithmetic7045_54 304 26 71 983221 32425416 = (1114080, 42172627) := by decide +kernel
private theorem w15GeometryArithmetic7045_54_4 : pluckerChunk 109 33 33 15 142 15 17 cML_w15GeometryArithmetic7045_54 rIL_w15GeometryArithmetic7045_54 304 26 45 1114080 42172627 = (1118810, 42626842) := by decide +kernel
private theorem w15GeometryArithmetic7045_54_5 : pluckerChunk 109 33 33 15 142 15 17 cML_w15GeometryArithmetic7045_54 rIL_w15GeometryArithmetic7045_54 304 26 19 1118810 42626842 = (1118810, 42626842) := by decide +kernel
private theorem w15GeometryArithmetic7045_54_6 : pluckerChunk 109 33 33 15 142 15 17 cML_w15GeometryArithmetic7045_54 rIL_w15GeometryArithmetic7045_54 304 19 0 1118810 42626842 = (1118810, 42626842) := by decide +kernel
theorem w15GeometryArithmetic7045_54 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_54 root_w15GeometryArithmetic7045_54 cm_w15GeometryArithmetic7045_54 rl_w15GeometryArithmetic7045_54
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_54_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_54_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_54_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_54_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_54_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_54_5]
  exact w15GeometryArithmetic7045_54_6

private theorem w15GeometryArithmetic7045_55_0 : triRankChunk 77 32 32 14 70 36 0 = 279555 := by decide +kernel
private theorem w15GeometryArithmetic7045_55_1 : triRankChunk 77 32 32 14 36 0 279555 = 580040 := by decide +kernel
theorem w15GeometryArithmetic7045_55 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_55_0]
  exact w15GeometryArithmetic7045_55_1

private def cML_w15GeometryArithmetic7045_56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w15GeometryArithmetic7045_56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279]
private theorem cMF_w15GeometryArithmetic7045_56 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_56 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_56 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_w15GeometryArithmetic7045_56 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_56 : buildRInf 6 285 200 1 = rIL_w15GeometryArithmetic7045_56 := by decide +kernel
private theorem w15GeometryArithmetic7045_56_0 : pluckerChunk 105 32 32 14 137 6 16 cML_w15GeometryArithmetic7045_56 rIL_w15GeometryArithmetic7045_56 285 26 143 0 0 = (151928, 1343908) := by decide +kernel
private theorem w15GeometryArithmetic7045_56_1 : pluckerChunk 105 32 32 14 137 6 16 cML_w15GeometryArithmetic7045_56 rIL_w15GeometryArithmetic7045_56 285 26 117 151928 1343908 = (673477, 9924801) := by decide +kernel
private theorem w15GeometryArithmetic7045_56_2 : pluckerChunk 105 32 32 14 137 6 16 cML_w15GeometryArithmetic7045_56 rIL_w15GeometryArithmetic7045_56 285 26 91 673477 9924801 = (1036528, 24435544) := by decide +kernel
private theorem w15GeometryArithmetic7045_56_3 : pluckerChunk 105 32 32 14 137 6 16 cML_w15GeometryArithmetic7045_56 rIL_w15GeometryArithmetic7045_56 285 26 65 1036528 24435544 = (1206958, 35479373) := by decide +kernel
private theorem w15GeometryArithmetic7045_56_4 : pluckerChunk 105 32 32 14 137 6 16 cML_w15GeometryArithmetic7045_56 rIL_w15GeometryArithmetic7045_56 285 26 39 1206958 35479373 = (1226458, 37154749) := by decide +kernel
private theorem w15GeometryArithmetic7045_56_5 : pluckerChunk 105 32 32 14 137 6 16 cML_w15GeometryArithmetic7045_56 rIL_w15GeometryArithmetic7045_56 285 26 13 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem w15GeometryArithmetic7045_56_6 : pluckerChunk 105 32 32 14 137 6 16 cML_w15GeometryArithmetic7045_56 rIL_w15GeometryArithmetic7045_56 285 13 0 1226458 37154749 = (1226458, 37154749) := by decide +kernel
theorem w15GeometryArithmetic7045_56 : pluckerUGFast 105 32 32 14 137 6 = (1226458, 37154749) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_56 root_w15GeometryArithmetic7045_56 cm_w15GeometryArithmetic7045_56 rl_w15GeometryArithmetic7045_56
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_56_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_56_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_56_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_56_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_56_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_56_5]
  exact w15GeometryArithmetic7045_56_6

private def cML_w15GeometryArithmetic7045_57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w15GeometryArithmetic7045_57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w15GeometryArithmetic7045_57 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_57 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_57 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_w15GeometryArithmetic7045_57 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_57 : buildRInf 14 285 200 1 = rIL_w15GeometryArithmetic7045_57 := by decide +kernel
private theorem w15GeometryArithmetic7045_57_0 : pluckerChunk 105 32 32 14 137 14 16 cML_w15GeometryArithmetic7045_57 rIL_w15GeometryArithmetic7045_57 285 26 143 0 0 = (138096, 2326764) := by decide +kernel
private theorem w15GeometryArithmetic7045_57_1 : pluckerChunk 105 32 32 14 137 14 16 cML_w15GeometryArithmetic7045_57 rIL_w15GeometryArithmetic7045_57 285 26 117 138096 2326764 = (594782, 13954105) := by decide +kernel
private theorem w15GeometryArithmetic7045_57_2 : pluckerChunk 105 32 32 14 137 14 16 cML_w15GeometryArithmetic7045_57 rIL_w15GeometryArithmetic7045_57 285 26 91 594782 13954105 = (884227, 28378970) := by decide +kernel
private theorem w15GeometryArithmetic7045_57_3 : pluckerChunk 105 32 32 14 137 14 16 cML_w15GeometryArithmetic7045_57 rIL_w15GeometryArithmetic7045_57 285 26 65 884227 28378970 = (982797, 35654841) := by decide +kernel
private theorem w15GeometryArithmetic7045_57_4 : pluckerChunk 105 32 32 14 137 14 16 cML_w15GeometryArithmetic7045_57 rIL_w15GeometryArithmetic7045_57 285 26 39 982797 35654841 = (984117, 35781496) := by decide +kernel
private theorem w15GeometryArithmetic7045_57_5 : pluckerChunk 105 32 32 14 137 14 16 cML_w15GeometryArithmetic7045_57 rIL_w15GeometryArithmetic7045_57 285 26 13 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem w15GeometryArithmetic7045_57_6 : pluckerChunk 105 32 32 14 137 14 16 cML_w15GeometryArithmetic7045_57 rIL_w15GeometryArithmetic7045_57 285 13 0 984117 35781496 = (984117, 35781496) := by decide +kernel
theorem w15GeometryArithmetic7045_57 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_57 root_w15GeometryArithmetic7045_57 cm_w15GeometryArithmetic7045_57 rl_w15GeometryArithmetic7045_57
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_57_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_57_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_57_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_57_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_57_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_57_5]
  exact w15GeometryArithmetic7045_57_6

private theorem w15GeometryArithmetic7045_58_0 : triRankChunk 82 34 34 16 70 43 0 = 295382 := by decide +kernel
private theorem w15GeometryArithmetic7045_58_1 : triRankChunk 82 34 34 16 43 0 295382 = 744998 := by decide +kernel
theorem w15GeometryArithmetic7045_58 : triRankFastB 82 112 34 34 16 = 744998 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_58_0]
  exact w15GeometryArithmetic7045_58_1

private def cML_w15GeometryArithmetic7045_59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_w15GeometryArithmetic7045_59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317]
private theorem cMF_w15GeometryArithmetic7045_59 : cFastB 34 34 16 146 34 34 = 323 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_59 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_59 : buildCMid 34 34 16 146 (nmin (112 + 1) 34) 0 = cML_w15GeometryArithmetic7045_59 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_59 : buildRInf 6 323 200 1 = rIL_w15GeometryArithmetic7045_59 := by decide +kernel
private theorem w15GeometryArithmetic7045_59_0 : pluckerChunk 112 34 34 16 146 6 17 cML_w15GeometryArithmetic7045_59 rIL_w15GeometryArithmetic7045_59 323 26 154 0 0 = (164031, 1450581) := by decide +kernel
private theorem w15GeometryArithmetic7045_59_1 : pluckerChunk 112 34 34 16 146 6 17 cML_w15GeometryArithmetic7045_59 rIL_w15GeometryArithmetic7045_59 323 26 128 164031 1450581 = (795829, 11161770) := by decide +kernel
private theorem w15GeometryArithmetic7045_59_2 : pluckerChunk 112 34 34 16 146 6 17 cML_w15GeometryArithmetic7045_59 rIL_w15GeometryArithmetic7045_59 323 26 102 795829 11161770 = (1276269, 29366620) := by decide +kernel
private theorem w15GeometryArithmetic7045_59_3 : pluckerChunk 112 34 34 16 146 6 17 cML_w15GeometryArithmetic7045_59 rIL_w15GeometryArithmetic7045_59 323 26 76 1276269 29366620 = (1538362, 45915893) := by decide +kernel
private theorem w15GeometryArithmetic7045_59_4 : pluckerChunk 112 34 34 16 146 6 17 cML_w15GeometryArithmetic7045_59 rIL_w15GeometryArithmetic7045_59 323 26 50 1538362 45915893 = (1598967, 51110888) := by decide +kernel
private theorem w15GeometryArithmetic7045_59_5 : pluckerChunk 112 34 34 16 146 6 17 cML_w15GeometryArithmetic7045_59 rIL_w15GeometryArithmetic7045_59 323 26 24 1598967 51110888 = (1599004, 51114930) := by decide +kernel
private theorem w15GeometryArithmetic7045_59_6 : pluckerChunk 112 34 34 16 146 6 17 cML_w15GeometryArithmetic7045_59 rIL_w15GeometryArithmetic7045_59 323 24 0 1599004 51114930 = (1599004, 51114930) := by decide +kernel
theorem w15GeometryArithmetic7045_59 : pluckerUGFast 112 34 34 16 146 6 = (1599004, 51114930) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_59 root_w15GeometryArithmetic7045_59 cm_w15GeometryArithmetic7045_59 rl_w15GeometryArithmetic7045_59
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_59_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_59_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_59_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_59_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_59_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_59_5]
  exact w15GeometryArithmetic7045_59_6

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_w15GeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem cMF_w15GeometryArithmetic7045_60 : cFastB 34 34 16 146 34 34 = 323 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_60 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_60 : buildCMid 34 34 16 146 (nmin (112 + 1) 34) 0 = cML_w15GeometryArithmetic7045_60 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_60 : buildRInf 17 323 200 1 = rIL_w15GeometryArithmetic7045_60 := by decide +kernel
private theorem w15GeometryArithmetic7045_60_0 : pluckerChunk 112 34 34 16 146 17 17 cML_w15GeometryArithmetic7045_60 rIL_w15GeometryArithmetic7045_60 323 26 154 0 0 = (145012, 2878084) := by decide +kernel
private theorem w15GeometryArithmetic7045_60_1 : pluckerChunk 112 34 34 16 146 17 17 cML_w15GeometryArithmetic7045_60 rIL_w15GeometryArithmetic7045_60 323 26 128 145012 2878084 = (681497, 17601920) := by decide +kernel
private theorem w15GeometryArithmetic7045_60_2 : pluckerChunk 112 34 34 16 146 17 17 cML_w15GeometryArithmetic7045_60 rIL_w15GeometryArithmetic7045_60 323 26 102 681497 17601920 = (1049670, 36457315) := by decide +kernel
private theorem w15GeometryArithmetic7045_60_3 : pluckerChunk 112 34 34 16 146 17 17 cML_w15GeometryArithmetic7045_60 rIL_w15GeometryArithmetic7045_60 323 26 76 1049670 36457315 = (1199905, 47853333) := by decide +kernel
private theorem w15GeometryArithmetic7045_60_4 : pluckerChunk 112 34 34 16 146 17 17 cML_w15GeometryArithmetic7045_60 rIL_w15GeometryArithmetic7045_60 323 26 50 1199905 47853333 = (1207151, 48558945) := by decide +kernel
private theorem w15GeometryArithmetic7045_60_5 : pluckerChunk 112 34 34 16 146 17 17 cML_w15GeometryArithmetic7045_60 rIL_w15GeometryArithmetic7045_60 323 26 24 1207151 48558945 = (1207151, 48558945) := by decide +kernel
private theorem w15GeometryArithmetic7045_60_6 : pluckerChunk 112 34 34 16 146 17 17 cML_w15GeometryArithmetic7045_60 rIL_w15GeometryArithmetic7045_60 323 24 0 1207151 48558945 = (1207151, 48558945) := by decide +kernel
theorem w15GeometryArithmetic7045_60 : pluckerUGFast 112 34 34 16 146 17 = (1207151, 48558945) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_60 root_w15GeometryArithmetic7045_60 cm_w15GeometryArithmetic7045_60 rl_w15GeometryArithmetic7045_60
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_60_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_60_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_60_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_60_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_60_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_60_5]
  exact w15GeometryArithmetic7045_60_6

private theorem w15GeometryArithmetic7045_61_0 : triRankChunk 74 30 30 13 70 32 0 = 254313 := by decide +kernel
private theorem w15GeometryArithmetic7045_61_1 : triRankChunk 74 30 30 13 32 0 254313 = 478236 := by decide +kernel
theorem w15GeometryArithmetic7045_61 : triRankFastB 74 101 30 30 13 = 478236 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_61_0]
  exact w15GeometryArithmetic7045_61_1

private def cML_w15GeometryArithmetic7045_62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w15GeometryArithmetic7045_62 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem cMF_w15GeometryArithmetic7045_62 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_62 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_62 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_w15GeometryArithmetic7045_62 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_62 : buildRInf 5 252 200 1 = rIL_w15GeometryArithmetic7045_62 := by decide +kernel
private theorem w15GeometryArithmetic7045_62_0 : pluckerChunk 101 30 30 13 131 5 15 cML_w15GeometryArithmetic7045_62 rIL_w15GeometryArithmetic7045_62 252 26 135 0 0 = (146741, 1151450) := by decide +kernel
private theorem w15GeometryArithmetic7045_62_1 : pluckerChunk 101 30 30 13 131 5 15 cML_w15GeometryArithmetic7045_62 rIL_w15GeometryArithmetic7045_62 252 26 109 146741 1151450 = (597825, 8521830) := by decide +kernel
private theorem w15GeometryArithmetic7045_62_2 : pluckerChunk 101 30 30 13 131 5 15 cML_w15GeometryArithmetic7045_62 rIL_w15GeometryArithmetic7045_62 252 26 83 597825 8521830 = (895707, 20551224) := by decide +kernel
private theorem w15GeometryArithmetic7045_62_3 : pluckerChunk 101 30 30 13 131 5 15 cML_w15GeometryArithmetic7045_62 rIL_w15GeometryArithmetic7045_62 252 26 57 895707 20551224 = (1023492, 28840569) := by decide +kernel
private theorem w15GeometryArithmetic7045_62_4 : pluckerChunk 101 30 30 13 131 5 15 cML_w15GeometryArithmetic7045_62 rIL_w15GeometryArithmetic7045_62 252 26 31 1023492 28840569 = (1032936, 29647381) := by decide +kernel
private theorem w15GeometryArithmetic7045_62_5 : pluckerChunk 101 30 30 13 131 5 15 cML_w15GeometryArithmetic7045_62 rIL_w15GeometryArithmetic7045_62 252 26 5 1032936 29647381 = (1032936, 29647381) := by decide +kernel
private theorem w15GeometryArithmetic7045_62_6 : pluckerChunk 101 30 30 13 131 5 15 cML_w15GeometryArithmetic7045_62 rIL_w15GeometryArithmetic7045_62 252 5 0 1032936 29647381 = (1032936, 29647381) := by decide +kernel
theorem w15GeometryArithmetic7045_62 : pluckerUGFast 101 30 30 13 131 5 = (1032936, 29647381) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_62 root_w15GeometryArithmetic7045_62 cm_w15GeometryArithmetic7045_62 rl_w15GeometryArithmetic7045_62
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_62_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_62_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_62_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_62_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_62_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_62_5]
  exact w15GeometryArithmetic7045_62_6

private def cML_w15GeometryArithmetic7045_63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w15GeometryArithmetic7045_63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w15GeometryArithmetic7045_63 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_63 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_63 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_w15GeometryArithmetic7045_63 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_63 : buildRInf 13 252 200 1 = rIL_w15GeometryArithmetic7045_63 := by decide +kernel
private theorem w15GeometryArithmetic7045_63_0 : pluckerChunk 101 30 30 13 131 13 15 cML_w15GeometryArithmetic7045_63 rIL_w15GeometryArithmetic7045_63 252 26 135 0 0 = (132909, 2106642) := by decide +kernel
private theorem w15GeometryArithmetic7045_63_1 : pluckerChunk 101 30 30 13 131 13 15 cML_w15GeometryArithmetic7045_63 rIL_w15GeometryArithmetic7045_63 252 26 109 132909 2106642 = (523600, 12106257) := by decide +kernel
private theorem w15GeometryArithmetic7045_63_2 : pluckerChunk 101 30 30 13 131 13 15 cML_w15GeometryArithmetic7045_63 rIL_w15GeometryArithmetic7045_63 252 26 83 523600 12106257 = (754844, 23771027) := by decide +kernel
private theorem w15GeometryArithmetic7045_63_3 : pluckerChunk 101 30 30 13 131 13 15 cML_w15GeometryArithmetic7045_63 rIL_w15GeometryArithmetic7045_63 252 26 57 754844 23771027 = (819831, 28555971) := by decide +kernel
private theorem w15GeometryArithmetic7045_63_4 : pluckerChunk 101 30 30 13 131 13 15 cML_w15GeometryArithmetic7045_63 rIL_w15GeometryArithmetic7045_63 252 26 31 819831 28555971 = (819910, 28563655) := by decide +kernel
private theorem w15GeometryArithmetic7045_63_5 : pluckerChunk 101 30 30 13 131 13 15 cML_w15GeometryArithmetic7045_63 rIL_w15GeometryArithmetic7045_63 252 26 5 819910 28563655 = (819910, 28563655) := by decide +kernel
private theorem w15GeometryArithmetic7045_63_6 : pluckerChunk 101 30 30 13 131 13 15 cML_w15GeometryArithmetic7045_63 rIL_w15GeometryArithmetic7045_63 252 5 0 819910 28563655 = (819910, 28563655) := by decide +kernel
theorem w15GeometryArithmetic7045_63 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_63 root_w15GeometryArithmetic7045_63 cm_w15GeometryArithmetic7045_63 rl_w15GeometryArithmetic7045_63
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_63_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_63_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_63_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_63_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_63_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_63_5]
  exact w15GeometryArithmetic7045_63_6

private theorem w15GeometryArithmetic7045_64_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem w15GeometryArithmetic7045_64_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
theorem w15GeometryArithmetic7045_64 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_64_0]
  exact w15GeometryArithmetic7045_64_1

private def cML_w15GeometryArithmetic7045_65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15GeometryArithmetic7045_65 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w15GeometryArithmetic7045_65 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_65 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_65 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w15GeometryArithmetic7045_65 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_65 : buildRInf 5 234 200 1 = rIL_w15GeometryArithmetic7045_65 := by decide +kernel
private theorem w15GeometryArithmetic7045_65_0 : pluckerChunk 99 29 29 12 128 5 15 cML_w15GeometryArithmetic7045_65 rIL_w15GeometryArithmetic7045_65 234 26 131 0 0 = (143283, 1124430) := by decide +kernel
private theorem w15GeometryArithmetic7045_65_1 : pluckerChunk 99 29 29 12 128 5 15 cML_w15GeometryArithmetic7045_65 rIL_w15GeometryArithmetic7045_65 234 26 105 143283 1124430 = (551662, 8092637) := by decide +kernel
private theorem w15GeometryArithmetic7045_65_2 : pluckerChunk 99 29 29 12 128 5 15 cML_w15GeometryArithmetic7045_65 rIL_w15GeometryArithmetic7045_65 234 26 79 551662 8092637 = (812130, 18895364) := by decide +kernel
private theorem w15GeometryArithmetic7045_65_3 : pluckerChunk 99 29 29 12 128 5 15 cML_w15GeometryArithmetic7045_65 rIL_w15GeometryArithmetic7045_65 234 26 53 812130 18895364 = (915024, 25652929) := by decide +kernel
private theorem w15GeometryArithmetic7045_65_4 : pluckerChunk 99 29 29 12 128 5 15 cML_w15GeometryArithmetic7045_65 rIL_w15GeometryArithmetic7045_65 234 26 27 915024 25652929 = (919851, 26068585) := by decide +kernel
private theorem w15GeometryArithmetic7045_65_5 : pluckerChunk 99 29 29 12 128 5 15 cML_w15GeometryArithmetic7045_65 rIL_w15GeometryArithmetic7045_65 234 26 1 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem w15GeometryArithmetic7045_65_6 : pluckerChunk 99 29 29 12 128 5 15 cML_w15GeometryArithmetic7045_65 rIL_w15GeometryArithmetic7045_65 234 1 0 919851 26068585 = (919851, 26068585) := by decide +kernel
theorem w15GeometryArithmetic7045_65 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_65 root_w15GeometryArithmetic7045_65 cm_w15GeometryArithmetic7045_65 rl_w15GeometryArithmetic7045_65
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_65_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_65_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_65_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_65_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_65_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_65_5]
  exact w15GeometryArithmetic7045_65_6

end Koala7000.MiddleBanks

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15GeometryArithmetic7045_66 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w15GeometryArithmetic7045_66 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_66 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_66 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_w15GeometryArithmetic7045_66 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_66 : buildRInf 12 234 200 1 = rIL_w15GeometryArithmetic7045_66 := by decide +kernel
private theorem w15GeometryArithmetic7045_66_0 : pluckerChunk 99 29 29 12 128 12 15 cML_w15GeometryArithmetic7045_66 rIL_w15GeometryArithmetic7045_66 234 26 131 0 0 = (131180, 1948120) := by decide +kernel
private theorem w15GeometryArithmetic7045_66_1 : pluckerChunk 99 29 29 12 128 12 15 cML_w15GeometryArithmetic7045_66 rIL_w15GeometryArithmetic7045_66 234 26 105 131180 1948120 = (489457, 10996471) := by decide +kernel
private theorem w15GeometryArithmetic7045_66_2 : pluckerChunk 99 29 29 12 128 12 15 cML_w15GeometryArithmetic7045_66 rIL_w15GeometryArithmetic7045_66 234 26 79 489457 10996471 = (695585, 21362138) := by decide +kernel
private theorem w15GeometryArithmetic7045_66_3 : pluckerChunk 99 29 29 12 128 12 15 cML_w15GeometryArithmetic7045_66 rIL_w15GeometryArithmetic7045_66 234 26 53 695585 21362138 = (748734, 25247923) := by decide +kernel
private theorem w15GeometryArithmetic7045_66_4 : pluckerChunk 99 29 29 12 128 12 15 cML_w15GeometryArithmetic7045_66 rIL_w15GeometryArithmetic7045_66 234 26 27 748734 25247923 = (748740, 25248510) := by decide +kernel
private theorem w15GeometryArithmetic7045_66_5 : pluckerChunk 99 29 29 12 128 12 15 cML_w15GeometryArithmetic7045_66 rIL_w15GeometryArithmetic7045_66 234 26 1 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem w15GeometryArithmetic7045_66_6 : pluckerChunk 99 29 29 12 128 12 15 cML_w15GeometryArithmetic7045_66 rIL_w15GeometryArithmetic7045_66 234 1 0 748740 25248510 = (748740, 25248510) := by decide +kernel
theorem w15GeometryArithmetic7045_66 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_66 root_w15GeometryArithmetic7045_66 cm_w15GeometryArithmetic7045_66 rl_w15GeometryArithmetic7045_66
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_66_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_66_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_66_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_66_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_66_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_66_5]
  exact w15GeometryArithmetic7045_66_6

private theorem w15GeometryArithmetic7045_67_0 : triRankChunk 71 29 29 12 70 28 0 = 244652 := by decide +kernel
private theorem w15GeometryArithmetic7045_67_1 : triRankChunk 71 29 29 12 28 0 244652 = 408222 := by decide +kernel
theorem w15GeometryArithmetic7045_67 : triRankFastB 71 97 29 29 12 = 408222 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_67_0]
  exact w15GeometryArithmetic7045_67_1

private def cML_w15GeometryArithmetic7045_68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15GeometryArithmetic7045_68 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w15GeometryArithmetic7045_68 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_68 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_68 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w15GeometryArithmetic7045_68 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_68 : buildRInf 5 234 200 1 = rIL_w15GeometryArithmetic7045_68 := by decide +kernel
private theorem w15GeometryArithmetic7045_68_0 : pluckerChunk 97 29 29 12 126 5 15 cML_w15GeometryArithmetic7045_68 rIL_w15GeometryArithmetic7045_68 234 26 129 0 0 = (139825, 1097410) := by decide +kernel
private theorem w15GeometryArithmetic7045_68_1 : pluckerChunk 97 29 29 12 126 5 15 cML_w15GeometryArithmetic7045_68 rIL_w15GeometryArithmetic7045_68 234 26 103 139825 1097410 = (536192, 7854127) := by decide +kernel
private theorem w15GeometryArithmetic7045_68_2 : pluckerChunk 97 29 29 12 126 5 15 cML_w15GeometryArithmetic7045_68 rIL_w15GeometryArithmetic7045_68 234 26 77 536192 7854127 = (784492, 18137426) := by decide +kernel
private theorem w15GeometryArithmetic7045_68_3 : pluckerChunk 97 29 29 12 126 5 15 cML_w15GeometryArithmetic7045_68 rIL_w15GeometryArithmetic7045_68 234 26 51 784492 18137426 = (875834, 24107341) := by decide +kernel
private theorem w15GeometryArithmetic7045_68_4 : pluckerChunk 97 29 29 12 126 5 15 cML_w15GeometryArithmetic7045_68 rIL_w15GeometryArithmetic7045_68 234 26 25 875834 24107341 = (878729, 24355902) := by decide +kernel
private theorem w15GeometryArithmetic7045_68_5 : pluckerChunk 97 29 29 12 126 5 15 cML_w15GeometryArithmetic7045_68 rIL_w15GeometryArithmetic7045_68 234 25 0 878729 24355902 = (878729, 24355902) := by decide +kernel
theorem w15GeometryArithmetic7045_68 : pluckerUGFast 97 29 29 12 126 5 = (878729, 24355902) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_68 root_w15GeometryArithmetic7045_68 cm_w15GeometryArithmetic7045_68 rl_w15GeometryArithmetic7045_68
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_68_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_68_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_68_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_68_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_68_4]
  exact w15GeometryArithmetic7045_68_5

private def cML_w15GeometryArithmetic7045_69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15GeometryArithmetic7045_69 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w15GeometryArithmetic7045_69 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_69 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_69 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w15GeometryArithmetic7045_69 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_69 : buildRInf 12 234 200 1 = rIL_w15GeometryArithmetic7045_69 := by decide +kernel
private theorem w15GeometryArithmetic7045_69_0 : pluckerChunk 97 29 29 12 126 12 15 cML_w15GeometryArithmetic7045_69 rIL_w15GeometryArithmetic7045_69 234 26 129 0 0 = (127722, 1896894) := by decide +kernel
private theorem w15GeometryArithmetic7045_69_1 : pluckerChunk 97 29 29 12 126 12 15 cML_w15GeometryArithmetic7045_69 rIL_w15GeometryArithmetic7045_69 234 26 103 127722 1896894 = (473987, 10633551) := by decide +kernel
private theorem w15GeometryArithmetic7045_69_2 : pluckerChunk 97 29 29 12 126 12 15 cML_w15GeometryArithmetic7045_69 rIL_w15GeometryArithmetic7045_69 234 26 77 473987 10633551 = (667947, 20371110) := by decide +kernel
private theorem w15GeometryArithmetic7045_69_3 : pluckerChunk 97 29 29 12 126 12 15 cML_w15GeometryArithmetic7045_69 rIL_w15GeometryArithmetic7045_69 234 26 51 667947 20371110 = (711798, 23554169) := by decide +kernel
private theorem w15GeometryArithmetic7045_69_4 : pluckerChunk 97 29 29 12 126 12 15 cML_w15GeometryArithmetic7045_69 rIL_w15GeometryArithmetic7045_69 234 26 25 711798 23554169 = (711798, 23554169) := by decide +kernel
private theorem w15GeometryArithmetic7045_69_5 : pluckerChunk 97 29 29 12 126 12 15 cML_w15GeometryArithmetic7045_69 rIL_w15GeometryArithmetic7045_69 234 25 0 711798 23554169 = (711798, 23554169) := by decide +kernel
theorem w15GeometryArithmetic7045_69 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_69 root_w15GeometryArithmetic7045_69 cm_w15GeometryArithmetic7045_69 rl_w15GeometryArithmetic7045_69
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_69_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_69_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_69_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_69_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_69_4]
  exact w15GeometryArithmetic7045_69_5

private theorem w15GeometryArithmetic7045_70_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem w15GeometryArithmetic7045_70_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
theorem w15GeometryArithmetic7045_70 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_70_0]
  exact w15GeometryArithmetic7045_70_1

private def cML_w15GeometryArithmetic7045_71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w15GeometryArithmetic7045_71 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w15GeometryArithmetic7045_71 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_71 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_71 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w15GeometryArithmetic7045_71 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_71 : buildRInf 5 238 200 1 = rIL_w15GeometryArithmetic7045_71 := by decide +kernel
private theorem w15GeometryArithmetic7045_71_0 : pluckerChunk 98 29 29 13 127 5 15 cML_w15GeometryArithmetic7045_71 rIL_w15GeometryArithmetic7045_71 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem w15GeometryArithmetic7045_71_1 : pluckerChunk 98 29 29 13 127 5 15 cML_w15GeometryArithmetic7045_71 rIL_w15GeometryArithmetic7045_71 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem w15GeometryArithmetic7045_71_2 : pluckerChunk 98 29 29 13 127 5 15 cML_w15GeometryArithmetic7045_71 rIL_w15GeometryArithmetic7045_71 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem w15GeometryArithmetic7045_71_3 : pluckerChunk 98 29 29 13 127 5 15 cML_w15GeometryArithmetic7045_71 rIL_w15GeometryArithmetic7045_71 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem w15GeometryArithmetic7045_71_4 : pluckerChunk 98 29 29 13 127 5 15 cML_w15GeometryArithmetic7045_71 rIL_w15GeometryArithmetic7045_71 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem w15GeometryArithmetic7045_71_5 : pluckerChunk 98 29 29 13 127 5 15 cML_w15GeometryArithmetic7045_71 rIL_w15GeometryArithmetic7045_71 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
theorem w15GeometryArithmetic7045_71 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_71 root_w15GeometryArithmetic7045_71 cm_w15GeometryArithmetic7045_71 rl_w15GeometryArithmetic7045_71
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_71_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_71_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_71_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_71_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_71_4]
  exact w15GeometryArithmetic7045_71_5

end Koala7000.MiddleBanks

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w15GeometryArithmetic7045_72 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w15GeometryArithmetic7045_72 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_72 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_72 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w15GeometryArithmetic7045_72 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_72 : buildRInf 13 238 200 1 = rIL_w15GeometryArithmetic7045_72 := by decide +kernel
private theorem w15GeometryArithmetic7045_72_0 : pluckerChunk 98 29 29 13 127 13 15 cML_w15GeometryArithmetic7045_72 rIL_w15GeometryArithmetic7045_72 238 26 130 0 0 = (127722, 2024616) := by decide +kernel
private theorem w15GeometryArithmetic7045_72_1 : pluckerChunk 98 29 29 13 127 13 15 cML_w15GeometryArithmetic7045_72 rIL_w15GeometryArithmetic7045_72 238 26 104 127722 2024616 = (479932, 11244060) := by decide +kernel
private theorem w15GeometryArithmetic7045_72_2 : pluckerChunk 98 29 29 13 127 13 15 cML_w15GeometryArithmetic7045_72 rIL_w15GeometryArithmetic7045_72 238 26 78 479932 11244060 = (677506, 21350143) := by decide +kernel
private theorem w15GeometryArithmetic7045_72_3 : pluckerChunk 98 29 29 13 127 13 15 cML_w15GeometryArithmetic7045_72 rIL_w15GeometryArithmetic7045_72 238 26 52 677506 21350143 = (722302, 24643746) := by decide +kernel
private theorem w15GeometryArithmetic7045_72_4 : pluckerChunk 98 29 29 13 127 13 15 cML_w15GeometryArithmetic7045_72 rIL_w15GeometryArithmetic7045_72 238 26 26 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem w15GeometryArithmetic7045_72_5 : pluckerChunk 98 29 29 13 127 13 15 cML_w15GeometryArithmetic7045_72 rIL_w15GeometryArithmetic7045_72 238 26 0 722302 24643746 = (722302, 24643746) := by decide +kernel
theorem w15GeometryArithmetic7045_72 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_72 root_w15GeometryArithmetic7045_72 cm_w15GeometryArithmetic7045_72 rl_w15GeometryArithmetic7045_72
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_72_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_72_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_72_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_72_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_72_4]
  exact w15GeometryArithmetic7045_72_5

private theorem w15GeometryArithmetic7045_73_0 : triRankChunk 134 56 56 25 70 114 0 = 438521 := by decide +kernel
private theorem w15GeometryArithmetic7045_73_1 : triRankChunk 134 56 56 25 70 44 438521 = 3666246 := by decide +kernel
private theorem w15GeometryArithmetic7045_73_2 : triRankChunk 134 56 56 25 44 0 3666246 = 5068101 := by decide +kernel
theorem w15GeometryArithmetic7045_73 : triRankFastB 134 183 56 56 25 = 5068101 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_73_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_73_1]
  exact w15GeometryArithmetic7045_73_2

private def cML_w15GeometryArithmetic7045_74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_w15GeometryArithmetic7045_74 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_w15GeometryArithmetic7045_74 : cFastB 56 56 25 239 56 56 = 832 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_74 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_74 : buildCMid 56 56 25 239 (nmin (183 + 1) 56) 0 = cML_w15GeometryArithmetic7045_74 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_74 : buildRInf 25 832 200 1 = rIL_w15GeometryArithmetic7045_74 := by decide +kernel
private theorem w15GeometryArithmetic7045_74_0 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 269 0 0 = (253939, 7067850) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_1 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 243 253939 7067850 = (1721223, 51725976) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_2 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 217 1721223 51725976 = (4180373, 152546976) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_3 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 191 4180373 152546976 = (6112173, 281015498) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_4 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 165 6112173 281015498 = (7481541, 407574996) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_5 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 139 7481541 407574996 = (8288477, 502978985) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_6 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 113 8288477 502978985 = (8553717, 541008989) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_7 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 87 8553717 541008989 = (8560572, 542162550) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_8 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 61 8560572 542162550 = (8560572, 542162550) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_9 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 35 8560572 542162550 = (8560572, 542162550) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_10 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 26 9 8560572 542162550 = (8560572, 542162550) := by decide +kernel
private theorem w15GeometryArithmetic7045_74_11 : pluckerChunk 183 56 56 25 239 25 28 cML_w15GeometryArithmetic7045_74 rIL_w15GeometryArithmetic7045_74 832 9 0 8560572 542162550 = (8560572, 542162550) := by decide +kernel
theorem w15GeometryArithmetic7045_74 : pluckerUGFast 183 56 56 25 239 25 = (8560572, 542162550) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_74 root_w15GeometryArithmetic7045_74 cm_w15GeometryArithmetic7045_74 rl_w15GeometryArithmetic7045_74
  rw [show 56 + 239 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_74_10]
  exact w15GeometryArithmetic7045_74_11

private def cML_w15GeometryArithmetic7045_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_w15GeometryArithmetic7045_75 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814]
private theorem cMF_w15GeometryArithmetic7045_75 : cFastB 56 56 25 239 56 56 = 832 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_75 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_75 : buildCMid 56 56 25 239 (nmin (183 + 1) 56) 0 = cML_w15GeometryArithmetic7045_75 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_75 : buildRInf 20 832 200 1 = rIL_w15GeometryArithmetic7045_75 := by decide +kernel
private theorem w15GeometryArithmetic7045_75_0 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 269 0 0 = (262584, 5995380) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_1 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 243 262584 5995380 = (1784988, 44712051) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_2 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 217 1784988 44712051 = (4357166, 136571710) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_3 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 191 4357166 136571710 = (6406304, 261675208) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_4 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 165 6406304 261675208 = (7893010, 390971258) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_5 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 139 7893010 390971258 = (8817284, 495213396) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_6 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 113 8817284 495213396 = (9187271, 546305593) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_7 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 87 9187271 546305593 = (9214215, 550668584) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_8 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 61 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_9 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 35 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_10 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 26 9 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem w15GeometryArithmetic7045_75_11 : pluckerChunk 183 56 56 25 239 20 28 cML_w15GeometryArithmetic7045_75 rIL_w15GeometryArithmetic7045_75 832 9 0 9214215 550668584 = (9214215, 550668584) := by decide +kernel
theorem w15GeometryArithmetic7045_75 : pluckerUGFast 183 56 56 25 239 20 = (9214215, 550668584) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_75 root_w15GeometryArithmetic7045_75 cm_w15GeometryArithmetic7045_75 rl_w15GeometryArithmetic7045_75
  rw [show 56 + 239 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_75_10]
  exact w15GeometryArithmetic7045_75_11

private theorem w15GeometryArithmetic7045_76_0 : triRankChunk 118 50 50 23 70 92 0 = 418888 := by decide +kernel
private theorem w15GeometryArithmetic7045_76_1 : triRankChunk 118 50 50 23 70 22 418888 = 2957212 := by decide +kernel
private theorem w15GeometryArithmetic7045_76_2 : triRankChunk 118 50 50 23 22 0 2957212 = 3164166 := by decide +kernel
theorem w15GeometryArithmetic7045_76 : triRankFastB 118 161 50 50 23 = 3164166 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_76_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_76_1]
  exact w15GeometryArithmetic7045_76_2

private def cML_w15GeometryArithmetic7045_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_w15GeometryArithmetic7045_77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666]
private theorem cMF_w15GeometryArithmetic7045_77 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_77 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_77 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_w15GeometryArithmetic7045_77 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_77 : buildRInf 20 672 200 1 = rIL_w15GeometryArithmetic7045_77 := by decide +kernel
private theorem w15GeometryArithmetic7045_77_0 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 235 0 0 = (224546, 5127590) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_1 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 209 224546 5127590 = (1499940, 37668719) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_2 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 183 1499940 37668719 = (3180604, 105789390) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_3 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 157 3180604 105789390 = (4407076, 187255684) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_4 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 131 4407076 187255684 = (5179276, 258452186) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_5 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 105 5179276 258452186 = (5500368, 296139835) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_6 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 79 5500368 296139835 = (5524285, 299503144) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_7 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 53 5524285 299503144 = (5524285, 299503144) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_8 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 27 5524285 299503144 = (5524285, 299503144) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_9 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 26 1 5524285 299503144 = (5524285, 299503144) := by decide +kernel
private theorem w15GeometryArithmetic7045_77_10 : pluckerChunk 161 50 50 23 211 20 25 cML_w15GeometryArithmetic7045_77 rIL_w15GeometryArithmetic7045_77 672 1 0 5524285 299503144 = (5524285, 299503144) := by decide +kernel
theorem w15GeometryArithmetic7045_77 : pluckerUGFast 161 50 50 23 211 20 = (5524285, 299503144) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_77 root_w15GeometryArithmetic7045_77 cm_w15GeometryArithmetic7045_77 rl_w15GeometryArithmetic7045_77
  rw [show 50 + 211 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_0]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_1]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_2]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_3]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_4]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_5]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_6]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_7]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_8]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_77_9]
  exact w15GeometryArithmetic7045_77_10

end Koala7000.MiddleBanks

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_w15GeometryArithmetic7045_78 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem cMF_w15GeometryArithmetic7045_78 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_78 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_78 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_w15GeometryArithmetic7045_78 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_78 : buildRInf 16 672 200 1 = rIL_w15GeometryArithmetic7045_78 := by decide +kernel
private theorem w15GeometryArithmetic7045_78_0 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 235 0 0 = (231462, 4359522) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_1 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 209 231462 4359522 = (1550858, 32733135) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_2 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 183 1550858 32733135 = (3309674, 96143825) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_3 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 157 3309674 96143825 = (4615498, 176914905) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_4 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 131 4615498 176914905 = (5467050, 251542497) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_5 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 105 5467050 251542497 = (5865245, 296511365) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_6 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 79 5865245 296511365 = (5916734, 303519174) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_7 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 53 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_8 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 27 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_9 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 26 1 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem w15GeometryArithmetic7045_78_10 : pluckerChunk 161 50 50 23 211 16 25 cML_w15GeometryArithmetic7045_78 rIL_w15GeometryArithmetic7045_78 672 1 0 5916734 303519174 = (5916734, 303519174) := by decide +kernel
theorem w15GeometryArithmetic7045_78 : pluckerUGFast 161 50 50 23 211 16 = (5916734, 303519174) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_78 root_w15GeometryArithmetic7045_78 cm_w15GeometryArithmetic7045_78 rl_w15GeometryArithmetic7045_78
  rw [show 50 + 211 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_0]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_1]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_2]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_3]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_4]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_5]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_6]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_7]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_8]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_78_9]
  exact w15GeometryArithmetic7045_78_10

private theorem w15GeometryArithmetic7045_79_0 : triRankChunk 208 92 92 43 70 214 0 = 805126 := by decide +kernel
private theorem w15GeometryArithmetic7045_79_1 : triRankChunk 208 92 92 43 70 144 805126 = 6587084 := by decide +kernel
private theorem w15GeometryArithmetic7045_79_2 : triRankChunk 208 92 92 43 70 74 6587084 = 21772609 := by decide +kernel
private theorem w15GeometryArithmetic7045_79_3 : triRankChunk 208 92 92 43 70 4 21772609 = 31470459 := by decide +kernel
private theorem w15GeometryArithmetic7045_79_4 : triRankChunk 208 92 92 43 4 0 31470459 = 31474574 := by decide +kernel
theorem w15GeometryArithmetic7045_79 : triRankFastB 208 283 92 92 43 = 31474574 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 70 + 214 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_79_0]
  rw [show 214 = 70 + 144 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_79_1]
  rw [show 144 = 70 + 74 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_79_2]
  rw [show 74 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_79_3]
  exact w15GeometryArithmetic7045_79_4

private def cML_w15GeometryArithmetic7045_80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_w15GeometryArithmetic7045_80 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153]
private theorem cMF_w15GeometryArithmetic7045_80 : cFastB 92 92 43 375 92 92 = 2200 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_80 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_80 : buildCMid 92 92 43 375 (nmin (283 + 1) 92) 0 = cML_w15GeometryArithmetic7045_80 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_80 : buildRInf 2 2200 200 1 = rIL_w15GeometryArithmetic7045_80 := by decide +kernel
private theorem w15GeometryArithmetic7045_80_0 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 441 0 0 = (466606, 2250982) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_1 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 415 466606 2250982 = (3289842, 23070579) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_2 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 389 3289842 23070579 = (10299809, 95098310) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_3 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 363 10299809 95098310 = (22196205, 262691844) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_4 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 337 22196205 262691844 = (34364243, 571940692) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_5 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 311 34364243 571940692 = (45452513, 1058106047) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_6 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 285 45452513 1058106047 = (55164765, 1714458925) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_7 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 259 55164765 1714458925 = (63396391, 2482630719) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_8 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 233 63396391 2482630719 = (70140817, 3286226265) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_9 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 207 70140817 3286226265 = (75398043, 4047911163) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_10 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 181 75398043 4047911163 = (79168107, 4690358043) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_11 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 155 79168107 4690358043 = (81481210, 5142577068) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_12 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 129 81481210 5142577068 = (82538981, 5375682148) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_13 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 103 82538981 5375682148 = (82772032, 5432914910) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_14 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 77 82772032 5432914910 = (82773653, 5433357475) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_15 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 51 82773653 5433357475 = (82773653, 5433357475) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_16 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 26 25 82773653 5433357475 = (82773653, 5433357475) := by decide +kernel
private theorem w15GeometryArithmetic7045_80_17 : pluckerChunk 283 92 92 43 375 2 46 cML_w15GeometryArithmetic7045_80 rIL_w15GeometryArithmetic7045_80 2200 25 0 82773653 5433357475 = (82773653, 5433357475) := by decide +kernel
theorem w15GeometryArithmetic7045_80 : pluckerUGFast 283 92 92 43 375 2 = (82773653, 5433357475) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_80 root_w15GeometryArithmetic7045_80 cm_w15GeometryArithmetic7045_80 rl_w15GeometryArithmetic7045_80
  rw [show 92 + 375 = 26 + 441 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_0]
  rw [show 441 = 26 + 415 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_1]
  rw [show 415 = 26 + 389 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_2]
  rw [show 389 = 26 + 363 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_3]
  rw [show 363 = 26 + 337 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_4]
  rw [show 337 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_5]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_6]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_7]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_8]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_9]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_10]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_11]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_12]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_13]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_14]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_15]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_80_16]
  exact w15GeometryArithmetic7045_80_17

private theorem w15GeometryArithmetic7045_81_0 : triRankChunk 135 58 58 26 70 115 0 = 487084 := by decide +kernel
private theorem w15GeometryArithmetic7045_81_1 : triRankChunk 135 58 58 26 70 45 487084 = 3942459 := by decide +kernel
private theorem w15GeometryArithmetic7045_81_2 : triRankChunk 135 58 58 26 45 0 3942459 = 5453679 := by decide +kernel
theorem w15GeometryArithmetic7045_81 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_81_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_81_1]
  exact w15GeometryArithmetic7045_81_2

private def cML_w15GeometryArithmetic7045_82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_w15GeometryArithmetic7045_82 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w15GeometryArithmetic7045_82 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_82 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_82 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_w15GeometryArithmetic7045_82 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_82 : buildRInf 36 891 200 1 = rIL_w15GeometryArithmetic7045_82 := by decide +kernel
private theorem w15GeometryArithmetic7045_82_0 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 274 0 0 = (236649, 9190089) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_1 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 248 236649 9190089 = (1593693, 65434569) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_2 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 222 1593693 65434569 = (3978063, 186547520) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_3 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 196 3978063 186547520 = (5830784, 327079197) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_4 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 170 5830784 327079197 = (7081189, 454330854) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_5 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 144 7081189 454330854 = (7729534, 537011937) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_6 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 118 7729534 537011937 = (7858572, 556636354) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_7 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 92 7858572 556636354 = (7858572, 556636354) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_8 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 66 7858572 556636354 = (7858572, 556636354) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_9 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 40 7858572 556636354 = (7858572, 556636354) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_10 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 26 14 7858572 556636354 = (7858572, 556636354) := by decide +kernel
private theorem w15GeometryArithmetic7045_82_11 : pluckerChunk 184 58 58 26 242 36 29 cML_w15GeometryArithmetic7045_82 rIL_w15GeometryArithmetic7045_82 891 14 0 7858572 556636354 = (7858572, 556636354) := by decide +kernel
theorem w15GeometryArithmetic7045_82 : pluckerUGFast 184 58 58 26 242 36 = (7858572, 556636354) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_82 root_w15GeometryArithmetic7045_82 cm_w15GeometryArithmetic7045_82 rl_w15GeometryArithmetic7045_82
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_82_10]
  exact w15GeometryArithmetic7045_82_11

private def cML_w15GeometryArithmetic7045_83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_w15GeometryArithmetic7045_83 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858]
private theorem cMF_w15GeometryArithmetic7045_83 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_83 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_83 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_w15GeometryArithmetic7045_83 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_83 : buildRInf 11 891 200 1 = rIL_w15GeometryArithmetic7045_83 := by decide +kernel
private theorem w15GeometryArithmetic7045_83_0 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 274 0 0 = (279874, 3870964) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_1 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 248 279874 3870964 = (1912518, 30683769) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_2 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 222 1912518 30683769 = (4898398, 103027407) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_3 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 196 4898398 103027407 = (7411808, 221547643) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_4 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 170 7411808 221547643 = (9323575, 361114356) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_5 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 144 9323575 361114356 = (10633026, 490471441) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_6 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 118 10633026 490471441 = (11340571, 578352641) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_7 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 92 11340571 578352641 = (11526119, 605914298) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_8 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 66 11526119 605914298 = (11528811, 606379345) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_9 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 40 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_10 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 26 14 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem w15GeometryArithmetic7045_83_11 : pluckerChunk 184 58 58 26 242 11 29 cML_w15GeometryArithmetic7045_83 rIL_w15GeometryArithmetic7045_83 891 14 0 11528811 606379345 = (11528811, 606379345) := by decide +kernel
theorem w15GeometryArithmetic7045_83 : pluckerUGFast 184 58 58 26 242 11 = (11528811, 606379345) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_83 root_w15GeometryArithmetic7045_83 cm_w15GeometryArithmetic7045_83 rl_w15GeometryArithmetic7045_83
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_83_10]
  exact w15GeometryArithmetic7045_83_11

end Koala7000.MiddleBanks

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15GeometryArithmetic7045_84_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem w15GeometryArithmetic7045_84_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem w15GeometryArithmetic7045_84_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
theorem w15GeometryArithmetic7045_84 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_84_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_84_1]
  exact w15GeometryArithmetic7045_84_2

private def cML_w15GeometryArithmetic7045_85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w15GeometryArithmetic7045_85 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem cMF_w15GeometryArithmetic7045_85 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_85 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_85 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w15GeometryArithmetic7045_85 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_85 : buildRInf 28 896 200 1 = rIL_w15GeometryArithmetic7045_85 := by decide +kernel
private theorem w15GeometryArithmetic7045_85_0 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 274 0 0 = (250481, 7723113) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_1 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 248 250481 7723113 = (1695717, 56048721) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_2 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 222 1695717 56048721 = (4275282, 166215552) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_3 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 196 4275282 166215552 = (6327176, 305237162) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_4 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 170 6327176 305237162 = (7773374, 440720588) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_5 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 144 7773374 440720588 = (8613876, 541169512) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_6 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 118 8613876 541169512 = (8877243, 579284500) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_7 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 92 8877243 579284500 = (8882560, 580189434) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_8 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 66 8882560 580189434 = (8882560, 580189434) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_9 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 40 8882560 580189434 = (8882560, 580189434) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_10 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 26 14 8882560 580189434 = (8882560, 580189434) := by decide +kernel
private theorem w15GeometryArithmetic7045_85_11 : pluckerChunk 184 58 58 27 242 28 29 cML_w15GeometryArithmetic7045_85 rIL_w15GeometryArithmetic7045_85 896 14 0 8882560 580189434 = (8882560, 580189434) := by decide +kernel
theorem w15GeometryArithmetic7045_85 : pluckerUGFast 184 58 58 27 242 28 = (8882560, 580189434) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_85 root_w15GeometryArithmetic7045_85 cm_w15GeometryArithmetic7045_85 rl_w15GeometryArithmetic7045_85
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_85_10]
  exact w15GeometryArithmetic7045_85_11

private def cML_w15GeometryArithmetic7045_86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_w15GeometryArithmetic7045_86 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874]
private theorem cMF_w15GeometryArithmetic7045_86 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_86 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_86 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_w15GeometryArithmetic7045_86 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_86 : buildRInf 19 896 200 1 = rIL_w15GeometryArithmetic7045_86 := by decide +kernel
private theorem w15GeometryArithmetic7045_86_0 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 274 0 0 = (266042, 5808228) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_1 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 248 266042 5808228 = (1810494, 43538433) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_2 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 222 1810494 43538433 = (4604983, 136454665) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_3 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 196 4604983 136454665 = (6884845, 268496445) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_4 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 170 6884845 268496445 = (8559011, 408854377) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_5 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 144 8559011 408854377 = (9627481, 526032269) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_6 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 118 9627481 526032269 = (10095475, 589255634) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_7 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 92 10095475 589255634 = (10147334, 597499606) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_8 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 66 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_9 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 40 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_10 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 26 14 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem w15GeometryArithmetic7045_86_11 : pluckerChunk 184 58 58 27 242 19 29 cML_w15GeometryArithmetic7045_86 rIL_w15GeometryArithmetic7045_86 896 14 0 10147334 597499606 = (10147334, 597499606) := by decide +kernel
theorem w15GeometryArithmetic7045_86 : pluckerUGFast 184 58 58 27 242 19 = (10147334, 597499606) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_86 root_w15GeometryArithmetic7045_86 cm_w15GeometryArithmetic7045_86 rl_w15GeometryArithmetic7045_86
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_86_10]
  exact w15GeometryArithmetic7045_86_11

private theorem w15GeometryArithmetic7045_87_0 : triRankChunk 118 49 49 19 70 92 0 = 380994 := by decide +kernel
private theorem w15GeometryArithmetic7045_87_1 : triRankChunk 118 49 49 19 70 22 380994 = 2735946 := by decide +kernel
private theorem w15GeometryArithmetic7045_87_2 : triRankChunk 118 49 49 19 22 0 2735946 = 2942511 := by decide +kernel
theorem w15GeometryArithmetic7045_87 : triRankFastB 118 161 49 49 19 = 2942511 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_87_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_87_1]
  exact w15GeometryArithmetic7045_87_2

private def cML_w15GeometryArithmetic7045_88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_w15GeometryArithmetic7045_88 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem cMF_w15GeometryArithmetic7045_88 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_88 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_88 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_w15GeometryArithmetic7045_88 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_88 : buildRInf 17 620 200 1 = rIL_w15GeometryArithmetic7045_88 := by decide +kernel
private theorem w15GeometryArithmetic7045_88_0 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 233 0 0 = (229733, 4556726) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_1 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 207 229733 4556726 = (1509817, 33698463) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_2 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 181 1509817 33698463 = (3099552, 95097625) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_3 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 155 3099552 95097625 = (4270566, 170621879) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_4 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 129 4270566 170621879 = (5022460, 238512741) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_5 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 103 5022460 238512741 = (5356530, 277128558) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_6 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 77 5356530 277128558 = (5389720, 281735430) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_7 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 51 5389720 281735430 = (5389720, 281735430) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_8 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 26 25 5389720 281735430 = (5389720, 281735430) := by decide +kernel
private theorem w15GeometryArithmetic7045_88_9 : pluckerChunk 161 49 49 19 210 17 24 cML_w15GeometryArithmetic7045_88 rIL_w15GeometryArithmetic7045_88 620 25 0 5389720 281735430 = (5389720, 281735430) := by decide +kernel
theorem w15GeometryArithmetic7045_88 : pluckerUGFast 161 49 49 19 210 17 = (5389720, 281735430) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_88 root_w15GeometryArithmetic7045_88 cm_w15GeometryArithmetic7045_88 rl_w15GeometryArithmetic7045_88
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_88_8]
  exact w15GeometryArithmetic7045_88_9

private def cML_w15GeometryArithmetic7045_89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_w15GeometryArithmetic7045_89 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_w15GeometryArithmetic7045_89 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_89 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_89 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_w15GeometryArithmetic7045_89 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_89 : buildRInf 19 620 200 1 = rIL_w15GeometryArithmetic7045_89 := by decide +kernel
private theorem w15GeometryArithmetic7045_89_0 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 233 0 0 = (226275, 4940760) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_1 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 207 226275 4940760 = (1484770, 36118526) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_2 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 181 1484770 36118526 = (3038821, 99587506) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_3 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 155 3038821 99587506 = (4173851, 175337596) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_4 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 129 4173851 175337596 = (4889761, 241583126) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_5 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 103 4889761 241583126 = (5188952, 276818451) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_6 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 77 5188952 276818451 = (5211001, 279928887) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_7 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 51 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_8 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 26 25 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem w15GeometryArithmetic7045_89_9 : pluckerChunk 161 49 49 19 210 19 24 cML_w15GeometryArithmetic7045_89 rIL_w15GeometryArithmetic7045_89 620 25 0 5211001 279928887 = (5211001, 279928887) := by decide +kernel
theorem w15GeometryArithmetic7045_89 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_89 root_w15GeometryArithmetic7045_89 cm_w15GeometryArithmetic7045_89 rl_w15GeometryArithmetic7045_89
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_89_8]
  exact w15GeometryArithmetic7045_89_9

end Koala7000.MiddleBanks

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15GeometryArithmetic7045_90_0 : triRankChunk 109 45 45 18 70 80 0 = 352560 := by decide +kernel
private theorem w15GeometryArithmetic7045_90_1 : triRankChunk 109 45 45 18 70 10 352560 = 2138544 := by decide +kernel
private theorem w15GeometryArithmetic7045_90_2 : triRankChunk 109 45 45 18 10 0 2138544 = 2161039 := by decide +kernel
theorem w15GeometryArithmetic7045_90 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_90_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_90_1]
  exact w15GeometryArithmetic7045_90_2

private def cML_w15GeometryArithmetic7045_91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w15GeometryArithmetic7045_91 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem cMF_w15GeometryArithmetic7045_91 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_91 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_91 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w15GeometryArithmetic7045_91 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_91 : buildRInf 15 532 200 1 = rIL_w15GeometryArithmetic7045_91 := by decide +kernel
private theorem w15GeometryArithmetic7045_91_0 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 213 0 0 = (212443, 3789260) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_1 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 187 212443 3789260 = (1335525, 27859400) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_2 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 161 1335525 27859400 = (2543029, 75960876) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_3 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 135 2543029 75960876 = (3390967, 131647234) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_4 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 109 3390967 131647234 = (3879273, 176222856) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_5 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 83 3879273 176222856 = (4022518, 192768684) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_6 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 57 4022518 192768684 = (4023984, 192973325) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_7 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 31 4023984 192973325 = (4023984, 192973325) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_8 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 26 5 4023984 192973325 = (4023984, 192973325) := by decide +kernel
private theorem w15GeometryArithmetic7045_91_9 : pluckerChunk 149 45 45 18 194 15 23 cML_w15GeometryArithmetic7045_91 rIL_w15GeometryArithmetic7045_91 532 5 0 4023984 192973325 = (4023984, 192973325) := by decide +kernel
theorem w15GeometryArithmetic7045_91 : pluckerUGFast 149 45 45 18 194 15 = (4023984, 192973325) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_91 root_w15GeometryArithmetic7045_91 cm_w15GeometryArithmetic7045_91 rl_w15GeometryArithmetic7045_91
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_91_8]
  exact w15GeometryArithmetic7045_91_9

private def cML_w15GeometryArithmetic7045_92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w15GeometryArithmetic7045_92 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w15GeometryArithmetic7045_92 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_92 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_92 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w15GeometryArithmetic7045_92 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_92 : buildRInf 18 532 200 1 = rIL_w15GeometryArithmetic7045_92 := by decide +kernel
private theorem w15GeometryArithmetic7045_92_0 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 213 0 0 = (207256, 4318628) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_1 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 187 207256 4318628 = (1298832, 31047040) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_2 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 161 1298832 31047040 = (2460017, 81204676) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_3 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 135 2460017 81204676 = (3261571, 136540398) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_4 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 109 3261571 136540398 = (3703493, 178353395) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_5 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 83 3703493 178353395 = (3810127, 190983224) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_6 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 57 3810127 190983224 = (3810222, 190996991) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_7 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 31 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_8 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 26 5 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w15GeometryArithmetic7045_92_9 : pluckerChunk 149 45 45 18 194 18 23 cML_w15GeometryArithmetic7045_92 rIL_w15GeometryArithmetic7045_92 532 5 0 3810222 190996991 = (3810222, 190996991) := by decide +kernel
theorem w15GeometryArithmetic7045_92 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_92 root_w15GeometryArithmetic7045_92 cm_w15GeometryArithmetic7045_92 rl_w15GeometryArithmetic7045_92
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_92_8]
  exact w15GeometryArithmetic7045_92_9

private theorem w15GeometryArithmetic7045_93_0 : triRankChunk 103 42 42 17 70 72 0 = 326110 := by decide +kernel
private theorem w15GeometryArithmetic7045_93_1 : triRankChunk 103 42 42 17 70 2 326110 = 1705963 := by decide +kernel
private theorem w15GeometryArithmetic7045_93_2 : triRankChunk 103 42 42 17 2 0 1705963 = 1706372 := by decide +kernel
theorem w15GeometryArithmetic7045_93 : triRankFastB 103 141 42 42 17 = 1706372 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_93_0]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_93_1]
  exact w15GeometryArithmetic7045_93_2

private def cML_w15GeometryArithmetic7045_94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_w15GeometryArithmetic7045_94 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441]
private theorem cMF_w15GeometryArithmetic7045_94 : cFastB 42 42 17 183 42 42 = 468 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_94 : Nat.sqrt 468 = 21 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_94 : buildCMid 42 42 17 183 (nmin (141 + 1) 42) 0 = cML_w15GeometryArithmetic7045_94 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_94 : buildRInf 14 468 200 1 = rIL_w15GeometryArithmetic7045_94 := by decide +kernel
private theorem w15GeometryArithmetic7045_94_0 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 199 0 0 = (200340, 3373320) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_1 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 173 200340 3373320 = (1194005, 24467068) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_2 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 147 1194005 24467068 = (2157304, 64334577) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_3 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 121 2157304 64334577 = (2804236, 107787519) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_4 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 95 2804236 107787519 = (3134805, 138375112) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_5 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 69 3134805 138375112 = (3191350, 144898640) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_6 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 43 3191350 144898640 = (3191350, 144898640) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_7 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 26 17 3191350 144898640 = (3191350, 144898640) := by decide +kernel
private theorem w15GeometryArithmetic7045_94_8 : pluckerChunk 141 42 42 17 183 14 21 cML_w15GeometryArithmetic7045_94 rIL_w15GeometryArithmetic7045_94 468 17 0 3191350 144898640 = (3191350, 144898640) := by decide +kernel
theorem w15GeometryArithmetic7045_94 : pluckerUGFast 141 42 42 17 183 14 = (3191350, 144898640) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_94 root_w15GeometryArithmetic7045_94 cm_w15GeometryArithmetic7045_94 rl_w15GeometryArithmetic7045_94
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_94_7]
  exact w15GeometryArithmetic7045_94_8

private def cML_w15GeometryArithmetic7045_95 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_w15GeometryArithmetic7045_95 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_w15GeometryArithmetic7045_95 : cFastB 42 42 17 183 42 42 = 468 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_95 : Nat.sqrt 468 = 21 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_95 : buildCMid 42 42 17 183 (nmin (141 + 1) 42) 0 = cML_w15GeometryArithmetic7045_95 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_95 : buildRInf 17 468 200 1 = rIL_w15GeometryArithmetic7045_95 := by decide +kernel
private theorem w15GeometryArithmetic7045_95_0 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 199 0 0 = (195153, 3871566) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_1 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 173 195153 3871566 = (1158533, 27304397) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_2 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 147 1158533 27304397 = (2081091, 68581529) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_3 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 121 2081091 68581529 = (2687281, 111325581) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_4 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 95 2687281 111325581 = (2977184, 139093011) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_5 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 69 2977184 139093011 = (3013114, 143344652) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_6 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 43 3013114 143344652 = (3013114, 143344652) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_7 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 26 17 3013114 143344652 = (3013114, 143344652) := by decide +kernel
private theorem w15GeometryArithmetic7045_95_8 : pluckerChunk 141 42 42 17 183 17 21 cML_w15GeometryArithmetic7045_95 rIL_w15GeometryArithmetic7045_95 468 17 0 3013114 143344652 = (3013114, 143344652) := by decide +kernel
theorem w15GeometryArithmetic7045_95 : pluckerUGFast 141 42 42 17 183 17 = (3013114, 143344652) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_95 root_w15GeometryArithmetic7045_95 cm_w15GeometryArithmetic7045_95 rl_w15GeometryArithmetic7045_95
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_95_7]
  exact w15GeometryArithmetic7045_95_8

end Koala7000.MiddleBanks

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15GeometryArithmetic7045_96_0 : triRankChunk 98 40 40 15 70 65 0 = 310020 := by decide +kernel
private theorem w15GeometryArithmetic7045_96_1 : triRankChunk 98 40 40 15 65 0 310020 = 1374526 := by decide +kernel
theorem w15GeometryArithmetic7045_96 : triRankFastB 98 134 40 40 15 = 1374526 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_96_0]
  exact w15GeometryArithmetic7045_96_1

private def cML_w15GeometryArithmetic7045_97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_w15GeometryArithmetic7045_97 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402]
private theorem cMF_w15GeometryArithmetic7045_97 : cFastB 40 40 15 174 40 40 = 416 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_97 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_97 : buildCMid 40 40 15 174 (nmin (134 + 1) 40) 0 = cML_w15GeometryArithmetic7045_97 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_97 : buildRInf 11 416 200 1 = rIL_w15GeometryArithmetic7045_97 := by decide +kernel
private theorem w15GeometryArithmetic7045_97_0 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 188 0 0 = (193424, 2676764) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_1 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 162 193424 2676764 = (1085639, 19532200) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_2 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 136 1085639 19532200 = (1893142, 51693788) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_3 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 110 1893142 51693788 = (2419434, 86193994) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_4 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 84 2419434 86193994 = (2664660, 108424211) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_5 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 58 2664660 108424211 = (2692505, 111567165) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_6 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 32 2692505 111567165 = (2692505, 111567165) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_7 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 26 6 2692505 111567165 = (2692505, 111567165) := by decide +kernel
private theorem w15GeometryArithmetic7045_97_8 : pluckerChunk 134 40 40 15 174 11 20 cML_w15GeometryArithmetic7045_97 rIL_w15GeometryArithmetic7045_97 416 6 0 2692505 111567165 = (2692505, 111567165) := by decide +kernel
theorem w15GeometryArithmetic7045_97 : pluckerUGFast 134 40 40 15 174 11 = (2692505, 111567165) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_97 root_w15GeometryArithmetic7045_97 cm_w15GeometryArithmetic7045_97 rl_w15GeometryArithmetic7045_97
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_97_7]
  exact w15GeometryArithmetic7045_97_8

private def cML_w15GeometryArithmetic7045_98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_w15GeometryArithmetic7045_98 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_w15GeometryArithmetic7045_98 : cFastB 40 40 15 174 40 40 = 416 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_98 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_98 : buildCMid 40 40 15 174 (nmin (134 + 1) 40) 0 = cML_w15GeometryArithmetic7045_98 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_98 : buildRInf 15 416 200 1 = rIL_w15GeometryArithmetic7045_98 := by decide +kernel
private theorem w15GeometryArithmetic7045_98_0 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 188 0 0 = (186508, 3327260) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_1 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 162 186508 3327260 = (1040081, 23046195) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_2 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 136 1040081 23046195 = (1796629, 56755923) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_3 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 110 1796629 56755923 = (2271961, 90154691) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_4 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 84 2271961 90154691 = (2466992, 108710768) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_5 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 58 2466992 108710768 = (2478205, 110028198) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_6 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 32 2478205 110028198 = (2478205, 110028198) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_7 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 26 6 2478205 110028198 = (2478205, 110028198) := by decide +kernel
private theorem w15GeometryArithmetic7045_98_8 : pluckerChunk 134 40 40 15 174 15 20 cML_w15GeometryArithmetic7045_98 rIL_w15GeometryArithmetic7045_98 416 6 0 2478205 110028198 = (2478205, 110028198) := by decide +kernel
theorem w15GeometryArithmetic7045_98 : pluckerUGFast 134 40 40 15 174 15 = (2478205, 110028198) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_98 root_w15GeometryArithmetic7045_98 cm_w15GeometryArithmetic7045_98 rl_w15GeometryArithmetic7045_98
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_98_7]
  exact w15GeometryArithmetic7045_98_8

private theorem w15GeometryArithmetic7045_99_0 : triRankChunk 93 38 38 15 70 58 0 = 305906 := by decide +kernel
private theorem w15GeometryArithmetic7045_99_1 : triRankChunk 93 38 38 15 58 0 305906 = 1142870 := by decide +kernel
theorem w15GeometryArithmetic7045_99 : triRankFastB 93 127 38 38 15 = 1142870 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_99_0]
  exact w15GeometryArithmetic7045_99_1

private def cML_w15GeometryArithmetic7045_100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_w15GeometryArithmetic7045_100 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem cMF_w15GeometryArithmetic7045_100 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_100 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_100 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_w15GeometryArithmetic7045_100 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_100 : buildRInf 11 384 200 1 = rIL_w15GeometryArithmetic7045_100 := by decide +kernel
private theorem w15GeometryArithmetic7045_100_0 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 26 177 0 0 = (181321, 2509576) := by decide +kernel
private theorem w15GeometryArithmetic7045_100_1 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 26 151 181321 2509576 = (972196, 17975345) := by decide +kernel
private theorem w15GeometryArithmetic7045_100_2 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 26 125 972196 17975345 = (1639980, 45695479) := by decide +kernel
private theorem w15GeometryArithmetic7045_100_3 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 26 99 1639980 45695479 = (2048180, 73096541) := by decide +kernel
private theorem w15GeometryArithmetic7045_100_4 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 26 73 2048180 73096541 = (2199196, 86920613) := by decide +kernel
private theorem w15GeometryArithmetic7045_100_5 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 26 47 2199196 86920613 = (2204577, 87531792) := by decide +kernel
private theorem w15GeometryArithmetic7045_100_6 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 26 21 2204577 87531792 = (2204577, 87531792) := by decide +kernel
private theorem w15GeometryArithmetic7045_100_7 : pluckerChunk 127 38 38 15 165 11 19 cML_w15GeometryArithmetic7045_100 rIL_w15GeometryArithmetic7045_100 384 21 0 2204577 87531792 = (2204577, 87531792) := by decide +kernel
theorem w15GeometryArithmetic7045_100 : pluckerUGFast 127 38 38 15 165 11 = (2204577, 87531792) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_100 root_w15GeometryArithmetic7045_100 cm_w15GeometryArithmetic7045_100 rl_w15GeometryArithmetic7045_100
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_100_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_100_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_100_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_100_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_100_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_100_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_100_6]
  exact w15GeometryArithmetic7045_100_7

private def cML_w15GeometryArithmetic7045_101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_w15GeometryArithmetic7045_101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_w15GeometryArithmetic7045_101 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_101 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_101 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_w15GeometryArithmetic7045_101 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_101 : buildRInf 15 384 200 1 = rIL_w15GeometryArithmetic7045_101 := by decide +kernel
private theorem w15GeometryArithmetic7045_101_0 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 26 177 0 0 = (174405, 3111660) := by decide +kernel
private theorem w15GeometryArithmetic7045_101_1 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 26 151 174405 3111660 = (928047, 21042466) := by decide +kernel
private theorem w15GeometryArithmetic7045_101_2 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 26 125 928047 21042466 = (1549707, 49724054) := by decide +kernel
private theorem w15GeometryArithmetic7045_101_3 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 26 99 1549707 49724054 = (1911783, 75688122) := by decide +kernel
private theorem w15GeometryArithmetic7045_101_4 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 26 73 1911783 75688122 = (2020835, 86115400) := by decide +kernel
private theorem w15GeometryArithmetic7045_101_5 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 26 47 2020835 86115400 = (2021589, 86205349) := by decide +kernel
private theorem w15GeometryArithmetic7045_101_6 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 26 21 2021589 86205349 = (2021589, 86205349) := by decide +kernel
private theorem w15GeometryArithmetic7045_101_7 : pluckerChunk 127 38 38 15 165 15 19 cML_w15GeometryArithmetic7045_101 rIL_w15GeometryArithmetic7045_101 384 21 0 2021589 86205349 = (2021589, 86205349) := by decide +kernel
theorem w15GeometryArithmetic7045_101 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_101 root_w15GeometryArithmetic7045_101 cm_w15GeometryArithmetic7045_101 rl_w15GeometryArithmetic7045_101
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_101_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_101_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_101_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_101_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_101_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_101_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_101_6]
  exact w15GeometryArithmetic7045_101_7

end Koala7000.MiddleBanks

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w15GeometryArithmetic7045_102_0 : triRankChunk 91 37 37 15 70 55 0 = 303302 := by decide +kernel
private theorem w15GeometryArithmetic7045_102_1 : triRankChunk 91 37 37 15 55 0 303302 = 1050710 := by decide +kernel
theorem w15GeometryArithmetic7045_102 : triRankFastB 91 124 37 37 15 = 1050710 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_102_0]
  exact w15GeometryArithmetic7045_102_1

private def cML_w15GeometryArithmetic7045_103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_w15GeometryArithmetic7045_103 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349]
private theorem cMF_w15GeometryArithmetic7045_103 : cFastB 37 37 15 161 37 37 = 368 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_103 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_103 : buildCMid 37 37 15 161 (nmin (124 + 1) 37) 0 = cML_w15GeometryArithmetic7045_103 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_103 : buildRInf 9 368 200 1 = rIL_w15GeometryArithmetic7045_103 := by decide +kernel
private theorem w15GeometryArithmetic7045_103_0 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 26 172 0 0 = (179592, 2126508) := by decide +kernel
private theorem w15GeometryArithmetic7045_103_1 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 26 146 179592 2126508 = (942895, 15651958) := by decide +kernel
private theorem w15GeometryArithmetic7045_103_2 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 26 120 942895 15651958 = (1575137, 40788212) := by decide +kernel
private theorem w15GeometryArithmetic7045_103_3 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 26 94 1575137 40788212 = (1958611, 65839290) := by decide +kernel
private theorem w15GeometryArithmetic7045_103_4 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 26 68 1958611 65839290 = (2096446, 78180993) := by decide +kernel
private theorem w15GeometryArithmetic7045_103_5 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 26 42 2096446 78180993 = (2100921, 78678978) := by decide +kernel
private theorem w15GeometryArithmetic7045_103_6 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 26 16 2100921 78678978 = (2100921, 78678978) := by decide +kernel
private theorem w15GeometryArithmetic7045_103_7 : pluckerChunk 124 37 37 15 161 9 19 cML_w15GeometryArithmetic7045_103 rIL_w15GeometryArithmetic7045_103 368 16 0 2100921 78678978 = (2100921, 78678978) := by decide +kernel
theorem w15GeometryArithmetic7045_103 : pluckerUGFast 124 37 37 15 161 9 = (2100921, 78678978) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_103 root_w15GeometryArithmetic7045_103 cm_w15GeometryArithmetic7045_103 rl_w15GeometryArithmetic7045_103
  rw [show 37 + 161 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_103_0]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_103_1]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_103_2]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_103_3]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_103_4]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_103_5]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_103_6]
  exact w15GeometryArithmetic7045_103_7

private def cML_w15GeometryArithmetic7045_104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_w15GeometryArithmetic7045_104 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem cMF_w15GeometryArithmetic7045_104 : cFastB 37 37 15 161 37 37 = 368 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_104 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_104 : buildCMid 37 37 15 161 (nmin (124 + 1) 37) 0 = cML_w15GeometryArithmetic7045_104 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_104 : buildRInf 15 368 200 1 = rIL_w15GeometryArithmetic7045_104 := by decide +kernel
private theorem w15GeometryArithmetic7045_104_0 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 26 172 0 0 = (169218, 3019260) := by decide +kernel
private theorem w15GeometryArithmetic7045_104_1 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 26 146 169218 3019260 = (877125, 20135061) := by decide +kernel
private theorem w15GeometryArithmetic7045_104_2 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 26 120 877125 20135061 = (1440779, 46593155) := by decide +kernel
private theorem w15GeometryArithmetic7045_104_3 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 26 94 1440779 46593155 = (1755665, 69399497) := by decide +kernel
private theorem w15GeometryArithmetic7045_104_4 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 26 68 1755665 69399497 = (1833903, 76886016) := by decide +kernel
private theorem w15GeometryArithmetic7045_104_5 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 26 42 1833903 76886016 = (1833929, 76889171) := by decide +kernel
private theorem w15GeometryArithmetic7045_104_6 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 26 16 1833929 76889171 = (1833929, 76889171) := by decide +kernel
private theorem w15GeometryArithmetic7045_104_7 : pluckerChunk 124 37 37 15 161 15 19 cML_w15GeometryArithmetic7045_104 rIL_w15GeometryArithmetic7045_104 368 16 0 1833929 76889171 = (1833929, 76889171) := by decide +kernel
theorem w15GeometryArithmetic7045_104 : pluckerUGFast 124 37 37 15 161 15 = (1833929, 76889171) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_104 root_w15GeometryArithmetic7045_104 cm_w15GeometryArithmetic7045_104 rl_w15GeometryArithmetic7045_104
  rw [show 37 + 161 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_104_0]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_104_1]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_104_2]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_104_3]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_104_4]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_104_5]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_104_6]
  exact w15GeometryArithmetic7045_104_7

private def cML_w15GeometryArithmetic7045_105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w15GeometryArithmetic7045_105 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333]
private theorem cMF_w15GeometryArithmetic7045_105 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_105 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_105 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_w15GeometryArithmetic7045_105 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_105 : buildRInf 8 336 200 1 = rIL_w15GeometryArithmetic7045_105 := by decide +kernel
private theorem w15GeometryArithmetic7045_105_0 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 26 160 0 0 = (167489, 1816037) := by decide +kernel
private theorem w15GeometryArithmetic7045_105_1 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 26 134 167489 1816037 = (829825, 13327982) := by decide +kernel
private theorem w15GeometryArithmetic7045_105_2 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 26 108 829825 13327982 = (1341635, 33859324) := by decide +kernel
private theorem w15GeometryArithmetic7045_105_3 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 26 82 1341635 33859324 = (1626309, 52499218) := by decide +kernel
private theorem w15GeometryArithmetic7045_105_4 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 26 56 1626309 52499218 = (1697123, 58762472) := by decide +kernel
private theorem w15GeometryArithmetic7045_105_5 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 26 30 1697123 58762472 = (1697224, 58773780) := by decide +kernel
private theorem w15GeometryArithmetic7045_105_6 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 26 4 1697224 58773780 = (1697224, 58773780) := by decide +kernel
private theorem w15GeometryArithmetic7045_105_7 : pluckerChunk 116 35 35 15 151 8 18 cML_w15GeometryArithmetic7045_105 rIL_w15GeometryArithmetic7045_105 336 4 0 1697224 58773780 = (1697224, 58773780) := by decide +kernel
theorem w15GeometryArithmetic7045_105 : pluckerUGFast 116 35 35 15 151 8 = (1697224, 58773780) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_105 root_w15GeometryArithmetic7045_105 cm_w15GeometryArithmetic7045_105 rl_w15GeometryArithmetic7045_105
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_105_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_105_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_105_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_105_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_105_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_105_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_105_6]
  exact w15GeometryArithmetic7045_105_7

private theorem w15GeometryArithmetic7045_106_0 : triRankChunk 82 34 34 15 70 43 0 = 292630 := by decide +kernel
private theorem w15GeometryArithmetic7045_106_1 : triRankChunk 82 34 34 15 43 0 292630 = 738150 := by decide +kernel
theorem w15GeometryArithmetic7045_106 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_106_0]
  exact w15GeometryArithmetic7045_106_1

private def cML_w15GeometryArithmetic7045_107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_w15GeometryArithmetic7045_107 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem cMF_w15GeometryArithmetic7045_107 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_107 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_107 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_w15GeometryArithmetic7045_107 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_107 : buildRInf 7 320 200 1 = rIL_w15GeometryArithmetic7045_107 := by decide +kernel
private theorem w15GeometryArithmetic7045_107_0 : pluckerChunk 112 34 34 15 146 7 17 cML_w15GeometryArithmetic7045_107 rIL_w15GeometryArithmetic7045_107 320 26 154 0 0 = (162302, 1597644) := by decide +kernel
private theorem w15GeometryArithmetic7045_107_1 : pluckerChunk 112 34 34 15 146 7 17 cML_w15GeometryArithmetic7045_107 rIL_w15GeometryArithmetic7045_107 320 26 128 162302 1597644 = (779493, 11868698) := by decide +kernel
private theorem w15GeometryArithmetic7045_107_2 : pluckerChunk 112 34 34 15 146 7 17 cML_w15GeometryArithmetic7045_107 rIL_w15GeometryArithmetic7045_107 320 26 102 779493 11868698 = (1241825, 30154810) := by decide +kernel
private theorem w15GeometryArithmetic7045_107_3 : pluckerChunk 112 34 34 15 146 7 17 cML_w15GeometryArithmetic7045_107 rIL_w15GeometryArithmetic7045_107 320 26 76 1241825 30154810 = (1487837, 46091146) := by decide +kernel
private theorem w15GeometryArithmetic7045_107_4 : pluckerChunk 112 34 34 15 146 7 17 cML_w15GeometryArithmetic7045_107 rIL_w15GeometryArithmetic7045_107 320 26 50 1487837 46091146 = (1538067, 50465549) := by decide +kernel
private theorem w15GeometryArithmetic7045_107_5 : pluckerChunk 112 34 34 15 146 7 17 cML_w15GeometryArithmetic7045_107 rIL_w15GeometryArithmetic7045_107 320 26 24 1538067 50465549 = (1538067, 50465549) := by decide +kernel
private theorem w15GeometryArithmetic7045_107_6 : pluckerChunk 112 34 34 15 146 7 17 cML_w15GeometryArithmetic7045_107 rIL_w15GeometryArithmetic7045_107 320 24 0 1538067 50465549 = (1538067, 50465549) := by decide +kernel
theorem w15GeometryArithmetic7045_107 : pluckerUGFast 112 34 34 15 146 7 = (1538067, 50465549) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_107 root_w15GeometryArithmetic7045_107 cm_w15GeometryArithmetic7045_107 rl_w15GeometryArithmetic7045_107
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_107_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_107_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_107_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_107_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_107_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_107_5]
  exact w15GeometryArithmetic7045_107_6

end Koala7000.MiddleBanks

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w15GeometryArithmetic7045_108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_w15GeometryArithmetic7045_108 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_w15GeometryArithmetic7045_108 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_108 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_108 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_w15GeometryArithmetic7045_108 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_108 : buildRInf 15 320 200 1 = rIL_w15GeometryArithmetic7045_108 := by decide +kernel
private theorem w15GeometryArithmetic7045_108_0 : pluckerChunk 112 34 34 15 146 15 17 cML_w15GeometryArithmetic7045_108 rIL_w15GeometryArithmetic7045_108 320 26 154 0 0 = (148470, 2649660) := by decide +kernel
private theorem w15GeometryArithmetic7045_108_1 : pluckerChunk 112 34 34 15 146 15 17 cML_w15GeometryArithmetic7045_108 rIL_w15GeometryArithmetic7045_108 320 26 128 148470 2649660 = (696600, 16601437) := by decide +kernel
private theorem w15GeometryArithmetic7045_108_2 : pluckerChunk 112 34 34 15 146 15 17 cML_w15GeometryArithmetic7045_108 rIL_w15GeometryArithmetic7045_108 320 26 102 696600 16601437 = (1077994, 35386775) := by decide +kernel
private theorem w15GeometryArithmetic7045_108_3 : pluckerChunk 112 34 34 15 146 15 17 cML_w15GeometryArithmetic7045_108 rIL_w15GeometryArithmetic7045_108 320 26 76 1077994 35386775 = (1243218, 47625568) := by decide +kernel
private theorem w15GeometryArithmetic7045_108_4 : pluckerChunk 112 34 34 15 146 15 17 cML_w15GeometryArithmetic7045_108 rIL_w15GeometryArithmetic7045_108 320 26 50 1243218 47625568 = (1254474, 48700820) := by decide +kernel
private theorem w15GeometryArithmetic7045_108_5 : pluckerChunk 112 34 34 15 146 15 17 cML_w15GeometryArithmetic7045_108 rIL_w15GeometryArithmetic7045_108 320 26 24 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem w15GeometryArithmetic7045_108_6 : pluckerChunk 112 34 34 15 146 15 17 cML_w15GeometryArithmetic7045_108 rIL_w15GeometryArithmetic7045_108 320 24 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
theorem w15GeometryArithmetic7045_108 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_108 root_w15GeometryArithmetic7045_108 cm_w15GeometryArithmetic7045_108 rl_w15GeometryArithmetic7045_108
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_108_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_108_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_108_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_108_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_108_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_108_5]
  exact w15GeometryArithmetic7045_108_6

private theorem w15GeometryArithmetic7045_109_0 : triRankChunk 84 35 35 17 70 46 0 = 302033 := by decide +kernel
private theorem w15GeometryArithmetic7045_109_1 : triRankChunk 84 35 35 17 46 0 302033 = 825920 := by decide +kernel
theorem w15GeometryArithmetic7045_109 : triRankFastB 84 115 35 35 17 = 825920 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w15GeometryArithmetic7045_109_0]
  exact w15GeometryArithmetic7045_109_1

private def cML_w15GeometryArithmetic7045_110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_w15GeometryArithmetic7045_110 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337]
private theorem cMF_w15GeometryArithmetic7045_110 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_110 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_110 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_w15GeometryArithmetic7045_110 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_110 : buildRInf 6 342 200 1 = rIL_w15GeometryArithmetic7045_110 := by decide +kernel
private theorem w15GeometryArithmetic7045_110_0 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 26 159 0 0 = (169218, 1496298) := by decide +kernel
private theorem w15GeometryArithmetic7045_110_1 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 26 133 169218 1496298 = (852816, 11681784) := by decide +kernel
private theorem w15GeometryArithmetic7045_110_2 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 26 107 852816 11681784 = (1393394, 31606053) := by decide +kernel
private theorem w15GeometryArithmetic7045_110_3 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 26 81 1393394 31606053 = (1702794, 50856908) := by decide +kernel
private theorem w15GeometryArithmetic7045_110_4 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 26 55 1702794 50856908 = (1791337, 58424539) := by decide +kernel
private theorem w15GeometryArithmetic7045_110_5 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 26 29 1791337 58424539 = (1792118, 58508368) := by decide +kernel
private theorem w15GeometryArithmetic7045_110_6 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 26 3 1792118 58508368 = (1792118, 58508368) := by decide +kernel
private theorem w15GeometryArithmetic7045_110_7 : pluckerChunk 115 35 35 17 150 6 18 cML_w15GeometryArithmetic7045_110 rIL_w15GeometryArithmetic7045_110 342 3 0 1792118 58508368 = (1792118, 58508368) := by decide +kernel
theorem w15GeometryArithmetic7045_110 : pluckerUGFast 115 35 35 17 150 6 = (1792118, 58508368) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_110 root_w15GeometryArithmetic7045_110 cm_w15GeometryArithmetic7045_110 rl_w15GeometryArithmetic7045_110
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_110_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_110_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_110_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_110_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_110_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_110_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_110_6]
  exact w15GeometryArithmetic7045_110_7

private def cML_w15GeometryArithmetic7045_111 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_w15GeometryArithmetic7045_111 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325]
private theorem cMF_w15GeometryArithmetic7045_111 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_111 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_111 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_w15GeometryArithmetic7045_111 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_111 : buildRInf 17 342 200 1 = rIL_w15GeometryArithmetic7045_111 := by decide +kernel
private theorem w15GeometryArithmetic7045_111_0 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 26 159 0 0 = (150199, 2980858) := by decide +kernel
private theorem w15GeometryArithmetic7045_111_1 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 26 133 150199 2980858 = (734745, 18739949) := by decide +kernel
private theorem w15GeometryArithmetic7045_111_2 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 26 107 734745 18739949 = (1154983, 39909812) := by decide +kernel
private theorem w15GeometryArithmetic7045_111_3 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 26 81 1154983 39909812 = (1344110, 54155103) := by decide +kernel
private theorem w15GeometryArithmetic7045_111_4 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 26 55 1344110 54155103 = (1360079, 55702036) := by decide +kernel
private theorem w15GeometryArithmetic7045_111_5 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 26 29 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem w15GeometryArithmetic7045_111_6 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 26 3 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem w15GeometryArithmetic7045_111_7 : pluckerChunk 115 35 35 17 150 17 18 cML_w15GeometryArithmetic7045_111 rIL_w15GeometryArithmetic7045_111 342 3 0 1360079 55702036 = (1360079, 55702036) := by decide +kernel
theorem w15GeometryArithmetic7045_111 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_111 root_w15GeometryArithmetic7045_111 cm_w15GeometryArithmetic7045_111 rl_w15GeometryArithmetic7045_111
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_111_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_111_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_111_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_111_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_111_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_111_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_111_6]
  exact w15GeometryArithmetic7045_111_7

private def cML_w15GeometryArithmetic7045_112 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_w15GeometryArithmetic7045_112 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem cMF_w15GeometryArithmetic7045_112 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem root_w15GeometryArithmetic7045_112 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_w15GeometryArithmetic7045_112 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_w15GeometryArithmetic7045_112 := by decide +kernel
private theorem rl_w15GeometryArithmetic7045_112 : buildRInf 19 672 200 1 = rIL_w15GeometryArithmetic7045_112 := by decide +kernel
private theorem w15GeometryArithmetic7045_112_0 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 235 0 0 = (226275, 4940760) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_1 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 209 226275 4940760 = (1512668, 36473177) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_2 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 183 1512668 36473177 = (3212357, 103511911) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_3 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 157 3212357 103511911 = (4458017, 184879717) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_4 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 131 4458017 184879717 = (5249405, 256975507) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_5 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 105 5249405 256975507 = (5588922, 296464983) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_6 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 79 5588922 296464983 = (5618332, 300567537) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_7 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 53 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_8 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 27 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_9 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 26 1 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem w15GeometryArithmetic7045_112_10 : pluckerChunk 161 50 50 23 211 19 25 cML_w15GeometryArithmetic7045_112 rIL_w15GeometryArithmetic7045_112 672 1 0 5618332 300567537 = (5618332, 300567537) := by decide +kernel
theorem w15GeometryArithmetic7045_112 : pluckerUGFast 161 50 50 23 211 19 = (5618332, 300567537) := by
  apply pluckerUGFast_of_chunk cMF_w15GeometryArithmetic7045_112 root_w15GeometryArithmetic7045_112 cm_w15GeometryArithmetic7045_112 rl_w15GeometryArithmetic7045_112
  rw [show 50 + 211 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_0]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_1]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_2]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_3]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_4]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_5]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_6]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_7]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_8]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w15GeometryArithmetic7045_112_9]
  exact w15GeometryArithmetic7045_112_10

end Koala7000.MiddleBanks

end BundlePiece18
