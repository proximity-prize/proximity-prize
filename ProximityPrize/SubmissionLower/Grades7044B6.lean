import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m304_413_136_136_64_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2729, 2792, 2854, 2915, 2975, 3034, 3092, 3149, 3205, 3260, 3314, 3367, 3419, 3470, 3520, 3569, 3617, 3664, 3710, 3755, 3799, 3842, 3884, 3925, 3965, 4004, 4042, 4079, 4115, 4150, 4184, 4217, 4249, 4280, 4310, 4339, 4367, 4394, 4420, 4445, 4469, 4492, 4514, 4535, 4555, 4574, 4592, 4609, 4625, 4640, 4654, 4667, 4679, 4690, 4700, 4709, 4717, 4724, 4730, 4735, 4739, 4742, 4744]
private def rIL_m304_413_136_136_64_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743]
private theorem hMF_m304_413_136_136_64_3 : cFastB 136 136 64 549 136 136 = 4745 := by decide +kernel
private theorem hsB_m304_413_136_136_64_3 : Nat.sqrt 4745 = 68 := by decide +kernel
private theorem hML_m304_413_136_136_64_3 : buildCMid 136 136 64 549 (nmin (413 + 1) 136) 0 = cML_m304_413_136_136_64_3 := by decide +kernel
private theorem hRL_m304_413_136_136_64_3 : buildRInf 3 4745 200 1 = rIL_m304_413_136_136_64_3 := by decide +kernel
theorem hTS_m304_413_136_136_64_3 : triStatsFast 413 136 136 64 = (1641770, 392957175, 144567020) := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_0 : triRankChunk 304 136 136 64 50 364 0 = 517425 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_1 : triRankChunk 304 136 136 64 50 314 517425 = 3589550 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_2 : triRankChunk 304 136 136 64 50 264 3589550 = 12046675 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_3 : triRankChunk 304 136 136 64 50 214 12046675 = 28758505 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_4 : triRankChunk 304 136 136 64 50 164 28758505 = 56231380 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_5 : triRankChunk 304 136 136 64 50 114 56231380 = 95122321 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_6 : triRankChunk 304 136 136 64 50 64 95122321 = 132236530 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_7 : triRankChunk 304 136 136 64 50 14 132236530 = 143820630 := by decide +kernel
private theorem hTR_m304_413_136_136_64_3_8 : triRankChunk 304 136 136 64 14 0 143820630 = 143985410 := by decide +kernel
theorem hTR_m304_413_136_136_64_3 : triRankFastB 304 413 136 136 64 = 143985410 := by
  apply triRankFastB_of_chunk
  rw [show 413 + 1 = 50 + 364 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_0]
  rw [show 364 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_1]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_2]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_3]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_4]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_5]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_6]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_m304_413_136_136_64_3_7]
  exact hTR_m304_413_136_136_64_3_8
private theorem hPK_m304_413_136_136_64_3_0 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 657 0 0 = (849635, 5086841) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_1 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 629 849635 5086841 = (6098207, 50831837) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_2 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 601 6098207 50831837 = (19387004, 207613345) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_3 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 573 19387004 207613345 = (43793879, 573884775) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_4 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 545 43793879 573884775 = (81669791, 1270180920) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_5 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 517 81669791 1270180920 = (124096844, 2422412859) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_6 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 489 124096844 2422412859 = (164405857, 4145600746) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_7 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 461 164405857 4145600746 = (201913326, 6523106357) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_8 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 433 201913326 6523106357 = (236046740, 9542138364) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_9 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 405 236046740 9542138364 = (266517394, 13072275857) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_10 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 377 266517394 13072275857 = (293268608, 16917381947) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_11 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 349 293268608 16917381947 = (316299742, 20869246101) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_12 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 321 316299742 20869246101 = (335610796, 24719543839) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_13 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 293 335610796 24719543839 = (351201770, 28259950681) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_14 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 265 351201770 28259950681 = (363073219, 31282292552) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_15 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 237 363073219 31282292552 = (371294894, 33599060945) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_16 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 209 371294894 33599060945 = (376204757, 35115623750) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_17 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 181 376204757 35115623750 = (378450392, 35871530636) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_18 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 153 378450392 35871530636 = (378986711, 36067769489) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_19 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 125 378986711 36067769489 = (378994951, 36071041510) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_20 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 97 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_21 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 69 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_22 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 41 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_23 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 28 13 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem hPK_m304_413_136_136_64_3_24 : pluckerChunk 413 136 136 64 549 3 68 cML_m304_413_136_136_64_3 rIL_m304_413_136_136_64_3 4745 13 0 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
theorem hPK_m304_413_136_136_64_3 : pluckerUGFast 413 136 136 64 549 3 = (378994951, 36071041510) := by
  apply pluckerUGFast_of_chunk hMF_m304_413_136_136_64_3 hsB_m304_413_136_136_64_3 hML_m304_413_136_136_64_3 hRL_m304_413_136_136_64_3
  rw [show 136 + 549 = 28 + 657 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_0]
  rw [show 657 = 28 + 629 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_1]
  rw [show 629 = 28 + 601 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_2]
  rw [show 601 = 28 + 573 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_3]
  rw [show 573 = 28 + 545 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_4]
  rw [show 545 = 28 + 517 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_5]
  rw [show 517 = 28 + 489 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_6]
  rw [show 489 = 28 + 461 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_7]
  rw [show 461 = 28 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_8]
  rw [show 433 = 28 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_9]
  rw [show 405 = 28 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_10]
  rw [show 377 = 28 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_11]
  rw [show 349 = 28 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_12]
  rw [show 321 = 28 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_13]
  rw [show 293 = 28 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_14]
  rw [show 265 = 28 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_15]
  rw [show 237 = 28 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_16]
  rw [show 209 = 28 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_17]
  rw [show 181 = 28 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_18]
  rw [show 153 = 28 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_19]
  rw [show 125 = 28 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_20]
  rw [show 97 = 28 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_21]
  rw [show 69 = 28 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_22]
  rw [show 41 = 28 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m304_413_136_136_64_3_23]
  exact hPK_m304_413_136_136_64_3_24

private def cML_m167_227_74_74_37_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 778, 814, 849, 883, 916, 948, 979, 1009, 1038, 1066, 1093, 1119, 1144, 1168, 1191, 1213, 1234, 1254, 1273, 1291, 1308, 1324, 1339, 1353, 1366, 1378, 1389, 1399, 1408, 1416, 1423, 1429, 1434, 1438, 1441, 1443]
private def rIL_m167_227_74_74_37_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906, 949, 992, 1036, 1080, 1125, 1170, 1216, 1262, 1309, 1356, 1404]
private theorem hMF_m167_227_74_74_37_24 : cFastB 74 74 37 301 74 74 = 1444 := by decide +kernel
private theorem hsB_m167_227_74_74_37_24 : Nat.sqrt 1444 = 38 := by decide +kernel
private theorem hML_m167_227_74_74_37_24 : buildCMid 74 74 37 301 (nmin (227 + 1) 74) 0 = cML_m167_227_74_74_37_24 := by decide +kernel
private theorem hRL_m167_227_74_74_37_24 : buildRInf 24 1444 200 1 = rIL_m167_227_74_74_37_24 := by decide +kernel
theorem hTS_m167_227_74_74_37_24 : triStatsFast 227 74 74 37 = (275804, 36232487, 13214291) := by decide +kernel
private theorem hTR_m167_227_74_74_37_24_0 : triRankChunk 167 74 74 37 80 148 0 = 1002135 := by decide +kernel
private theorem hTR_m167_227_74_74_37_24_1 : triRankChunk 167 74 74 37 80 68 1002135 = 8009751 := by decide +kernel
private theorem hTR_m167_227_74_74_37_24_2 : triRankChunk 167 74 74 37 68 0 8009751 = 13336726 := by decide +kernel
theorem hTR_m167_227_74_74_37_24 : triRankFastB 167 227 74 74 37 = 13336726 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_74_74_37_24_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_74_74_37_24_1]
  exact hTR_m167_227_74_74_37_24_2
private theorem hPK_m167_227_74_74_37_24_0 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 335 0 0 = (1103501, 30907525) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_1 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 295 1103501 30907525 = (7440250, 236485164) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_2 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 255 7440250 236485164 = (15139403, 676363544) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_3 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 215 15139403 676363544 = (20531003, 1198355984) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_4 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 175 20531003 1198355984 = (23612203, 1617974003) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_5 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 135 23612203 1617974003 = (24499137, 1771801510) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_6 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 95 24499137 1771801510 = (24509057, 1773891120) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_7 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 55 24509057 1773891120 = (24509057, 1773891120) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_8 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 40 15 24509057 1773891120 = (24509057, 1773891120) := by decide +kernel
private theorem hPK_m167_227_74_74_37_24_9 : pluckerChunk 227 74 74 37 301 24 38 cML_m167_227_74_74_37_24 rIL_m167_227_74_74_37_24 1444 15 0 24509057 1773891120 = (24509057, 1773891120) := by decide +kernel
theorem hPK_m167_227_74_74_37_24 : pluckerUGFast 227 74 74 37 301 24 = (24509057, 1773891120) := by
  apply pluckerUGFast_of_chunk hMF_m167_227_74_74_37_24 hsB_m167_227_74_74_37_24 hML_m167_227_74_74_37_24 hRL_m167_227_74_74_37_24
  rw [show 74 + 301 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_0]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_1]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_2]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_3]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_4]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_5]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_6]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_7]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_24_8]
  exact hPK_m167_227_74_74_37_24_9

private def cML_m164_223_72_72_36_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_m164_223_72_72_36_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366]
private theorem hMF_m164_223_72_72_36_36 : cFastB 72 72 36 295 72 72 = 1369 := by decide +kernel
private theorem hsB_m164_223_72_72_36_36 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem hML_m164_223_72_72_36_36 : buildCMid 72 72 36 295 (nmin (223 + 1) 72) 0 = cML_m164_223_72_72_36_36 := by decide +kernel
private theorem hRL_m164_223_72_72_36_36 : buildRInf 36 1369 200 1 = rIL_m164_223_72_72_36_36 := by decide +kernel
theorem hTS_m164_223_72_72_36_36 : triStatsFast 223 72 72 36 = (257372, 33173608, 11999988) := by decide +kernel
private theorem hTR_m164_223_72_72_36_36_0 : triRankChunk 164 72 72 36 80 144 0 = 954704 := by decide +kernel
private theorem hTR_m164_223_72_72_36_36_1 : triRankChunk 164 72 72 36 80 64 954704 = 7681395 := by decide +kernel
private theorem hTR_m164_223_72_72_36_36_2 : triRankChunk 164 72 72 36 64 0 7681395 = 12238265 := by decide +kernel
theorem hTR_m164_223_72_72_36_36 : triRankFastB 164 223 72 72 36 = 12238265 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_36_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_36_1]
  exact hTR_m164_223_72_72_36_36_2
private theorem hPK_m164_223_72_72_36_36_0 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 327 0 0 = (1008301, 40344113) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_1 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 287 1008301 40344113 = (6649660, 293595294) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_2 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 247 6649660 293595294 = (12974867, 748267533) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_3 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 207 12974867 748267533 = (17109647, 1209545553) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_4 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 167 17109647 1209545553 = (19055812, 1502461259) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_5 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 127 19055812 1502461259 = (19288467, 1545663816) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_6 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 87 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_7 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 47 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_8 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 40 7 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem hPK_m164_223_72_72_36_36_9 : pluckerChunk 223 72 72 36 295 36 37 cML_m164_223_72_72_36_36 rIL_m164_223_72_72_36_36 1369 7 0 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
theorem hPK_m164_223_72_72_36_36 : pluckerUGFast 223 72 72 36 295 36 = (19288467, 1545663816) := by
  apply pluckerUGFast_of_chunk hMF_m164_223_72_72_36_36 hsB_m164_223_72_72_36_36 hML_m164_223_72_72_36_36 hRL_m164_223_72_72_36_36
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_36_8]
  exact hPK_m164_223_72_72_36_36_9

private def cML_m155_211_67_67_30_49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_m155_211_67_67_30_49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_m155_211_67_67_30_49 : cFastB 67 67 30 278 67 67 = 1178 := by decide +kernel
private theorem hsB_m155_211_67_67_30_49 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_m155_211_67_67_30_49 : buildCMid 67 67 30 278 (nmin (211 + 1) 67) 0 = cML_m155_211_67_67_30_49 := by decide +kernel
private theorem hRL_m155_211_67_67_30_49 : buildRInf 49 1178 200 1 = rIL_m155_211_67_67_30_49 := by decide +kernel
theorem hTS_m155_211_67_67_30_49 : triStatsFast 211 67 67 30 = (210273, 25587927, 9076986) := by decide +kernel
private theorem hTR_m155_211_67_67_30_49_0 : triRankChunk 155 67 67 30 80 132 0 = 849300 := by decide +kernel
private theorem hTR_m155_211_67_67_30_49_1 : triRankChunk 155 67 67 30 80 52 849300 = 6824772 := by decide +kernel
private theorem hTR_m155_211_67_67_30_49_2 : triRankChunk 155 67 67 30 52 0 6824772 = 9467540 := by decide +kernel
theorem hTR_m155_211_67_67_30_49 : triRankFastB 155 211 67 67 30 = 9467540 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_m155_211_67_67_30_49_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_m155_211_67_67_30_49_1]
  exact hTR_m155_211_67_67_30_49_2
private theorem hPK_m155_211_67_67_30_49_0 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 305 0 0 = (859551, 45572301) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_1 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 265 859551 45572301 = (5294289, 308149008) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_2 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 225 5294289 308149008 = (9460569, 679827068) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_3 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 185 9460569 679827068 = (11742049, 972978672) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_4 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 145 11742049 972978672 = (12269050, 1059749240) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_5 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 105 12269050 1059749240 = (12269087, 1059756932) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_6 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 65 12269087 1059756932 = (12269087, 1059756932) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_7 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 40 25 12269087 1059756932 = (12269087, 1059756932) := by decide +kernel
private theorem hPK_m155_211_67_67_30_49_8 : pluckerChunk 211 67 67 30 278 49 34 cML_m155_211_67_67_30_49 rIL_m155_211_67_67_30_49 1178 25 0 12269087 1059756932 = (12269087, 1059756932) := by decide +kernel
theorem hPK_m155_211_67_67_30_49 : pluckerUGFast 211 67 67 30 278 49 = (12269087, 1059756932) := by
  apply pluckerUGFast_of_chunk hMF_m155_211_67_67_30_49 hsB_m155_211_67_67_30_49 hML_m155_211_67_67_30_49 hRL_m155_211_67_67_30_49
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_49_7]
  exact hPK_m155_211_67_67_30_49_8

private def cML_m148_202_64_64_32_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_m148_202_64_64_32_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916, 966, 1017, 1068]
private theorem hMF_m148_202_64_64_32_32 : cFastB 64 64 32 266 64 64 = 1089 := by decide +kernel
private theorem hsB_m148_202_64_64_32_32 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem hML_m148_202_64_64_32_32 : buildCMid 64 64 32 266 (nmin (202 + 1) 64) 0 = cML_m148_202_64_64_32_32 := by decide +kernel
private theorem hRL_m148_202_64_64_32_32 : buildRInf 32 1089 200 1 = rIL_m148_202_64_64_32_32 := by decide +kernel
theorem hTS_m148_202_64_64_32_32 : triStatsFast 202 64 64 32 = (186219, 21688887, 7717776) := by decide +kernel
private theorem hTR_m148_202_64_64_32_32_0 : triRankChunk 148 64 64 32 80 123 0 = 810194 := by decide +kernel
private theorem hTR_m148_202_64_64_32_32_1 : triRankChunk 148 64 64 32 80 43 810194 = 6376634 := by decide +kernel
private theorem hTR_m148_202_64_64_32_32_2 : triRankChunk 148 64 64 32 43 0 6376634 = 7982139 := by decide +kernel
theorem hTR_m148_202_64_64_32_32 : triRankFastB 148 202 64 64 32 = 7982139 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_64_64_32_32_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_64_64_32_32_1]
  exact hTR_m148_202_64_64_32_32_2
private theorem hPK_m148_202_64_64_32_32_0 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 290 0 0 = (907151, 32672246) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_1 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 250 907151 32672246 = (5462880, 228851069) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_2 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 210 5462880 228851069 = (9619780, 539359429) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_3 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 170 9619780 539359429 = (12034280, 814773389) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_4 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 130 12034280 814773389 = (12757005, 923922442) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_5 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 90 12757005 923922442 = (12761998, 924862870) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_6 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 50 12761998 924862870 = (12761998, 924862870) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_7 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 40 10 12761998 924862870 = (12761998, 924862870) := by decide +kernel
private theorem hPK_m148_202_64_64_32_32_8 : pluckerChunk 202 64 64 32 266 32 33 cML_m148_202_64_64_32_32 rIL_m148_202_64_64_32_32 1089 10 0 12761998 924862870 = (12761998, 924862870) := by decide +kernel
theorem hPK_m148_202_64_64_32_32 : pluckerUGFast 202 64 64 32 266 32 = (12761998, 924862870) := by
  apply pluckerUGFast_of_chunk hMF_m148_202_64_64_32_32 hsB_m148_202_64_64_32_32 hML_m148_202_64_64_32_32 hRL_m148_202_64_64_32_32
  rw [show 64 + 266 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_32_7]
  exact hPK_m148_202_64_64_32_32_8

private def cML_m141_192_62_62_29_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_m141_192_62_62_29_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_m141_192_62_62_29_5 : cFastB 62 62 29 254 62 62 = 1020 := by decide +kernel
private theorem hsB_m141_192_62_62_29_5 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_m141_192_62_62_29_5 : buildCMid 62 62 29 254 (nmin (192 + 1) 62) 0 = cML_m141_192_62_62_29_5 := by decide +kernel
private theorem hRL_m141_192_62_62_29_5 : buildRInf 5 1020 200 1 = rIL_m141_192_62_62_29_5 := by decide +kernel
theorem hTS_m141_192_62_62_29_5 : triStatsFast 192 62 62 29 = (165240, 18336965, 6615640) := by decide +kernel
private theorem hTR_m141_192_62_62_29_5_0 : triRankChunk 141 62 62 29 80 113 0 = 826443 := by decide +kernel
private theorem hTR_m141_192_62_62_29_5_1 : triRankChunk 141 62 62 29 80 33 826443 = 5983985 := by decide +kernel
private theorem hTR_m141_192_62_62_29_5_2 : triRankChunk 141 62 62 29 33 0 5983985 = 6748655 := by decide +kernel
theorem hTR_m141_192_62_62_29_5 : triRankFastB 141 192 62 62 29 = 6748655 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_m141_192_62_62_29_5_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_m141_192_62_62_29_5_1]
  exact hTR_m141_192_62_62_29_5_2
private theorem hPK_m141_192_62_62_29_5_0 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 40 276 0 0 = (1008301, 9086782) := by decide +kernel
private theorem hPK_m141_192_62_62_29_5_1 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 40 236 1008301 9086782 = (6048892, 84257203) := by decide +kernel
private theorem hPK_m141_192_62_62_29_5_2 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 40 196 6048892 84257203 = (10963758, 283428370) := by decide +kernel
private theorem hPK_m141_192_62_62_29_5_3 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 40 156 10963758 283428370 = (14270038, 545246930) := by decide +kernel
private theorem hPK_m141_192_62_62_29_5_4 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 40 116 14270038 545246930 = (15945977, 742136522) := by decide +kernel
private theorem hPK_m141_192_62_62_29_5_5 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 40 76 15945977 742136522 = (16267877, 790916518) := by decide +kernel
private theorem hPK_m141_192_62_62_29_5_6 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 40 36 16267877 790916518 = (16267886, 790918233) := by decide +kernel
private theorem hPK_m141_192_62_62_29_5_7 : pluckerChunk 192 62 62 29 254 5 31 cML_m141_192_62_62_29_5 rIL_m141_192_62_62_29_5 1020 36 0 16267886 790918233 = (16267886, 790918233) := by decide +kernel
theorem hPK_m141_192_62_62_29_5 : pluckerUGFast 192 62 62 29 254 5 = (16267886, 790918233) := by
  apply pluckerUGFast_of_chunk hMF_m141_192_62_62_29_5 hsB_m141_192_62_62_29_5 hML_m141_192_62_62_29_5 hRL_m141_192_62_62_29_5
  rw [show 62 + 254 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_m141_192_62_62_29_5_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_m141_192_62_62_29_5_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_m141_192_62_62_29_5_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_m141_192_62_62_29_5_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m141_192_62_62_29_5_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m141_192_62_62_29_5_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m141_192_62_62_29_5_6]
  exact hPK_m141_192_62_62_29_5_7

private def cML_m137_187_58_58_26_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_m137_187_58_58_26_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem hMF_m137_187_58_58_26_28 : cFastB 58 58 26 245 58 58 = 891 := by decide +kernel
private theorem hsB_m137_187_58_58_26_28 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_m137_187_58_58_26_28 : buildCMid 58 58 26 245 (nmin (187 + 1) 58) 0 = cML_m137_187_58_58_26_28 := by decide +kernel
private theorem hRL_m137_187_58_58_26_28 : buildRInf 28 891 200 1 = rIL_m137_187_58_58_26_28 := by decide +kernel
theorem hTS_m137_187_58_58_26_28 : triStatsFast 187 58 58 26 = (141669, 15232833, 5294376) := by decide +kernel
private theorem hTR_m137_187_58_58_26_28_0 : triRankChunk 137 58 58 26 80 108 0 = 709104 := by decide +kernel
private theorem hTR_m137_187_58_58_26_28_1 : triRankChunk 137 58 58 26 80 28 709104 = 5171403 := by decide +kernel
private theorem hTR_m137_187_58_58_26_28_2 : triRankChunk 137 58 58 26 28 0 5171403 = 5645298 := by decide +kernel
theorem hTR_m137_187_58_58_26_28 : triRankFastB 137 187 58 58 26 = 5645298 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_m137_187_58_58_26_28_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_m137_187_58_58_26_28_1]
  exact hTR_m137_187_58_58_26_28_2
private theorem hPK_m137_187_58_58_26_28_0 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 40 263 0 0 = (841701, 26951013) := by decide +kernel
private theorem hPK_m137_187_58_58_26_28_1 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 40 223 841701 26951013 = (4551217, 180296435) := by decide +kernel
private theorem hPK_m137_187_58_58_26_28_2 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 40 183 4551217 180296435 = (7474237, 402074355) := by decide +kernel
private theorem hPK_m137_187_58_58_26_28_3 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 40 143 7474237 402074355 = (8971657, 573999223) := by decide +kernel
private theorem hPK_m137_187_58_58_26_28_4 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 40 103 8971657 573999223 = (9217305, 610631479) := by decide +kernel
private theorem hPK_m137_187_58_58_26_28_5 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 40 63 9217305 610631479 = (9217305, 610631479) := by decide +kernel
private theorem hPK_m137_187_58_58_26_28_6 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 40 23 9217305 610631479 = (9217305, 610631479) := by decide +kernel
private theorem hPK_m137_187_58_58_26_28_7 : pluckerChunk 187 58 58 26 245 28 29 cML_m137_187_58_58_26_28 rIL_m137_187_58_58_26_28 891 23 0 9217305 610631479 = (9217305, 610631479) := by decide +kernel
theorem hPK_m137_187_58_58_26_28 : pluckerUGFast 187 58 58 26 245 28 = (9217305, 610631479) := by
  apply pluckerUGFast_of_chunk hMF_m137_187_58_58_26_28 hsB_m137_187_58_58_26_28 hML_m137_187_58_58_26_28 hRL_m137_187_58_58_26_28
  rw [show 58 + 245 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_28_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_28_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_28_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_28_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_28_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_28_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_28_6]
  exact hPK_m137_187_58_58_26_28_7

private def cML_m133_182_56_56_24_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822, 824]
private def rIL_m133_182_56_56_24_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789]
private theorem hMF_m133_182_56_56_24_21 : cFastB 56 56 24 238 56 56 = 825 := by decide +kernel
private theorem hsB_m133_182_56_56_24_21 : Nat.sqrt 825 = 28 := by decide +kernel
private theorem hML_m133_182_56_56_24_21 : buildCMid 56 56 24 238 (nmin (182 + 1) 56) 0 = cML_m133_182_56_56_24_21 := by decide +kernel
private theorem hRL_m133_182_56_56_24_21 : buildRInf 21 825 200 1 = rIL_m133_182_56_56_24_21 := by decide +kernel
theorem hTS_m133_182_56_56_24_21 : triStatsFast 182 56 56 24 = (127875, 13368025, 4594300) := by decide +kernel
private theorem hTR_m133_182_56_56_24_21_0 : triRankChunk 133 56 56 24 80 103 0 = 664384 := by decide +kernel
private theorem hTR_m133_182_56_56_24_21_1 : triRankChunk 133 56 56 24 80 23 664384 = 4670659 := by decide +kernel
private theorem hTR_m133_182_56_56_24_21_2 : triRankChunk 133 56 56 24 23 0 4670659 = 4938609 := by decide +kernel
theorem hTR_m133_182_56_56_24_21 : triRankFastB 133 182 56 56 24 = 4938609 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_56_56_24_21_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_56_56_24_21_1]
  exact hTR_m133_182_56_56_24_21_2
private theorem hPK_m133_182_56_56_24_21_0 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 40 254 0 0 = (853601, 21356284) := by decide +kernel
private theorem hPK_m133_182_56_56_24_21_1 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 40 214 853601 21356284 = (4436702, 147041254) := by decide +kernel
private theorem hPK_m133_182_56_56_24_21_2 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 40 174 4436702 147041254 = (7192042, 340897134) := by decide +kernel
private theorem hPK_m133_182_56_56_24_21_3 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 40 134 7192042 340897134 = (8627382, 497780158) := by decide +kernel
private theorem hPK_m133_182_56_56_24_21_4 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 40 94 8627382 497780158 = (8883012, 534498946) := by decide +kernel
private theorem hPK_m133_182_56_56_24_21_5 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 40 54 8883012 534498946 = (8883012, 534498946) := by decide +kernel
private theorem hPK_m133_182_56_56_24_21_6 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 40 14 8883012 534498946 = (8883012, 534498946) := by decide +kernel
private theorem hPK_m133_182_56_56_24_21_7 : pluckerChunk 182 56 56 24 238 21 28 cML_m133_182_56_56_24_21 rIL_m133_182_56_56_24_21 825 14 0 8883012 534498946 = (8883012, 534498946) := by decide +kernel
theorem hPK_m133_182_56_56_24_21 : pluckerUGFast 182 56 56 24 238 21 = (8883012, 534498946) := by
  apply pluckerUGFast_of_chunk hMF_m133_182_56_56_24_21 hsB_m133_182_56_56_24_21 hML_m133_182_56_56_24_21 hRL_m133_182_56_56_24_21
  rw [show 56 + 238 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_21_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_21_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_21_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_21_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_21_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_21_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_21_6]
  exact hPK_m133_182_56_56_24_21_7

private def cML_m128_175_54_54_25_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_m128_175_54_54_25_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem hMF_m128_175_54_54_25_18 : cFastB 54 54 25 229 54 54 = 780 := by decide +kernel
private theorem hsB_m128_175_54_54_25_18 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_m128_175_54_54_25_18 : buildCMid 54 54 25 229 (nmin (175 + 1) 54) 0 = cML_m128_175_54_54_25_18 := by decide +kernel
private theorem hRL_m128_175_54_54_25_18 : buildRInf 18 780 200 1 = rIL_m128_175_54_54_25_18 := by decide +kernel
theorem hTS_m128_175_54_54_25_18 : triStatsFast 175 54 54 25 = (116220, 11687065, 4052555) := by decide +kernel
private theorem hTR_m128_175_54_54_25_18_0 : triRankChunk 128 54 54 25 80 96 0 = 661933 := by decide +kernel
private theorem hTR_m128_175_54_54_25_18_1 : triRankChunk 128 54 54 25 80 16 661933 = 4227946 := by decide +kernel
private theorem hTR_m128_175_54_54_25_18_2 : triRankChunk 128 54 54 25 16 0 4227946 = 4323214 := by decide +kernel
theorem hTR_m128_175_54_54_25_18 : triRankFastB 128 175 54 54 25 = 4323214 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_54_54_25_18_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_54_54_25_18_1]
  exact hTR_m128_175_54_54_25_18_2
private theorem hPK_m128_175_54_54_25_18_0 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 40 243 0 0 = (829801, 18272525) := by decide +kernel
private theorem hPK_m128_175_54_54_25_18_1 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 40 203 829801 18272525 = (4167499, 127407962) := by decide +kernel
private theorem hPK_m128_175_54_54_25_18_2 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 40 163 4167499 127407962 = (6638779, 296689642) := by decide +kernel
private theorem hPK_m128_175_54_54_25_18_3 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 40 123 6638779 296689642 = (7862064, 427801910) := by decide +kernel
private theorem hPK_m128_175_54_54_25_18_4 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 40 83 7862064 427801910 = (8032852, 451828961) := by decide +kernel
private theorem hPK_m128_175_54_54_25_18_5 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 40 43 8032852 451828961 = (8032852, 451828961) := by decide +kernel
private theorem hPK_m128_175_54_54_25_18_6 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 40 3 8032852 451828961 = (8032852, 451828961) := by decide +kernel
private theorem hPK_m128_175_54_54_25_18_7 : pluckerChunk 175 54 54 25 229 18 27 cML_m128_175_54_54_25_18 rIL_m128_175_54_54_25_18 780 3 0 8032852 451828961 = (8032852, 451828961) := by decide +kernel
theorem hPK_m128_175_54_54_25_18 : pluckerUGFast 175 54 54 25 229 18 = (8032852, 451828961) := by
  apply pluckerUGFast_of_chunk hMF_m128_175_54_54_25_18 hsB_m128_175_54_54_25_18 hML_m128_175_54_54_25_18 hRL_m128_175_54_54_25_18
  rw [show 54 + 229 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_18_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_18_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_18_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_18_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_18_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_18_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_18_6]
  exact hPK_m128_175_54_54_25_18_7

private def cML_m120_164_50_50_20_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_m120_164_50_50_20_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630]
private theorem hMF_m120_164_50_50_20_17 : cFastB 50 50 20 214 50 50 = 651 := by decide +kernel
private theorem hsB_m120_164_50_50_20_17 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_m120_164_50_50_20_17 : buildCMid 50 50 20 214 (nmin (164 + 1) 50) 0 = cML_m120_164_50_50_20_17 := by decide +kernel
private theorem hRL_m120_164_50_50_20_17 : buildRInf 17 651 200 1 = rIL_m120_164_50_50_20_17 := by decide +kernel
theorem hTS_m120_164_50_50_20_17 : triStatsFast 164 50 50 20 = (91140, 8574755, 2898350) := by decide +kernel
private theorem hTR_m120_164_50_50_20_17_0 : triRankChunk 120 50 50 20 80 85 0 = 592556 := by decide +kernel
private theorem hTR_m120_164_50_50_20_17_1 : triRankChunk 120 50 50 20 80 5 592556 = 3185871 := by decide +kernel
private theorem hTR_m120_164_50_50_20_17_2 : triRankChunk 120 50 50 20 5 0 3185871 = 3189966 := by decide +kernel
theorem hTR_m120_164_50_50_20_17 : triRankFastB 120 164 50 50 20 = 3189966 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_50_50_20_17_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_50_50_20_17_1]
  exact hTR_m120_164_50_50_20_17_2
private theorem hPK_m120_164_50_50_20_17_0 : pluckerChunk 164 50 50 20 214 17 25 cML_m120_164_50_50_20_17 rIL_m120_164_50_50_20_17 651 40 224 0 0 = (770301, 16194834) := by decide +kernel
private theorem hPK_m120_164_50_50_20_17_1 : pluckerChunk 164 50 50 20 214 17 25 cML_m120_164_50_50_20_17 rIL_m120_164_50_50_20_17 651 40 184 770301 16194834 = (3405944, 105684918) := by decide +kernel
private theorem hPK_m120_164_50_50_20_17_2 : pluckerChunk 164 50 50 20 214 17 25 cML_m120_164_50_50_20_17 rIL_m120_164_50_50_20_17 651 40 144 3405944 105684918 = (5155644, 230385338) := by decide +kernel
private theorem hPK_m120_164_50_50_20_17_3 : pluckerChunk 164 50 50 20 214 17 25 cML_m120_164_50_50_20_17 rIL_m120_164_50_50_20_17 651 40 104 5155644 230385338 = (5865529, 307790388) := by decide +kernel
private theorem hPK_m120_164_50_50_20_17_4 : pluckerChunk 164 50 50 20 214 17 25 cML_m120_164_50_50_20_17 rIL_m120_164_50_50_20_17 651 40 64 5865529 307790388 = (5898922, 312524635) := by decide +kernel
private theorem hPK_m120_164_50_50_20_17_5 : pluckerChunk 164 50 50 20 214 17 25 cML_m120_164_50_50_20_17 rIL_m120_164_50_50_20_17 651 40 24 5898922 312524635 = (5898922, 312524635) := by decide +kernel
private theorem hPK_m120_164_50_50_20_17_6 : pluckerChunk 164 50 50 20 214 17 25 cML_m120_164_50_50_20_17 rIL_m120_164_50_50_20_17 651 24 0 5898922 312524635 = (5898922, 312524635) := by decide +kernel
theorem hPK_m120_164_50_50_20_17 : pluckerUGFast 164 50 50 20 214 17 = (5898922, 312524635) := by
  apply pluckerUGFast_of_chunk hMF_m120_164_50_50_20_17 hsB_m120_164_50_50_20_17 hML_m120_164_50_50_20_17 hRL_m120_164_50_50_20_17
  rw [show 50 + 214 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_17_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_17_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_17_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_17_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_17_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_17_5]
  exact hPK_m120_164_50_50_20_17_6

private def cML_m107_146_44_44_18_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_m107_146_44_44_18_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem hMF_m107_146_44_44_18_15 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem hsB_m107_146_44_44_18_15 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_m107_146_44_44_18_15 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_m107_146_44_44_18_15 := by decide +kernel
private theorem hRL_m107_146_44_44_18_15 : buildRInf 15 513 200 1 = rIL_m107_146_44_44_18_15 := by decide +kernel
theorem hTS_m107_146_44_44_18_15 : triStatsFast 146 44 44 18 = (64125, 5363244, 1798863) := by decide +kernel
private theorem hTR_m107_146_44_44_18_15_0 : triRankChunk 107 44 44 18 80 67 0 = 533603 := by decide +kernel
private theorem hTR_m107_146_44_44_18_15_1 : triRankChunk 107 44 44 18 67 0 533603 = 2011224 := by decide +kernel
theorem hTR_m107_146_44_44_18_15 : triRankFastB 107 146 44 44 18 = 2011224 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_m107_146_44_44_18_15_0]
  exact hTR_m107_146_44_44_18_15_1
private theorem hPK_m107_146_44_44_18_15_0 : pluckerChunk 146 44 44 18 190 15 22 cML_m107_146_44_44_18_15 rIL_m107_146_44_44_18_15 513 40 194 0 0 = (674746, 12844519) := by decide +kernel
private theorem hPK_m107_146_44_44_18_15_1 : pluckerChunk 146 44 44 18 190 15 22 cML_m107_146_44_44_18_15 rIL_m107_146_44_44_18_15 513 40 154 674746 12844519 = (2476096, 76545239) := by decide +kernel
private theorem hPK_m107_146_44_44_18_15_2 : pluckerChunk 146 44 44 18 190 15 22 cML_m107_146_44_44_18_15 rIL_m107_146_44_44_18_15 513 40 114 2476096 76545239 = (3480036, 150655759) := by decide +kernel
private theorem hPK_m107_146_44_44_18_15_3 : pluckerChunk 146 44 44 18 190 15 22 cML_m107_146_44_44_18_15 rIL_m107_146_44_44_18_15 513 40 74 3480036 150655759 = (3706016, 175088513) := by decide +kernel
private theorem hPK_m107_146_44_44_18_15_4 : pluckerChunk 146 44 44 18 190 15 22 cML_m107_146_44_44_18_15 rIL_m107_146_44_44_18_15 513 40 34 3706016 175088513 = (3706016, 175088513) := by decide +kernel
private theorem hPK_m107_146_44_44_18_15_5 : pluckerChunk 146 44 44 18 190 15 22 cML_m107_146_44_44_18_15 rIL_m107_146_44_44_18_15 513 34 0 3706016 175088513 = (3706016, 175088513) := by decide +kernel
theorem hPK_m107_146_44_44_18_15 : pluckerUGFast 146 44 44 18 190 15 = (3706016, 175088513) := by
  apply pluckerUGFast_of_chunk hMF_m107_146_44_44_18_15 hsB_m107_146_44_44_18_15 hML_m107_146_44_44_18_15 hRL_m107_146_44_44_18_15
  rw [show 44 + 190 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_15_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_15_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_15_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_15_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_15_4]
  exact hPK_m107_146_44_44_18_15_5

private def cML_m95_130_39_39_16_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_m95_130_39_39_16_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402]
private theorem hMF_m95_130_39_39_16_11 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem hsB_m95_130_39_39_16_11 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_m95_130_39_39_16_11 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_m95_130_39_39_16_11 := by decide +kernel
private theorem hRL_m95_130_39_39_16_11 : buildRInf 11 408 200 1 = rIL_m95_130_39_39_16_11 := by decide +kernel
theorem hTS_m95_130_39_39_16_11 : triStatsFast 130 39 39 16 = (45492, 3385856, 1130704) := by decide +kernel
private theorem hTR_m95_130_39_39_16_11_0 : triRankChunk 95 39 39 16 80 51 0 = 475242 := by decide +kernel
private theorem hTR_m95_130_39_39_16_11_1 : triRankChunk 95 39 39 16 51 0 475242 = 1264246 := by decide +kernel
theorem hTR_m95_130_39_39_16_11 : triRankFastB 95 130 39 39 16 = 1264246 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_m95_130_39_39_16_11_0]
  exact hTR_m95_130_39_39_16_11_1
private theorem hPK_m95_130_39_39_16_11_0 : pluckerChunk 130 39 39 16 169 11 20 cML_m95_130_39_39_16_11 rIL_m95_130_39_39_16_11 408 40 168 0 0 = (600096, 9054690) := by decide +kernel
private theorem hPK_m95_130_39_39_16_11_1 : pluckerChunk 130 39 39 16 169 11 20 cML_m95_130_39_39_16_11 rIL_m95_130_39_39_16_11 408 40 128 600096 9054690 = (1830511, 51608923) := by decide +kernel
private theorem hPK_m95_130_39_39_16_11_2 : pluckerChunk 130 39 39 16 169 11 20 cML_m95_130_39_39_16_11 rIL_m95_130_39_39_16_11 408 40 88 1830511 51608923 = (2409311, 93697822) := by decide +kernel
private theorem hPK_m95_130_39_39_16_11_3 : pluckerChunk 130 39 39 16 169 11 20 cML_m95_130_39_39_16_11 rIL_m95_130_39_39_16_11 408 40 48 2409311 93697822 = (2466302, 99640953) := by decide +kernel
private theorem hPK_m95_130_39_39_16_11_4 : pluckerChunk 130 39 39 16 169 11 20 cML_m95_130_39_39_16_11 rIL_m95_130_39_39_16_11 408 40 8 2466302 99640953 = (2466302, 99640953) := by decide +kernel
private theorem hPK_m95_130_39_39_16_11_5 : pluckerChunk 130 39 39 16 169 11 20 cML_m95_130_39_39_16_11 rIL_m95_130_39_39_16_11 408 8 0 2466302 99640953 = (2466302, 99640953) := by decide +kernel
theorem hPK_m95_130_39_39_16_11 : pluckerUGFast 130 39 39 16 169 11 = (2466302, 99640953) := by
  apply pluckerUGFast_of_chunk hMF_m95_130_39_39_16_11 hsB_m95_130_39_39_16_11 hML_m95_130_39_39_16_11 hRL_m95_130_39_39_16_11
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_11_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_11_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_11_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_11_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_11_4]
  exact hPK_m95_130_39_39_16_11_5

private def cML_m84_115_35_35_17_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_m84_115_35_35_17_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325]
private theorem hMF_m84_115_35_35_17_17 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem hsB_m84_115_35_35_17_17 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem hML_m84_115_35_35_17_17 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_m84_115_35_35_17_17 := by decide +kernel
private theorem hRL_m84_115_35_35_17_17 : buildRInf 17 342 200 1 = rIL_m84_115_35_35_17_17 := by decide +kernel
theorem hTS_m84_115_35_35_17_17 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem hTR_m84_115_35_35_17_17_0 : triRankChunk 84 35 35 17 80 36 0 = 450803 := by decide +kernel
private theorem hTR_m84_115_35_35_17_17_1 : triRankChunk 84 35 35 17 36 0 450803 = 825920 := by decide +kernel
theorem hTR_m84_115_35_35_17_17 : triRankFastB 84 115 35 35 17 = 825920 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_m84_115_35_35_17_17_0]
  exact hTR_m84_115_35_35_17_17_1
private theorem hPK_m84_115_35_35_17_17_0 : pluckerChunk 115 35 35 17 150 17 18 cML_m84_115_35_35_17_17 rIL_m84_115_35_35_17_17 342 40 145 0 0 = (462813, 9958535) := by decide +kernel
private theorem hPK_m84_115_35_35_17_17_1 : pluckerChunk 115 35 35 17 150 17 18 cML_m84_115_35_35_17_17 rIL_m84_115_35_35_17_17 342 40 105 462813 9958535 = (1177733, 41404395) := by decide +kernel
private theorem hPK_m84_115_35_35_17_17_2 : pluckerChunk 115 35 35 17 150 17 18 cML_m84_115_35_35_17_17 rIL_m84_115_35_35_17_17 342 40 65 1177733 41404395 = (1360079, 55702036) := by decide +kernel
private theorem hPK_m84_115_35_35_17_17_3 : pluckerChunk 115 35 35 17 150 17 18 cML_m84_115_35_35_17_17 rIL_m84_115_35_35_17_17 342 40 25 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem hPK_m84_115_35_35_17_17_4 : pluckerChunk 115 35 35 17 150 17 18 cML_m84_115_35_35_17_17 rIL_m84_115_35_35_17_17 342 25 0 1360079 55702036 = (1360079, 55702036) := by decide +kernel
theorem hPK_m84_115_35_35_17_17 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := by
  apply pluckerUGFast_of_chunk hMF_m84_115_35_35_17_17 hsB_m84_115_35_35_17_17 hML_m84_115_35_35_17_17 hRL_m84_115_35_35_17_17
  rw [show 35 + 150 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_17_0]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_17_1]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_17_2]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_17_3]
  exact hPK_m84_115_35_35_17_17_4

private def cML_m74_101_30_30_13_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_m74_101_30_30_13_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem hMF_m74_101_30_30_13_6 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem hsB_m74_101_30_30_13_6 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_m74_101_30_30_13_6 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_m74_101_30_30_13_6 := by decide +kernel
private theorem hRL_m74_101_30_30_13_6 : buildRInf 6 252 200 1 = rIL_m74_101_30_30_13_6 := by decide +kernel
theorem hTS_m74_101_30_30_13_6 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem hTR_m74_101_30_30_13_6_0 : triRankChunk 74 30 30 13 80 22 0 = 367983 := by decide +kernel
private theorem hTR_m74_101_30_30_13_6_1 : triRankChunk 74 30 30 13 22 0 367983 = 478236 := by decide +kernel
theorem hTR_m74_101_30_30_13_6 : triRankFastB 74 101 30 30 13 = 478236 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_m74_101_30_30_13_6_0]
  exact hTR_m74_101_30_30_13_6_1
private theorem hPK_m74_101_30_30_13_6_0 : pluckerChunk 101 30 30 13 131 6 15 cML_m74_101_30_30_13_6 rIL_m74_101_30_30_13_6 252 40 121 0 0 = (397380, 4520931) := by decide +kernel
private theorem hPK_m74_101_30_30_13_6_1 : pluckerChunk 101 30 30 13 131 6 15 cML_m74_101_30_30_13_6 rIL_m74_101_30_30_13_6 252 40 81 397380 4520931 = (890157, 22017899) := by decide +kernel
private theorem hPK_m74_101_30_30_13_6_2 : pluckerChunk 101 30 30 13 131 6 15 cML_m74_101_30_30_13_6 rIL_m74_101_30_30_13_6 252 40 41 890157 22017899 = (999321, 29529196) := by decide +kernel
private theorem hPK_m74_101_30_30_13_6_3 : pluckerChunk 101 30 30 13 131 6 15 cML_m74_101_30_30_13_6 rIL_m74_101_30_30_13_6 252 40 1 999321 29529196 = (999321, 29529196) := by decide +kernel
private theorem hPK_m74_101_30_30_13_6_4 : pluckerChunk 101 30 30 13 131 6 15 cML_m74_101_30_30_13_6 rIL_m74_101_30_30_13_6 252 1 0 999321 29529196 = (999321, 29529196) := by decide +kernel
theorem hPK_m74_101_30_30_13_6 : pluckerUGFast 101 30 30 13 131 6 = (999321, 29529196) := by
  apply pluckerUGFast_of_chunk hMF_m74_101_30_30_13_6 hsB_m74_101_30_30_13_6 hML_m74_101_30_30_13_6 hRL_m74_101_30_30_13_6
  rw [show 30 + 131 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_6_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_6_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_6_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_6_3]
  exact hPK_m74_101_30_30_13_6_4

private def cML_m69_94_28_28_14_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 134, 147, 159, 170, 180, 189, 197, 204, 210, 215, 219, 222, 224]
private def rIL_m69_94_28_28_14_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem hMF_m69_94_28_28_14_4 : cFastB 28 28 14 122 28 28 = 225 := by decide +kernel
private theorem hsB_m69_94_28_28_14_4 : Nat.sqrt 225 = 15 := by decide +kernel
private theorem hML_m69_94_28_28_14_4 : buildCMid 28 28 14 122 (nmin (94 + 1) 28) 0 = cML_m69_94_28_28_14_4 := by decide +kernel
private theorem hRL_m69_94_28_28_14_4 : buildRInf 4 225 200 1 = rIL_m69_94_28_28_14_4 := by decide +kernel
theorem hTS_m69_94_28_28_14_4 : triStatsFast 94 28 28 14 = (18225, 979950, 328965) := by decide +kernel
private theorem hTR_m69_94_28_28_14_4_0 : triRankChunk 69 28 28 14 80 15 0 = 331916 := by decide +kernel
private theorem hTR_m69_94_28_28_14_4_1 : triRankChunk 69 28 28 14 15 0 331916 = 371696 := by decide +kernel
theorem hTR_m69_94_28_28_14_4 : triRankFastB 69 94 28 28 14 = 371696 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_m69_94_28_28_14_4_0]
  exact hTR_m69_94_28_28_14_4_1
private theorem hPK_m69_94_28_28_14_4_0 : pluckerChunk 94 28 28 14 122 4 15 cML_m69_94_28_28_14_4 rIL_m69_94_28_28_14_4 225 40 110 0 0 = (352831, 3394512) := by decide +kernel
private theorem hPK_m69_94_28_28_14_4_1 : pluckerChunk 94 28 28 14 122 4 15 cML_m69_94_28_28_14_4 rIL_m69_94_28_28_14_4 225 40 70 352831 3394512 = (750065, 16854310) := by decide +kernel
private theorem hPK_m69_94_28_28_14_4_2 : pluckerChunk 94 28 28 14 122 4 15 cML_m69_94_28_28_14_4 rIL_m69_94_28_28_14_4 225 40 30 750065 16854310 = (819470, 21428407) := by decide +kernel
private theorem hPK_m69_94_28_28_14_4_3 : pluckerChunk 94 28 28 14 122 4 15 cML_m69_94_28_28_14_4 rIL_m69_94_28_28_14_4 225 30 0 819470 21428407 = (819470, 21428407) := by decide +kernel
theorem hPK_m69_94_28_28_14_4 : pluckerUGFast 94 28 28 14 122 4 = (819470, 21428407) := by
  apply pluckerUGFast_of_chunk hMF_m69_94_28_28_14_4 hsB_m69_94_28_28_14_4 hML_m69_94_28_28_14_4 hRL_m69_94_28_28_14_4
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_14_4_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_14_4_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_14_4_2]
  exact hPK_m69_94_28_28_14_4_3

private def cML_m65_89_26_26_12_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_m65_89_26_26_12_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem hMF_m65_89_26_26_12_5 : cFastB 26 26 12 115 26 26 = 195 := by decide +kernel
private theorem hsB_m65_89_26_26_12_5 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_m65_89_26_26_12_5 : buildCMid 26 26 12 115 (nmin (89 + 1) 26) 0 = cML_m65_89_26_26_12_5 := by decide +kernel
private theorem hRL_m65_89_26_26_12_5 : buildRInf 5 195 200 1 = rIL_m65_89_26_26_12_5 := by decide +kernel
theorem hTS_m65_89_26_26_12_5 : triStatsFast 89 26 26 12 = (15015, 762580, 250887) := by decide +kernel
private theorem hTR_m65_89_26_26_12_5_0 : triRankChunk 65 26 26 12 80 10 0 = 274913 := by decide +kernel
private theorem hTR_m65_89_26_26_12_5_1 : triRankChunk 65 26 26 12 10 0 274913 = 287728 := by decide +kernel
theorem hTR_m65_89_26_26_12_5 : triRankFastB 65 89 26 26 12 = 287728 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m65_89_26_26_12_5_0]
  exact hTR_m65_89_26_26_12_5_1
private theorem hPK_m65_89_26_26_12_5_0 : pluckerChunk 89 26 26 12 115 5 13 cML_m65_89_26_26_12_5 rIL_m65_89_26_26_12_5 195 40 101 0 0 = (297593, 3396067) := by decide +kernel
private theorem hPK_m65_89_26_26_12_5_1 : pluckerChunk 89 26 26 12 115 5 13 cML_m65_89_26_26_12_5 rIL_m65_89_26_26_12_5 195 40 61 297593 3396067 = (580893, 13909867) := by decide +kernel
private theorem hPK_m65_89_26_26_12_5_2 : pluckerChunk 89 26 26 12 115 5 13 cML_m65_89_26_26_12_5 rIL_m65_89_26_26_12_5 195 40 21 580893 13909867 = (609293, 15825534) := by decide +kernel
private theorem hPK_m65_89_26_26_12_5_3 : pluckerChunk 89 26 26 12 115 5 13 cML_m65_89_26_26_12_5 rIL_m65_89_26_26_12_5 195 21 0 609293 15825534 = (609293, 15825534) := by decide +kernel
theorem hPK_m65_89_26_26_12_5 : pluckerUGFast 89 26 26 12 115 5 = (609293, 15825534) := by
  apply pluckerUGFast_of_chunk hMF_m65_89_26_26_12_5 hsB_m65_89_26_26_12_5 hML_m65_89_26_26_12_5 hRL_m65_89_26_26_12_5
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_12_5_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_12_5_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_12_5_2]
  exact hPK_m65_89_26_26_12_5_3

end Koala7039
