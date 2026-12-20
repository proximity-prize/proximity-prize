import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem commonGeometryArithmetic7045_0_0 : triRankChunk 216 95 94 44 70 225 0 = 808683 := by decide +kernel
private theorem commonGeometryArithmetic7045_0_1 : triRankChunk 216 95 94 44 70 155 808683 = 6688583 := by decide +kernel
private theorem commonGeometryArithmetic7045_0_2 : triRankChunk 216 95 94 44 70 85 6688583 = 22483413 := by decide +kernel
private theorem commonGeometryArithmetic7045_0_3 : triRankChunk 216 95 94 44 70 15 22483413 = 36017318 := by decide +kernel
private theorem commonGeometryArithmetic7045_0_4 : triRankChunk 216 95 94 44 15 0 36017318 = 36157058 := by decide +kernel
theorem commonGeometryArithmetic7045_0 : triRankFastB 216 294 95 94 44 = 36157058 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 70 + 225 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_0_0]
  rw [show 225 = 70 + 155 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_0_1]
  rw [show 155 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_0_2]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_0_3]
  exact commonGeometryArithmetic7045_0_4

private def cML_commonGeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337]
private def rIL_commonGeometryArithmetic7045_1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338]
private theorem cMF_commonGeometryArithmetic7045_1 : cFastB 95 94 44 389 94 95 = 2339 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_1 : Nat.sqrt 2339 = 48 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_1 : buildCMid 95 94 44 389 (nmin (294 + 1) 94) 0 = cML_commonGeometryArithmetic7045_1 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_1 : buildRInf 6 2339 200 1 = rIL_commonGeometryArithmetic7045_1 := by decide +kernel
private theorem commonGeometryArithmetic7045_1_0 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 458 0 0 = (478709, 4224079) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_1 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 432 478709 4224079 = (3379113, 37209219) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_2 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 406 3379113 37209219 = (10592829, 140145663) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_3 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 380 10592829 140145663 = (23161023, 364825230) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_4 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 354 23161023 364825230 = (36401963, 761082520) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_5 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 328 36401963 761082520 = (48406359, 1359600749) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_6 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 302 48406359 1359600749 = (58912981, 2139534104) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_7 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 276 58912981 2139534104 = (67841628, 3033039925) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_8 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 250 67841628 3033039925 = (75189111, 3958354926) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_9 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 224 75189111 3958354926 = (80955430, 4833258579) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_10 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 198 80955430 4833258579 = (85140585, 5575530356) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_11 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 172 85140585 5575530356 = (87761436, 6106600452) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_12 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 146 87761436 6106600452 = (89009033, 6390661514) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_13 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 120 89009033 6390661514 = (89322567, 6470041539) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_14 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 94 89322567 6470041539 = (89328362, 6471663093) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_15 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 68 89328362 6471663093 = (89328362, 6471663093) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_16 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 42 89328362 6471663093 = (89328362, 6471663093) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_17 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 26 16 89328362 6471663093 = (89328362, 6471663093) := by decide +kernel
private theorem commonGeometryArithmetic7045_1_18 : pluckerChunk 294 95 94 44 389 6 48 cML_commonGeometryArithmetic7045_1 rIL_commonGeometryArithmetic7045_1 2339 16 0 89328362 6471663093 = (89328362, 6471663093) := by decide +kernel
theorem commonGeometryArithmetic7045_1 : pluckerUGFast 294 95 94 44 389 6 = (89328362, 6471663093) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_1 root_commonGeometryArithmetic7045_1 cm_commonGeometryArithmetic7045_1 rl_commonGeometryArithmetic7045_1
  rw [show 95 + 389 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_0]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_1]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_2]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_3]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_4]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_5]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_6]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_7]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_8]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_9]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_10]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_11]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_12]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_13]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_14]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_15]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_16]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_1_17]
  exact commonGeometryArithmetic7045_1_18

private theorem commonGeometryArithmetic7045_2_0 : triRankChunk 299 132 132 62 70 338 0 = 1136817 := by decide +kernel
private theorem commonGeometryArithmetic7045_2_1 : triRankChunk 299 132 132 62 70 268 1136817 = 9068171 := by decide +kernel
private theorem commonGeometryArithmetic7045_2_2 : triRankChunk 299 132 132 62 70 198 9068171 = 31380401 := by decide +kernel
private theorem commonGeometryArithmetic7045_2_3 : triRankChunk 299 132 132 62 70 128 31380401 = 74131911 := by decide +kernel
private theorem commonGeometryArithmetic7045_2_4 : triRankChunk 299 132 132 62 70 58 74131911 = 123203822 := by decide +kernel
private theorem commonGeometryArithmetic7045_2_5 : triRankChunk 299 132 132 62 58 0 123203822 = 131972697 := by decide +kernel
theorem commonGeometryArithmetic7045_2 : triRankFastB 299 407 132 132 62 = 131972697 := by
  apply triRankFastB_of_chunk
  rw [show 407 + 1 = 70 + 338 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_2_0]
  rw [show 338 = 70 + 268 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_2_1]
  rw [show 268 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_2_2]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_2_3]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_2_4]
  exact commonGeometryArithmetic7045_2_5

private def cML_commonGeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_commonGeometryArithmetic7045_3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_commonGeometryArithmetic7045_3 : cFastB 132 132 62 539 132 132 = 4473 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_3 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_3 : buildCMid 132 132 62 539 (nmin (407 + 1) 132) 0 = cML_commonGeometryArithmetic7045_3 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_3 : buildRInf 9 4473 200 1 = rIL_commonGeometryArithmetic7045_3 := by decide +kernel
private theorem commonGeometryArithmetic7045_3_0 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 645 0 0 = (668899, 7907066) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_1 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 619 668899 7907066 = (4781943, 66943608) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_2 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 593 4781943 66943608 = (15197429, 246208360) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_3 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 567 15197429 246208360 = (34354759, 632871834) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_4 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 541 34354759 632871834 = (64269970, 1328101716) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_5 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 515 64269970 1328101716 = (100495992, 2434423087) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_6 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 489 100495992 2434423087 = (134872239, 4035498066) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_7 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 463 134872239 4035498066 = (166815988, 6180230112) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_8 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 437 166815988 6180230112 = (195949317, 8833114648) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_9 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 411 195949317 8833114648 = (222089279, 11883485599) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_10 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 385 222089279 11883485599 = (245205528, 15180391068) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_11 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 359 245205528 15180391068 = (265298029, 18566602221) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_12 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 333 265298029 18566602221 = (282366782, 21884884162) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_13 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 307 282366782 21884884162 = (296411787, 24978001995) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_14 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 281 296411787 24978001995 = (307433044, 27688720824) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_15 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 255 307433044 27688720824 = (315436904, 29861620852) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_16 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 229 315436904 29861620852 = (320579665, 31388132625) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_17 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 203 320579665 31388132625 = (323297107, 32264352871) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_18 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 177 323297107 32264352871 = (324257118, 32599714126) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_19 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 151 324257118 32599714126 = (324354463, 32636403367) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_20 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 125 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_21 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 99 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_22 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 73 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_23 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 47 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_24 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 26 21 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem commonGeometryArithmetic7045_3_25 : pluckerChunk 407 132 132 62 539 9 66 cML_commonGeometryArithmetic7045_3 rIL_commonGeometryArithmetic7045_3 4473 21 0 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
theorem commonGeometryArithmetic7045_3 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_3 root_commonGeometryArithmetic7045_3 cm_commonGeometryArithmetic7045_3 rl_commonGeometryArithmetic7045_3
  rw [show 132 + 539 = 26 + 645 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_0]
  rw [show 645 = 26 + 619 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_1]
  rw [show 619 = 26 + 593 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_2]
  rw [show 593 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_3]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_4]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_5]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_6]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_7]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_8]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_9]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_10]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_11]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_12]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_13]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_14]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_15]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_16]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_17]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_18]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_19]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_20]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_21]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_22]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_23]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_3_24]
  exact commonGeometryArithmetic7045_3_25

private theorem commonGeometryArithmetic7045_4_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem commonGeometryArithmetic7045_4_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem commonGeometryArithmetic7045_4_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem commonGeometryArithmetic7045_4_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem commonGeometryArithmetic7045_4_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem commonGeometryArithmetic7045_4_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
theorem commonGeometryArithmetic7045_4 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_4_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_4_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_4_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_4_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_4_4]
  exact commonGeometryArithmetic7045_4_5

private def cML_commonGeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_commonGeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_commonGeometryArithmetic7045_5 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_5 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_5 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_commonGeometryArithmetic7045_5 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_5 : buildRInf 9 4473 200 1 = rIL_commonGeometryArithmetic7045_5 := by decide +kernel
private theorem commonGeometryArithmetic7045_5_0 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_1 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_2 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_3 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_4 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_5 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_6 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_7 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_8 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_9 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_10 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_11 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_12 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_13 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_14 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_15 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_16 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_17 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_18 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_19 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_20 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_21 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_22 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_23 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_24 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem commonGeometryArithmetic7045_5_25 : pluckerChunk 408 132 132 62 540 9 66 cML_commonGeometryArithmetic7045_5 rIL_commonGeometryArithmetic7045_5 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
theorem commonGeometryArithmetic7045_5 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_5 root_commonGeometryArithmetic7045_5 cm_commonGeometryArithmetic7045_5 rl_commonGeometryArithmetic7045_5
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_5_24]
  exact commonGeometryArithmetic7045_5_25

private theorem commonGeometryArithmetic7045_6_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem commonGeometryArithmetic7045_6_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem commonGeometryArithmetic7045_6_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem commonGeometryArithmetic7045_6_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem commonGeometryArithmetic7045_6_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem commonGeometryArithmetic7045_6_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
theorem commonGeometryArithmetic7045_6 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_6_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_6_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_6_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_6_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_6_4]
  exact commonGeometryArithmetic7045_6_5

private def cML_commonGeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_commonGeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_commonGeometryArithmetic7045_7 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_7 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_7 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_commonGeometryArithmetic7045_7 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_7 : buildRInf 2 4140 200 1 = rIL_commonGeometryArithmetic7045_7 := by decide +kernel
private theorem commonGeometryArithmetic7045_7_0 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_1 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_2 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_3 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_4 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_5 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_6 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_7 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_8 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_9 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_10 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_11 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_12 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_13 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_14 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_15 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_16 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_17 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_18 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_19 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_20 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_21 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_22 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_23 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem commonGeometryArithmetic7045_7_24 : pluckerChunk 387 127 127 59 514 2 64 cML_commonGeometryArithmetic7045_7 rIL_commonGeometryArithmetic7045_7 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
theorem commonGeometryArithmetic7045_7 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_7 root_commonGeometryArithmetic7045_7 cm_commonGeometryArithmetic7045_7 rl_commonGeometryArithmetic7045_7
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_7_23]
  exact commonGeometryArithmetic7045_7_24

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem commonGeometryArithmetic7045_8_0 : triRankChunk 96 42 42 19 70 62 0 = 381969 := by decide +kernel
private theorem commonGeometryArithmetic7045_8_1 : triRankChunk 96 42 42 19 62 0 381969 = 1483954 := by decide +kernel
theorem commonGeometryArithmetic7045_8 : triRankFastB 96 131 42 42 19 = 1483954 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_8_0]
  exact commonGeometryArithmetic7045_8_1

private def cML_commonGeometryArithmetic7045_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_commonGeometryArithmetic7045_9 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461]
private theorem cMF_commonGeometryArithmetic7045_9 : cFastB 42 42 19 173 42 42 = 480 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_9 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_9 : buildCMid 42 42 19 173 (nmin (131 + 1) 42) 0 = cML_commonGeometryArithmetic7045_9 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_9 : buildRInf 5 480 200 1 = rIL_commonGeometryArithmetic7045_9 := by decide +kernel
private theorem commonGeometryArithmetic7045_9_0 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 189 0 0 = (198611, 1556750) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_1 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 163 198611 1556750 = (1205021, 13137901) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_2 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 137 1205021 13137901 = (2231374, 42067333) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_3 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 111 2231374 42067333 = (2937326, 79802797) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_4 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 85 2937326 79802797 = (3318814, 109795487) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_5 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 59 3318814 109795487 = (3411465, 119212240) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_6 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 33 3411465 119212240 = (3411874, 119263221) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_7 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 26 7 3411874 119263221 = (3411874, 119263221) := by decide +kernel
private theorem commonGeometryArithmetic7045_9_8 : pluckerChunk 131 42 42 19 173 5 21 cML_commonGeometryArithmetic7045_9 rIL_commonGeometryArithmetic7045_9 480 7 0 3411874 119263221 = (3411874, 119263221) := by decide +kernel
theorem commonGeometryArithmetic7045_9 : pluckerUGFast 131 42 42 19 173 5 = (3411874, 119263221) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_9 root_commonGeometryArithmetic7045_9 cm_commonGeometryArithmetic7045_9 rl_commonGeometryArithmetic7045_9
  rw [show 42 + 173 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_0]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_1]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_2]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_3]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_4]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_5]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_6]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_9_7]
  exact commonGeometryArithmetic7045_9_8

private theorem commonGeometryArithmetic7045_10_0 : triRankChunk 146 63 63 30 70 130 0 = 530788 := by decide +kernel
private theorem commonGeometryArithmetic7045_10_1 : triRankChunk 146 63 63 30 70 60 530788 = 4405223 := by decide +kernel
private theorem commonGeometryArithmetic7045_10_2 : triRankChunk 146 63 63 30 60 0 4405223 = 7525391 := by decide +kernel
theorem commonGeometryArithmetic7045_10 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_10_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_10_1]
  exact commonGeometryArithmetic7045_10_2

private def cML_commonGeometryArithmetic7045_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_commonGeometryArithmetic7045_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_commonGeometryArithmetic7045_11 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_11 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_11 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_11 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_11 : buildRInf 36 1054 200 1 = rIL_commonGeometryArithmetic7045_11 := by decide +kernel
private theorem commonGeometryArithmetic7045_11_0 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 299 0 0 = (262584, 10196724) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_1 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 273 262584 10196724 = (1784988, 73271859) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_2 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 247 1784988 73271859 = (4873903, 221848881) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_3 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 221 4873903 221848881 = (7531805, 411717560) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_4 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 195 7531805 411717560 = (9477203, 601215115) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_5 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 169 9477203 601215115 = (10710097, 753291338) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_6 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 143 10710097 753291338 = (11238632, 832102615) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_7 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 117 11238632 832102615 = (11290508, 841115469) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_8 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 91 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_9 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 65 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_10 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 39 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_11 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 26 13 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem commonGeometryArithmetic7045_11_12 : pluckerChunk 199 63 63 30 262 36 32 cML_commonGeometryArithmetic7045_11 rIL_commonGeometryArithmetic7045_11 1054 13 0 11290508 841115469 = (11290508, 841115469) := by decide +kernel
theorem commonGeometryArithmetic7045_11 : pluckerUGFast 199 63 63 30 262 36 = (11290508, 841115469) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_11 root_commonGeometryArithmetic7045_11 cm_commonGeometryArithmetic7045_11 rl_commonGeometryArithmetic7045_11
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_11_11]
  exact commonGeometryArithmetic7045_11_12

private def cML_commonGeometryArithmetic7045_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_commonGeometryArithmetic7045_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036]
private theorem cMF_commonGeometryArithmetic7045_12 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_12 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_12 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_12 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_12 : buildRInf 16 1054 200 1 = rIL_commonGeometryArithmetic7045_12 := by decide +kernel
private theorem commonGeometryArithmetic7045_12_0 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 299 0 0 = (297164, 5595624) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_1 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 273 297164 5595624 = (2040048, 42920619) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_2 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 247 2040048 42920619 = (5655037, 141952547) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_3 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 221 5655037 141952547 = (8917518, 302624512) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_4 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 195 8917518 302624512 = (11468326, 494320263) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_5 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 169 11468326 494320263 = (13306630, 680076002) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_6 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 143 13306630 680076002 = (14432430, 822841515) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_7 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 117 14432430 822841515 = (14869930, 889372896) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_8 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 91 14869930 889372896 = (14907670, 896014143) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_9 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 65 14907670 896014143 = (14907670, 896014143) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_10 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 39 14907670 896014143 = (14907670, 896014143) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_11 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 26 13 14907670 896014143 = (14907670, 896014143) := by decide +kernel
private theorem commonGeometryArithmetic7045_12_12 : pluckerChunk 199 63 63 30 262 16 32 cML_commonGeometryArithmetic7045_12 rIL_commonGeometryArithmetic7045_12 1054 13 0 14907670 896014143 = (14907670, 896014143) := by decide +kernel
theorem commonGeometryArithmetic7045_12 : pluckerUGFast 199 63 63 30 262 16 = (14907670, 896014143) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_12 root_commonGeometryArithmetic7045_12 cm_commonGeometryArithmetic7045_12 rl_commonGeometryArithmetic7045_12
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_12_11]
  exact commonGeometryArithmetic7045_12_12

private theorem commonGeometryArithmetic7045_13_0 : triRankChunk 143 62 62 28 70 126 0 = 523676 := by decide +kernel
private theorem commonGeometryArithmetic7045_13_1 : triRankChunk 143 62 62 28 70 56 523676 = 4312777 := by decide +kernel
private theorem commonGeometryArithmetic7045_13_2 : triRankChunk 143 62 62 28 56 0 4312777 = 6942369 := by decide +kernel
theorem commonGeometryArithmetic7045_13 : triRankFastB 143 195 62 62 28 = 6942369 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_13_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_13_1]
  exact commonGeometryArithmetic7045_13_2

private def cML_commonGeometryArithmetic7045_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_commonGeometryArithmetic7045_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891, 936, 982]
private theorem cMF_commonGeometryArithmetic7045_14 : cFastB 62 62 28 257 62 62 = 1015 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_14 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_14 : buildCMid 62 62 28 257 (nmin (195 + 1) 62) 0 = cML_commonGeometryArithmetic7045_14 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_14 : buildRInf 27 1015 200 1 = rIL_commonGeometryArithmetic7045_14 := by decide +kernel
private theorem commonGeometryArithmetic7045_14_0 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 293 0 0 = (271229, 8091208) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_1 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 267 271229 8091208 = (1848753, 59245512) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_2 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 241 1848753 59245512 = (4984624, 183224313) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_3 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 215 4984624 183224313 = (7667733, 352890329) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_4 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 189 7667733 352890329 = (9664702, 531025273) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_5 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 163 9664702 531025273 = (10975531, 681949865) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_6 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 137 10975531 681949865 = (11602621, 770316880) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_7 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 111 11602621 770316880 = (11697682, 786051752) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_8 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 85 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_9 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 59 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_10 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 33 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_11 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 26 7 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem commonGeometryArithmetic7045_14_12 : pluckerChunk 195 62 62 28 257 27 31 cML_commonGeometryArithmetic7045_14 rIL_commonGeometryArithmetic7045_14 1015 7 0 11697682 786051752 = (11697682, 786051752) := by decide +kernel
theorem commonGeometryArithmetic7045_14 : pluckerUGFast 195 62 62 28 257 27 = (11697682, 786051752) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_14 root_commonGeometryArithmetic7045_14 cm_commonGeometryArithmetic7045_14 rl_commonGeometryArithmetic7045_14
  rw [show 62 + 257 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_0]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_1]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_2]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_3]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_4]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_5]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_6]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_7]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_8]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_9]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_10]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_14_11]
  exact commonGeometryArithmetic7045_14_12

private def cML_commonGeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_commonGeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912, 951, 990]
private theorem cMF_commonGeometryArithmetic7045_15 : cFastB 62 62 28 257 62 62 = 1015 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_15 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_15 : buildCMid 62 62 28 257 (nmin (195 + 1) 62) 0 = cML_commonGeometryArithmetic7045_15 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_15 : buildRInf 19 1015 200 1 = rIL_commonGeometryArithmetic7045_15 := by decide +kernel
private theorem commonGeometryArithmetic7045_15_0 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 293 0 0 = (285061, 6223104) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_1 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 267 285061 6223104 = (1950777, 46900968) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_2 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 241 1950777 46900968 = (5294893, 151047038) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_3 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 215 5294893 151047038 = (8214983, 309277625) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_4 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 189 8214983 309277625 = (10448968, 488298675) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_5 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 163 10448968 488298675 = (11996813, 652434205) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_6 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 137 11996813 652434205 = (12858599, 766014547) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_7 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 111 12858599 766014547 = (13098618, 803673878) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_8 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 85 13098618 803673878 = (13102748, 804426478) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_9 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 59 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_10 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 33 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_11 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 26 7 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem commonGeometryArithmetic7045_15_12 : pluckerChunk 195 62 62 28 257 19 31 cML_commonGeometryArithmetic7045_15 rIL_commonGeometryArithmetic7045_15 1015 7 0 13102748 804426478 = (13102748, 804426478) := by decide +kernel
theorem commonGeometryArithmetic7045_15 : pluckerUGFast 195 62 62 28 257 19 = (13102748, 804426478) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_15 root_commonGeometryArithmetic7045_15 cm_commonGeometryArithmetic7045_15 rl_commonGeometryArithmetic7045_15
  rw [show 62 + 257 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_0]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_1]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_2]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_3]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_4]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_5]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_6]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_7]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_8]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_9]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_10]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_15_11]
  exact commonGeometryArithmetic7045_15_12

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem commonGeometryArithmetic7045_16_0 : triRankChunk 139 60 60 27 70 120 0 = 516523 := by decide +kernel
private theorem commonGeometryArithmetic7045_16_1 : triRankChunk 139 60 60 27 70 50 516523 = 4174020 := by decide +kernel
private theorem commonGeometryArithmetic7045_16_2 : triRankChunk 139 60 60 27 50 0 4174020 = 6164459 := by decide +kernel
theorem commonGeometryArithmetic7045_16 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_16_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_16_1]
  exact commonGeometryArithmetic7045_16_2

private def cML_commonGeometryArithmetic7045_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_commonGeometryArithmetic7045_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936]
private theorem cMF_commonGeometryArithmetic7045_17 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_17 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_17 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_commonGeometryArithmetic7045_17 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_17 : buildRInf 23 952 200 1 = rIL_commonGeometryArithmetic7045_17 := by decide +kernel
private theorem commonGeometryArithmetic7045_17_0 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 283 0 0 = (267771, 6917028) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_1 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 257 267771 6917028 = (1823247, 51137106) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_2 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 231 1823247 51137106 = (4771931, 158557855) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_3 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 205 4771931 158557855 = (7225525, 307556497) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_4 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 179 7225525 307556497 = (9035567, 464441355) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_5 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 153 9035567 464441355 = (10202057, 595747725) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_6 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 127 10202057 595747725 = (10729091, 668578640) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_7 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 101 10729091 668578640 = (10793326, 679013445) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_8 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 75 10793326 679013445 = (10793326, 679013445) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_9 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 49 10793326 679013445 = (10793326, 679013445) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_10 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 26 23 10793326 679013445 = (10793326, 679013445) := by decide +kernel
private theorem commonGeometryArithmetic7045_17_11 : pluckerChunk 189 60 60 27 249 23 30 cML_commonGeometryArithmetic7045_17 rIL_commonGeometryArithmetic7045_17 952 23 0 10793326 679013445 = (10793326, 679013445) := by decide +kernel
theorem commonGeometryArithmetic7045_17 : pluckerUGFast 189 60 60 27 249 23 = (10793326, 679013445) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_17 root_commonGeometryArithmetic7045_17 cm_commonGeometryArithmetic7045_17 rl_commonGeometryArithmetic7045_17
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_17_10]
  exact commonGeometryArithmetic7045_17_11

private def cML_commonGeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_commonGeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922]
private theorem cMF_commonGeometryArithmetic7045_18 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_18 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_18 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_commonGeometryArithmetic7045_18 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_18 : buildRInf 22 952 200 1 = rIL_commonGeometryArithmetic7045_18 := by decide +kernel
private theorem commonGeometryArithmetic7045_18_0 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 283 0 0 = (269500, 6692160) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_1 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 257 269500 6692160 = (1836000, 49657803) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_2 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 231 1836000 49657803 = (4809764, 154853610) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_3 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 205 4809764 154853610 = (7290840, 302747772) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_4 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 179 7290840 302747772 = (9128364, 459957214) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_5 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 153 9128364 459957214 = (10322336, 593017232) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_6 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 127 10322336 593017232 = (10875920, 668897658) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_7 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 101 10875920 668897658 = (10951155, 681036276) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_8 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 75 10951155 681036276 = (10951155, 681036276) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_9 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 49 10951155 681036276 = (10951155, 681036276) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_10 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 26 23 10951155 681036276 = (10951155, 681036276) := by decide +kernel
private theorem commonGeometryArithmetic7045_18_11 : pluckerChunk 189 60 60 27 249 22 30 cML_commonGeometryArithmetic7045_18 rIL_commonGeometryArithmetic7045_18 952 23 0 10951155 681036276 = (10951155, 681036276) := by decide +kernel
theorem commonGeometryArithmetic7045_18 : pluckerUGFast 189 60 60 27 249 22 = (10951155, 681036276) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_18 root_commonGeometryArithmetic7045_18 cm_commonGeometryArithmetic7045_18 rl_commonGeometryArithmetic7045_18
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_18_10]
  exact commonGeometryArithmetic7045_18_11

private theorem commonGeometryArithmetic7045_19_0 : triRankChunk 150 65 65 30 70 135 0 = 559098 := by decide +kernel
private theorem commonGeometryArithmetic7045_19_1 : triRankChunk 150 65 65 30 70 65 559098 = 4599765 := by decide +kernel
private theorem commonGeometryArithmetic7045_19_2 : triRankChunk 150 65 65 30 65 0 4599765 = 8395095 := by decide +kernel
theorem commonGeometryArithmetic7045_19 : triRankFastB 150 204 65 65 30 = 8395095 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_19_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_19_1]
  exact commonGeometryArithmetic7045_19_2

private def cML_commonGeometryArithmetic7045_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_commonGeometryArithmetic7045_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090]
private theorem cMF_commonGeometryArithmetic7045_20 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_20 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_20 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_commonGeometryArithmetic7045_20 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_20 : buildRInf 22 1116 200 1 = rIL_commonGeometryArithmetic7045_20 := by decide +kernel
private theorem commonGeometryArithmetic7045_20_0 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 308 0 0 = (295435, 7335705) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_1 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 282 295435 7335705 = (2027295, 54816963) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_2 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 256 2027295 54816963 = (5731280, 176961631) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_3 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 230 5731280 176961631 = (9140828, 364137387) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_4 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 204 9140828 364137387 = (11796026, 578854929) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_5 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 178 11796026 578854929 = (13696808, 781891191) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_6 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 152 13696808 781891191 = (14843174, 934016415) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_7 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 126 14843174 934016415 = (15263680, 1000573614) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_8 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 100 15263680 1000573614 = (15289844, 1005361261) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_9 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 74 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_10 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 48 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_11 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 26 22 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
private theorem commonGeometryArithmetic7045_20_12 : pluckerChunk 204 65 65 30 269 22 33 cML_commonGeometryArithmetic7045_20 rIL_commonGeometryArithmetic7045_20 1116 22 0 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
theorem commonGeometryArithmetic7045_20 : pluckerUGFast 204 65 65 30 269 22 = (15289844, 1005361261) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_20 root_commonGeometryArithmetic7045_20 cm_commonGeometryArithmetic7045_20 rl_commonGeometryArithmetic7045_20
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_20_11]
  exact commonGeometryArithmetic7045_20_12

private def cML_commonGeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_commonGeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909, 957, 1006, 1055, 1105]
private theorem cMF_commonGeometryArithmetic7045_21 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_21 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_21 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_commonGeometryArithmetic7045_21 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_21 : buildRInf 30 1116 200 1 = rIL_commonGeometryArithmetic7045_21 := by decide +kernel
private theorem commonGeometryArithmetic7045_21_0 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 308 0 0 = (281603, 9245305) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_1 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 282 281603 9245305 = (1925271, 67467579) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_2 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 256 1925271 67467579 = (5413209, 211218377) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_3 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 230 5413209 211218377 = (8570129, 412178903) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_4 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 204 8570129 412178903 = (10972633, 627547693) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_5 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 178 10972633 627547693 = (12620721, 818095115) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_6 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 152 12620721 818095115 = (13514649, 944622649) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_7 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 126 13514649 944622649 = (13737165, 981778906) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_8 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 100 13737165 981778906 = (13738319, 982003836) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_9 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 74 13738319 982003836 = (13738319, 982003836) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_10 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 48 13738319 982003836 = (13738319, 982003836) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_11 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 26 22 13738319 982003836 = (13738319, 982003836) := by decide +kernel
private theorem commonGeometryArithmetic7045_21_12 : pluckerChunk 204 65 65 30 269 30 33 cML_commonGeometryArithmetic7045_21 rIL_commonGeometryArithmetic7045_21 1116 22 0 13738319 982003836 = (13738319, 982003836) := by decide +kernel
theorem commonGeometryArithmetic7045_21 : pluckerUGFast 204 65 65 30 269 30 = (13738319, 982003836) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_21 root_commonGeometryArithmetic7045_21 cm_commonGeometryArithmetic7045_21 rl_commonGeometryArithmetic7045_21
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_21_11]
  exact commonGeometryArithmetic7045_21_12

private theorem commonGeometryArithmetic7045_22_0 : triRankChunk 135 58 58 26 70 115 0 = 487084 := by decide +kernel
private theorem commonGeometryArithmetic7045_22_1 : triRankChunk 135 58 58 26 70 45 487084 = 3942459 := by decide +kernel
private theorem commonGeometryArithmetic7045_22_2 : triRankChunk 135 58 58 26 45 0 3942459 = 5453679 := by decide +kernel
theorem commonGeometryArithmetic7045_22 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_22_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_22_1]
  exact commonGeometryArithmetic7045_22_2

private def cML_commonGeometryArithmetic7045_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_commonGeometryArithmetic7045_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883]
private theorem cMF_commonGeometryArithmetic7045_23 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_23 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_23 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_commonGeometryArithmetic7045_23 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_23 : buildRInf 13 891 200 1 = rIL_commonGeometryArithmetic7045_23 := by decide +kernel
private theorem commonGeometryArithmetic7045_23_0 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 274 0 0 = (276416, 4376028) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_1 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 248 276416 4376028 = (1887012, 34050471) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_2 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 222 1887012 34050471 = (4819700, 111963541) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_3 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 196 4819700 111963541 = (7264559, 234585005) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_4 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 170 7264559 234585005 = (9107270, 374710952) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_5 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 144 9107270 374710952 = (10347665, 501036359) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_6 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 118 10347665 501036359 = (10986659, 582362576) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_7 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 92 10986659 582362576 = (11125992, 603470179) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_8 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 66 11125992 603470179 = (11126408, 603543998) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_9 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 40 11126408 603543998 = (11126408, 603543998) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_10 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 26 14 11126408 603543998 = (11126408, 603543998) := by decide +kernel
private theorem commonGeometryArithmetic7045_23_11 : pluckerChunk 184 58 58 26 242 13 29 cML_commonGeometryArithmetic7045_23 rIL_commonGeometryArithmetic7045_23 891 14 0 11126408 603543998 = (11126408, 603543998) := by decide +kernel
theorem commonGeometryArithmetic7045_23 : pluckerUGFast 184 58 58 26 242 13 = (11126408, 603543998) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_23 root_commonGeometryArithmetic7045_23 cm_commonGeometryArithmetic7045_23 rl_commonGeometryArithmetic7045_23
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_23_10]
  exact commonGeometryArithmetic7045_23_11

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_commonGeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_commonGeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864]
private theorem cMF_commonGeometryArithmetic7045_24 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_24 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_24 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_commonGeometryArithmetic7045_24 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_24 : buildRInf 31 891 200 1 = rIL_commonGeometryArithmetic7045_24 := by decide +kernel
private theorem commonGeometryArithmetic7045_24_0 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 274 0 0 = (245294, 8299164) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_1 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 248 245294 8299164 = (1657458, 59759709) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_2 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 222 1657458 59759709 = (4154922, 174124552) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_3 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 196 4154922 174124552 = (6123577, 313616775) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_4 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 170 6123577 313616775 = (7489916, 445857546) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_5 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 144 7489916 445857546 = (8253944, 539526321) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_6 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 118 8253944 539526321 = (8459851, 569925548) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_7 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 92 8459851 569925548 = (8461211, 570162868) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_8 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 66 8461211 570162868 = (8461211, 570162868) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_9 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 40 8461211 570162868 = (8461211, 570162868) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_10 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 26 14 8461211 570162868 = (8461211, 570162868) := by decide +kernel
private theorem commonGeometryArithmetic7045_24_11 : pluckerChunk 184 58 58 26 242 31 29 cML_commonGeometryArithmetic7045_24 rIL_commonGeometryArithmetic7045_24 891 14 0 8461211 570162868 = (8461211, 570162868) := by decide +kernel
theorem commonGeometryArithmetic7045_24 : pluckerUGFast 184 58 58 26 242 31 = (8461211, 570162868) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_24 root_commonGeometryArithmetic7045_24 cm_commonGeometryArithmetic7045_24 rl_commonGeometryArithmetic7045_24
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_24_10]
  exact commonGeometryArithmetic7045_24_11

private theorem commonGeometryArithmetic7045_25_0 : triRankChunk 117 50 50 23 70 90 0 = 437857 := by decide +kernel
private theorem commonGeometryArithmetic7045_25_1 : triRankChunk 117 50 50 23 70 20 437857 = 2943396 := by decide +kernel
private theorem commonGeometryArithmetic7045_25_2 : triRankChunk 117 50 50 23 20 0 2943396 = 3101631 := by decide +kernel
theorem commonGeometryArithmetic7045_25 : triRankFastB 117 159 50 50 23 = 3101631 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_25_0]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_25_1]
  exact commonGeometryArithmetic7045_25_2

private def cML_commonGeometryArithmetic7045_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_commonGeometryArithmetic7045_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666]
private theorem cMF_commonGeometryArithmetic7045_26 : cFastB 50 50 23 209 50 50 = 672 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_26 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_26 : buildCMid 50 50 23 209 (nmin (159 + 1) 50) 0 = cML_commonGeometryArithmetic7045_26 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_26 : buildRInf 6 672 200 1 = rIL_commonGeometryArithmetic7045_26 := by decide +kernel
private theorem commonGeometryArithmetic7045_26_0 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 233 0 0 = (245294, 2166814) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_1 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 207 245294 2166814 = (1652812, 18320373) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_2 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 181 1652812 18320373 = (3607613, 63075429) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_3 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 155 3607613 63075429 = (5136861, 134712556) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_4 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 129 5136861 134712556 = (6211935, 212730314) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_5 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 103 6211935 212730314 = (6832742, 273514687) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_6 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 77 6832742 273514687 = (7032846, 297905865) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_7 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 51 7032846 297905865 = (7040616, 299025458) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_8 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 26 25 7040616 299025458 = (7040616, 299025458) := by decide +kernel
private theorem commonGeometryArithmetic7045_26_9 : pluckerChunk 159 50 50 23 209 6 25 cML_commonGeometryArithmetic7045_26 rIL_commonGeometryArithmetic7045_26 672 25 0 7040616 299025458 = (7040616, 299025458) := by decide +kernel
theorem commonGeometryArithmetic7045_26 : pluckerUGFast 159 50 50 23 209 6 = (7040616, 299025458) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_26 root_commonGeometryArithmetic7045_26 cm_commonGeometryArithmetic7045_26 rl_commonGeometryArithmetic7045_26
  rw [show 50 + 209 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_26_8]
  exact commonGeometryArithmetic7045_26_9

private def cML_commonGeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_commonGeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_commonGeometryArithmetic7045_27 : cFastB 50 50 23 209 50 50 = 672 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_27 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_27 : buildCMid 50 50 23 209 (nmin (159 + 1) 50) 0 = cML_commonGeometryArithmetic7045_27 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_27 : buildRInf 28 672 200 1 = rIL_commonGeometryArithmetic7045_27 := by decide +kernel
private theorem commonGeometryArithmetic7045_27_0 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 233 0 0 = (207256, 6391188) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_1 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 207 207256 6391188 = (1372722, 45473151) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_2 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 181 1372722 45473151 = (2874465, 118696868) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_3 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 155 2874465 118696868 = (3921849, 196874994) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_4 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 129 3921849 196874994 = (4514961, 256379275) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_5 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 103 4514961 256379275 = (4678215, 276750564) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_6 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 77 4678215 276750564 = (4679046, 276875865) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_7 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 51 4679046 276875865 = (4679046, 276875865) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_8 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 26 25 4679046 276875865 = (4679046, 276875865) := by decide +kernel
private theorem commonGeometryArithmetic7045_27_9 : pluckerChunk 159 50 50 23 209 28 25 cML_commonGeometryArithmetic7045_27 rIL_commonGeometryArithmetic7045_27 672 25 0 4679046 276875865 = (4679046, 276875865) := by decide +kernel
theorem commonGeometryArithmetic7045_27 : pluckerUGFast 159 50 50 23 209 28 = (4679046, 276875865) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_27 root_commonGeometryArithmetic7045_27 cm_commonGeometryArithmetic7045_27 rl_commonGeometryArithmetic7045_27
  rw [show 50 + 209 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_27_8]
  exact commonGeometryArithmetic7045_27_9

private theorem commonGeometryArithmetic7045_28_0 : triRankChunk 212 93 93 44 70 220 0 = 774455 := by decide +kernel
private theorem commonGeometryArithmetic7045_28_1 : triRankChunk 212 93 93 44 70 150 774455 = 6491150 := by decide +kernel
private theorem commonGeometryArithmetic7045_28_2 : triRankChunk 212 93 93 44 70 80 6491150 = 21804105 := by decide +kernel
private theorem commonGeometryArithmetic7045_28_3 : triRankChunk 212 93 93 44 70 10 21804105 = 33491395 := by decide +kernel
private theorem commonGeometryArithmetic7045_28_4 : triRankChunk 212 93 93 44 10 0 33491395 = 33536550 := by decide +kernel
theorem commonGeometryArithmetic7045_28 : triRankFastB 212 289 93 93 44 = 33536550 := by
  apply triRankFastB_of_chunk
  rw [show 289 + 1 = 70 + 220 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_28_0]
  rw [show 220 = 70 + 150 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_28_1]
  rw [show 150 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_28_2]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_28_3]
  exact commonGeometryArithmetic7045_28_4

private def cML_commonGeometryArithmetic7045_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_commonGeometryArithmetic7045_29 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211]
private theorem cMF_commonGeometryArithmetic7045_29 : cFastB 93 93 44 382 93 93 = 2250 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_29 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_29 : buildCMid 93 93 44 382 (nmin (289 + 1) 93) 0 = cML_commonGeometryArithmetic7045_29 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_29 : buildRInf 5 2250 200 1 = rIL_commonGeometryArithmetic7045_29 := by decide +kernel
private theorem commonGeometryArithmetic7045_29_0 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 449 0 0 = (471793, 3691330) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_1 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 423 471793 3691330 = (3328101, 33321534) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_2 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 397 3328101 33321534 = (10425389, 127521350) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_3 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 371 10425389 127521350 = (22595126, 335530235) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_4 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 345 22595126 335530235 = (35119552, 705070007) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_5 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 319 35119552 705070007 = (46449104, 1266101436) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_6 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 293 46449104 1266101436 = (56331593, 1997451153) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_7 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 267 56331593 1997451153 = (64695585, 2832561338) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_8 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 241 64695585 2832561338 = (71538577, 3692689607) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_9 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 215 71538577 3692689607 = (76860569, 4498743960) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_10 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 189 76860569 4498743960 = (80661562, 5171632589) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_11 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 163 80661562 5171632589 = (82969343, 5638261056) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_12 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 137 82969343 5638261056 = (84001686, 5872789916) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_13 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 111 84001686 5872789916 = (84215562, 5926789918) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_14 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 85 84215562 5926789918 = (84216421, 5927031005) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_15 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 59 84216421 5927031005 = (84216421, 5927031005) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_16 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 33 84216421 5927031005 = (84216421, 5927031005) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_17 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 26 7 84216421 5927031005 = (84216421, 5927031005) := by decide +kernel
private theorem commonGeometryArithmetic7045_29_18 : pluckerChunk 289 93 93 44 382 5 47 cML_commonGeometryArithmetic7045_29 rIL_commonGeometryArithmetic7045_29 2250 7 0 84216421 5927031005 = (84216421, 5927031005) := by decide +kernel
theorem commonGeometryArithmetic7045_29 : pluckerUGFast 289 93 93 44 382 5 = (84216421, 5927031005) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_29 root_commonGeometryArithmetic7045_29 cm_commonGeometryArithmetic7045_29 rl_commonGeometryArithmetic7045_29
  rw [show 93 + 382 = 26 + 449 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_0]
  rw [show 449 = 26 + 423 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_1]
  rw [show 423 = 26 + 397 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_2]
  rw [show 397 = 26 + 371 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_3]
  rw [show 371 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_4]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_5]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_6]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_7]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_8]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_9]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_10]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_11]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_12]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_13]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_14]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_15]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_16]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_29_17]
  exact commonGeometryArithmetic7045_29_18

private theorem commonGeometryArithmetic7045_30_0 : triRankChunk 300 131 131 62 70 339 0 = 1091359 := by decide +kernel
private theorem commonGeometryArithmetic7045_30_1 : triRankChunk 300 131 131 62 70 269 1091359 = 8854565 := by decide +kernel
private theorem commonGeometryArithmetic7045_30_2 : triRankChunk 300 131 131 62 70 199 8854565 = 30818684 := by decide +kernel
private theorem commonGeometryArithmetic7045_30_3 : triRankChunk 300 131 131 62 70 129 30818684 = 72969136 := by decide +kernel
private theorem commonGeometryArithmetic7045_30_4 : triRankChunk 300 131 131 62 70 59 72969136 = 122284809 := by decide +kernel
private theorem commonGeometryArithmetic7045_30_5 : triRankChunk 300 131 131 62 59 0 122284809 = 131516244 := by decide +kernel
theorem commonGeometryArithmetic7045_30 : triRankFastB 300 408 131 131 62 = 131516244 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_30_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_30_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_30_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_30_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_30_4]
  exact commonGeometryArithmetic7045_30_5

private def cML_commonGeometryArithmetic7045_31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2519, 2580, 2640, 2699, 2757, 2814, 2870, 2925, 2979, 3032, 3084, 3135, 3185, 3234, 3282, 3329, 3375, 3420, 3464, 3507, 3549, 3590, 3630, 3669, 3707, 3744, 3780, 3815, 3849, 3882, 3914, 3945, 3975, 4004, 4032, 4059, 4085, 4110, 4134, 4157, 4179, 4200, 4220, 4239, 4257, 4274, 4290, 4305, 4319, 4332, 4344, 4355, 4365, 4374, 4382, 4389, 4395, 4400, 4404, 4407, 4409]
private def rIL_commonGeometryArithmetic7045_31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354]
private theorem cMF_commonGeometryArithmetic7045_31 : cFastB 131 131 62 539 131 131 = 4410 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_31 : Nat.sqrt 4410 = 66 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_31 : buildCMid 131 131 62 539 (nmin (408 + 1) 131) 0 = cML_commonGeometryArithmetic7045_31 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_31 : buildRInf 9 4410 200 1 = rIL_commonGeometryArithmetic7045_31 := by decide +kernel
private theorem commonGeometryArithmetic7045_31_0 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 644 0 0 = (670628, 7927492) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_1 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 618 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_2 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 592 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_3 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 566 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_4 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 540 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_5 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 514 64459432 1331978930 = (100335867, 2441064180) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_6 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 488 100335867 2441064180 = (134324045, 4045684660) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_7 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 462 134324045 4045684660 = (165886355, 6192754891) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_8 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 436 165886355 6192754891 = (194660219, 8843180259) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_9 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 410 194660219 8843180259 = (220476992, 11884570555) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_10 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 384 220476992 11884570555 = (243312610, 15166893820) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_11 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 358 243312610 15166893820 = (263167068, 18535130601) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_12 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 332 263167068 18535130601 = (280040366, 21834260578) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_13 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 306 280040366 21834260578 = (293932504, 24909263431) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_14 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 280 293932504 24909263431 = (304843482, 27605118840) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_15 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 254 304843482 27605118840 = (312778394, 29768267671) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_16 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 228 312778394 29768267671 = (317883273, 31289281128) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_17 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 202 317883273 31289281128 = (320584296, 32163173802) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_18 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 176 320584296 32163173802 = (321540563, 32498226563) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_19 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 150 321540563 32498226563 = (321638133, 32535097275) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_20 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 124 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_21 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 98 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_22 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 72 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_23 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 46 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_24 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 26 20 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem commonGeometryArithmetic7045_31_25 : pluckerChunk 408 131 131 62 539 9 66 cML_commonGeometryArithmetic7045_31 rIL_commonGeometryArithmetic7045_31 4410 20 0 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
theorem commonGeometryArithmetic7045_31 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_31 root_commonGeometryArithmetic7045_31 cm_commonGeometryArithmetic7045_31 rl_commonGeometryArithmetic7045_31
  rw [show 131 + 539 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_0]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_1]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_2]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_3]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_4]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_5]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_6]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_7]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_8]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_9]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_10]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_11]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_12]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_13]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_14]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_15]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_16]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_17]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_18]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_19]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_20]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_21]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_22]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_23]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_31_24]
  exact commonGeometryArithmetic7045_31_25

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem commonGeometryArithmetic7045_32_0 : triRankChunk 285 126 126 59 70 318 0 = 1131664 := by decide +kernel
private theorem commonGeometryArithmetic7045_32_1 : triRankChunk 285 126 126 59 70 248 1131664 = 8899183 := by decide +kernel
private theorem commonGeometryArithmetic7045_32_2 : triRankChunk 285 126 126 59 70 178 8899183 = 30524591 := by decide +kernel
private theorem commonGeometryArithmetic7045_32_3 : triRankChunk 285 126 126 59 70 108 30524591 = 71028071 := by decide +kernel
private theorem commonGeometryArithmetic7045_32_4 : triRankChunk 285 126 126 59 70 38 71028071 = 106801116 := by decide +kernel
private theorem commonGeometryArithmetic7045_32_5 : triRankChunk 285 126 126 59 38 0 106801116 = 109342746 := by decide +kernel
theorem commonGeometryArithmetic7045_32 : triRankFastB 285 387 126 126 59 = 109342746 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_32_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_32_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_32_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_32_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_32_4]
  exact commonGeometryArithmetic7045_32_5

private def cML_commonGeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2369, 2427, 2484, 2540, 2595, 2649, 2702, 2754, 2805, 2855, 2904, 2952, 2999, 3045, 3090, 3134, 3177, 3219, 3260, 3300, 3339, 3377, 3414, 3450, 3485, 3519, 3552, 3584, 3615, 3645, 3674, 3702, 3729, 3755, 3780, 3804, 3827, 3849, 3870, 3890, 3909, 3927, 3944, 3960, 3975, 3989, 4002, 4014, 4025, 4035, 4044, 4052, 4059, 4065, 4070, 4074, 4077, 4079]
private def rIL_commonGeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023]
private theorem cMF_commonGeometryArithmetic7045_33 : cFastB 126 126 59 513 126 126 = 4080 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_33 : Nat.sqrt 4080 = 63 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_33 : buildCMid 126 126 59 513 (nmin (387 + 1) 126) 0 = cML_commonGeometryArithmetic7045_33 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_33 : buildRInf 2 4080 200 1 = rIL_commonGeometryArithmetic7045_33 := by decide +kernel
private theorem commonGeometryArithmetic7045_33_0 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 613 0 0 = (646422, 3116574) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_1 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 587 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_2 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 561 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_3 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 535 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_4 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 509 33082865 378019426 = (61666341, 844950352) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_5 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 483 61666341 844950352 = (93605121, 1623582571) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_6 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 457 93605121 1623582571 = (124007074, 2795750791) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_7 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 431 124007074 2795750791 = (152366758, 4423419914) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_8 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 405 152366758 4423419914 = (178247210, 6505415550) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_9 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 379 178247210 6505415550 = (201418852, 8957581475) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_10 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 353 201418852 8957581475 = (221833168, 11646496873) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_11 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 327 221833168 11646496873 = (239489404, 14428870623) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_12 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 301 239489404 14428870623 = (254387560, 17161282565) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_13 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 275 254387560 17161282565 = (266527636, 19700312539) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_14 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 249 266527636 19700312539 = (275909670, 21902549885) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_15 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 223 275909670 21902549885 = (282563863, 23632883585) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_16 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 197 282563863 23632883585 = (286691844, 24810042932) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_17 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 171 286691844 24810042932 = (288724225, 25441494406) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_18 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 145 288724225 25441494406 = (289320106, 25642674649) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_19 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 119 289320106 25642674649 = (289347805, 25652792174) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_20 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 93 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_21 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 67 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_22 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 41 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_23 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 26 15 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem commonGeometryArithmetic7045_33_24 : pluckerChunk 387 126 126 59 513 2 63 cML_commonGeometryArithmetic7045_33 rIL_commonGeometryArithmetic7045_33 4080 15 0 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
theorem commonGeometryArithmetic7045_33 : pluckerUGFast 387 126 126 59 513 2 = (289347805, 25652792174) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_33 root_commonGeometryArithmetic7045_33 cm_commonGeometryArithmetic7045_33 rl_commonGeometryArithmetic7045_33
  rw [show 126 + 513 = 26 + 613 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_0]
  rw [show 613 = 26 + 587 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_1]
  rw [show 587 = 26 + 561 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_2]
  rw [show 561 = 26 + 535 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_3]
  rw [show 535 = 26 + 509 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_4]
  rw [show 509 = 26 + 483 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_5]
  rw [show 483 = 26 + 457 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_6]
  rw [show 457 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_7]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_8]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_9]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_10]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_11]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_12]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_13]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_14]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_15]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_16]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_17]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_18]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_19]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_20]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_21]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_22]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_33_23]
  exact commonGeometryArithmetic7045_33_24

private theorem commonGeometryArithmetic7045_34_0 : triRankChunk 106 46 46 21 70 75 0 = 419563 := by decide +kernel
private theorem commonGeometryArithmetic7045_34_1 : triRankChunk 106 46 46 21 70 5 419563 = 2154842 := by decide +kernel
private theorem commonGeometryArithmetic7045_34_2 : triRankChunk 106 46 46 21 5 0 2154842 = 2158447 := by decide +kernel
theorem commonGeometryArithmetic7045_34 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_34_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_34_1]
  exact commonGeometryArithmetic7045_34_2

private def cML_commonGeometryArithmetic7045_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_commonGeometryArithmetic7045_35 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555]
private theorem cMF_commonGeometryArithmetic7045_35 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_35 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_35 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_commonGeometryArithmetic7045_35 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_35 : buildRInf 5 572 200 1 = rIL_commonGeometryArithmetic7045_35 := by decide +kernel
private theorem commonGeometryArithmetic7045_35_0 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 210 0 0 = (221088, 1732380) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_1 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 184 221088 1732380 = (1435122, 14856287) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_2 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 158 1435122 14856287 = (2878542, 50310913) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_3 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 132 2878542 50310913 = (3949560, 102993881) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_4 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 106 3949560 102993881 = (4633906, 154142329) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_5 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 80 4633906 154142329 = (4936085, 184155760) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_6 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 54 4936085 184155760 = (4973672, 188712672) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_7 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 28 4973672 188712672 = (4973672, 188712672) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_8 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 26 2 4973672 188712672 = (4973672, 188712672) := by decide +kernel
private theorem commonGeometryArithmetic7045_35_9 : pluckerChunk 144 46 46 21 190 5 23 cML_commonGeometryArithmetic7045_35 rIL_commonGeometryArithmetic7045_35 572 2 0 4973672 188712672 = (4973672, 188712672) := by decide +kernel
theorem commonGeometryArithmetic7045_35 : pluckerUGFast 144 46 46 21 190 5 = (4973672, 188712672) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_35 root_commonGeometryArithmetic7045_35 cm_commonGeometryArithmetic7045_35 rl_commonGeometryArithmetic7045_35
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_35_8]
  exact commonGeometryArithmetic7045_35_9

private theorem commonGeometryArithmetic7045_36_0 : triRankChunk 148 63 63 28 70 133 0 = 502557 := by decide +kernel
private theorem commonGeometryArithmetic7045_36_1 : triRankChunk 148 63 63 28 70 63 502557 = 4274441 := by decide +kernel
private theorem commonGeometryArithmetic7045_36_2 : triRankChunk 148 63 63 28 63 0 4274441 = 7697021 := by decide +kernel
theorem commonGeometryArithmetic7045_36 : triRankFastB 148 202 63 63 28 = 7697021 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 70 + 133 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_36_0]
  rw [show 133 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_36_1]
  exact commonGeometryArithmetic7045_36_2

private def cML_commonGeometryArithmetic7045_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_commonGeometryArithmetic7045_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_commonGeometryArithmetic7045_37 : cFastB 63 63 28 265 63 63 = 1044 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_37 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_37 : buildCMid 63 63 28 265 (nmin (202 + 1) 63) 0 = cML_commonGeometryArithmetic7045_37 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_37 : buildRInf 37 1044 200 1 = rIL_commonGeometryArithmetic7045_37 := by decide +kernel
private theorem commonGeometryArithmetic7045_37_0 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 302 0 0 = (266042, 10596984) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_1 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 276 266042 10596984 = (1810494, 76127325) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_2 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 250 1810494 76127325 = (4927287, 229412984) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_3 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 224 4927287 229412984 = (7611007, 424166712) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_4 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 198 7611007 424166712 = (9588983, 619089440) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_5 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 172 9588983 619089440 = (10861215, 777482480) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_6 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 146 10861215 777482480 = (11432923, 863420682) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_7 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 120 11432923 863420682 = (11500358, 875220032) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_8 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 94 11500358 875220032 = (11500358, 875220032) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_9 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 68 11500358 875220032 = (11500358, 875220032) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_10 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 42 11500358 875220032 = (11500358, 875220032) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_11 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 26 16 11500358 875220032 = (11500358, 875220032) := by decide +kernel
private theorem commonGeometryArithmetic7045_37_12 : pluckerChunk 202 63 63 28 265 37 32 cML_commonGeometryArithmetic7045_37 rIL_commonGeometryArithmetic7045_37 1044 16 0 11500358 875220032 = (11500358, 875220032) := by decide +kernel
theorem commonGeometryArithmetic7045_37 : pluckerUGFast 202 63 63 28 265 37 = (11500358, 875220032) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_37 root_commonGeometryArithmetic7045_37 cm_commonGeometryArithmetic7045_37 rl_commonGeometryArithmetic7045_37
  rw [show 63 + 265 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_37_11]
  exact commonGeometryArithmetic7045_37_12

private def cML_commonGeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_commonGeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem cMF_commonGeometryArithmetic7045_38 : cFastB 63 63 28 265 63 63 = 1044 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_38 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_38 : buildCMid 63 63 28 265 (nmin (202 + 1) 63) 0 = cML_commonGeometryArithmetic7045_38 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_38 : buildRInf 14 1044 200 1 = rIL_commonGeometryArithmetic7045_38 := by decide +kernel
private theorem commonGeometryArithmetic7045_38_0 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 302 0 0 = (305809, 5146651) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_1 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 276 305809 5146651 = (2103813, 40050123) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_2 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 250 2103813 40050123 = (5822989, 134208071) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_3 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 224 5822989 134208071 = (9205882, 292051664) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_4 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 198 9205882 292051664 = (11885026, 486304736) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_5 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 172 11885026 486304736 = (13858426, 680488856) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_6 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 146 13858426 680488856 = (15126082, 837905336) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_7 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 120 15126082 837905336 = (15697959, 923408985) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_8 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 94 15697959 923408985 = (15783073, 938178826) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_9 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 68 15783073 938178826 = (15783073, 938178826) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_10 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 42 15783073 938178826 = (15783073, 938178826) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_11 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 26 16 15783073 938178826 = (15783073, 938178826) := by decide +kernel
private theorem commonGeometryArithmetic7045_38_12 : pluckerChunk 202 63 63 28 265 14 32 cML_commonGeometryArithmetic7045_38 rIL_commonGeometryArithmetic7045_38 1044 16 0 15783073 938178826 = (15783073, 938178826) := by decide +kernel
theorem commonGeometryArithmetic7045_38 : pluckerUGFast 202 63 63 28 265 14 = (15783073, 938178826) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_38 root_commonGeometryArithmetic7045_38 cm_commonGeometryArithmetic7045_38 rl_commonGeometryArithmetic7045_38
  rw [show 63 + 265 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_38_11]
  exact commonGeometryArithmetic7045_38_12

private def cML_commonGeometryArithmetic7045_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_commonGeometryArithmetic7045_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947, 985, 1023]
private theorem cMF_commonGeometryArithmetic7045_39 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_39 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_39 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_39 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_39 : buildRInf 17 1054 200 1 = rIL_commonGeometryArithmetic7045_39 := by decide +kernel
private theorem commonGeometryArithmetic7045_39_0 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 299 0 0 = (295435, 5858530) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_1 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 273 295435 5858530 = (2027295, 44680488) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_2 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 247 2027295 44680488 = (5614795, 146832245) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_3 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 221 5614795 146832245 = (8841319, 310013350) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_4 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 195 8841319 310013350 = (11355805, 502368383) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_5 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 169 11355805 502368383 = (13157787, 686894660) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_6 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 143 13157787 686894660 = (14247265, 826541917) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_7 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 117 14247265 826541917 = (14652590, 888741190) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_8 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 91 14652590 888741190 = (14681610, 893892078) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_9 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 65 14681610 893892078 = (14681610, 893892078) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_10 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 39 14681610 893892078 = (14681610, 893892078) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_11 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 26 13 14681610 893892078 = (14681610, 893892078) := by decide +kernel
private theorem commonGeometryArithmetic7045_39_12 : pluckerChunk 199 63 63 30 262 17 32 cML_commonGeometryArithmetic7045_39 rIL_commonGeometryArithmetic7045_39 1054 13 0 14681610 893892078 = (14681610, 893892078) := by decide +kernel
theorem commonGeometryArithmetic7045_39 : pluckerUGFast 199 63 63 30 262 17 = (14681610, 893892078) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_39 root_commonGeometryArithmetic7045_39 cm_commonGeometryArithmetic7045_39 rl_commonGeometryArithmetic7045_39
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_39_11]
  exact commonGeometryArithmetic7045_39_12

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem commonGeometryArithmetic7045_40_0 : triRankChunk 139 60 60 28 70 120 0 = 519413 := by decide +kernel
private theorem commonGeometryArithmetic7045_40_1 : triRankChunk 139 60 60 28 70 50 519413 = 4196095 := by decide +kernel
private theorem commonGeometryArithmetic7045_40_2 : triRankChunk 139 60 60 28 50 0 4196095 = 6196489 := by decide +kernel
theorem commonGeometryArithmetic7045_40 : triRankFastB 139 189 60 60 28 = 6196489 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_40_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_40_1]
  exact commonGeometryArithmetic7045_40_2

private def cML_commonGeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_commonGeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936]
private theorem cMF_commonGeometryArithmetic7045_41 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_41 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_41 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_commonGeometryArithmetic7045_41 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_41 : buildRInf 23 957 200 1 = rIL_commonGeometryArithmetic7045_41 := by decide +kernel
private theorem commonGeometryArithmetic7045_41_0 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 283 0 0 = (267771, 6917028) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_1 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 257 267771 6917028 = (1823247, 51137106) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_2 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 231 1823247 51137106 = (4785525, 158892235) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_3 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 205 4785525 158892235 = (7253744, 308590212) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_4 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 179 7253744 308590212 = (9075031, 466306225) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_5 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 153 9075031 466306225 = (10249386, 598399810) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_6 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 127 10249386 598399810 = (10780905, 671798664) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_7 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 101 10780905 671798664 = (10846295, 682413166) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_8 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 75 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_9 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 49 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_10 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 26 23 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem commonGeometryArithmetic7045_41_11 : pluckerChunk 189 60 60 28 249 23 30 cML_commonGeometryArithmetic7045_41 rIL_commonGeometryArithmetic7045_41 957 23 0 10846295 682413166 = (10846295, 682413166) := by decide +kernel
theorem commonGeometryArithmetic7045_41 : pluckerUGFast 189 60 60 28 249 23 = (10846295, 682413166) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_41 root_commonGeometryArithmetic7045_41 cm_commonGeometryArithmetic7045_41 rl_commonGeometryArithmetic7045_41
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_41_10]
  exact commonGeometryArithmetic7045_41_11

private def cML_commonGeometryArithmetic7045_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_commonGeometryArithmetic7045_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930]
private theorem cMF_commonGeometryArithmetic7045_42 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_42 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_42 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_commonGeometryArithmetic7045_42 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_42 : buildRInf 20 957 200 1 = rIL_commonGeometryArithmetic7045_42 := by decide +kernel
private theorem commonGeometryArithmetic7045_42_0 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 283 0 0 = (272958, 6232050) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_1 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 257 272958 6232050 = (1861506, 46622679) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_2 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 231 1861506 46622679 = (4899995, 147449830) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_3 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 205 4899995 147449830 = (7452948, 293523719) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_4 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 179 7452948 293523719 = (9358969, 452021812) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_5 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 153 9358969 452021812 = (10618058, 589303645) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_6 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 127 10618058 589303645 = (11232000, 671969672) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_7 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 101 11232000 671969672 = (11335185, 688375704) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_8 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 75 11335185 688375704 = (11335185, 688375704) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_9 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 49 11335185 688375704 = (11335185, 688375704) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_10 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 26 23 11335185 688375704 = (11335185, 688375704) := by decide +kernel
private theorem commonGeometryArithmetic7045_42_11 : pluckerChunk 189 60 60 28 249 20 30 cML_commonGeometryArithmetic7045_42 rIL_commonGeometryArithmetic7045_42 957 23 0 11335185 688375704 = (11335185, 688375704) := by decide +kernel
theorem commonGeometryArithmetic7045_42 : pluckerUGFast 189 60 60 28 249 20 = (11335185, 688375704) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_42 root_commonGeometryArithmetic7045_42 cm_commonGeometryArithmetic7045_42 rl_commonGeometryArithmetic7045_42
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_42_10]
  exact commonGeometryArithmetic7045_42_11

private theorem commonGeometryArithmetic7045_43_0 : triRankChunk 138 59 59 25 70 119 0 = 484653 := by decide +kernel
private theorem commonGeometryArithmetic7045_43_1 : triRankChunk 138 59 59 25 70 49 484653 = 3977671 := by decide +kernel
private theorem commonGeometryArithmetic7045_43_2 : triRankChunk 138 59 59 25 49 0 3977671 = 5829951 := by decide +kernel
theorem commonGeometryArithmetic7045_43 : triRankFastB 138 188 59 59 25 = 5829951 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_43_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_43_1]
  exact commonGeometryArithmetic7045_43_2

private def cML_commonGeometryArithmetic7045_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_commonGeometryArithmetic7045_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874]
private theorem cMF_commonGeometryArithmetic7045_44 : cFastB 59 59 25 247 59 59 = 910 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_44 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_44 : buildCMid 59 59 25 247 (nmin (188 + 1) 59) 0 = cML_commonGeometryArithmetic7045_44 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_44 : buildRInf 19 910 200 1 = rIL_commonGeometryArithmetic7045_44 := by decide +kernel
private theorem commonGeometryArithmetic7045_44_0 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 280 0 0 = (272958, 5959092) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_1 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 254 272958 5959092 = (1861506, 44761173) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_2 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 228 1861506 44761173 = (4776139, 140565973) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_3 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 202 4776139 140565973 = (7191227, 278822130) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_4 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 176 7191227 278822130 = (8991155, 428550683) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_5 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 150 8991155 428550683 = (10175923, 557763312) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_6 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 124 10175923 557763312 = (10747316, 634712270) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_7 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 98 10747316 634712270 = (10838582, 649217940) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_8 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 72 10838582 649217940 = (10838582, 649217940) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_9 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 46 10838582 649217940 = (10838582, 649217940) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_10 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 26 20 10838582 649217940 = (10838582, 649217940) := by decide +kernel
private theorem commonGeometryArithmetic7045_44_11 : pluckerChunk 188 59 59 25 247 19 30 cML_commonGeometryArithmetic7045_44 rIL_commonGeometryArithmetic7045_44 910 20 0 10838582 649217940 = (10838582, 649217940) := by decide +kernel
theorem commonGeometryArithmetic7045_44 : pluckerUGFast 188 59 59 25 247 19 = (10838582, 649217940) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_44 root_commonGeometryArithmetic7045_44 cm_commonGeometryArithmetic7045_44 rl_commonGeometryArithmetic7045_44
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_44_10]
  exact commonGeometryArithmetic7045_44_11

private def cML_commonGeometryArithmetic7045_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_commonGeometryArithmetic7045_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874]
private theorem cMF_commonGeometryArithmetic7045_45 : cFastB 59 59 25 247 59 59 = 910 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_45 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_45 : buildCMid 59 59 25 247 (nmin (188 + 1) 59) 0 = cML_commonGeometryArithmetic7045_45 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_45 : buildRInf 25 910 200 1 = rIL_commonGeometryArithmetic7045_45 := by decide +kernel
private theorem commonGeometryArithmetic7045_45_0 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 280 0 0 = (262584, 7308300) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_1 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 254 262584 7308300 = (1784988, 53636991) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_2 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 228 1784988 53636991 = (4553618, 162253335) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_3 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 202 4553618 162253335 = (6810496, 306647182) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_4 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 176 6810496 306647182 = (8452214, 454286505) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_5 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 150 8452214 454286505 = (9478772, 573182984) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_6 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 124 9478772 573182984 = (9898315, 632504969) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_7 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 98 9898315 632504969 = (9931037, 637927474) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_8 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 72 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_9 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 46 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_10 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 26 20 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem commonGeometryArithmetic7045_45_11 : pluckerChunk 188 59 59 25 247 25 30 cML_commonGeometryArithmetic7045_45 rIL_commonGeometryArithmetic7045_45 910 20 0 9931037 637927474 = (9931037, 637927474) := by decide +kernel
theorem commonGeometryArithmetic7045_45 : pluckerUGFast 188 59 59 25 247 25 = (9931037, 637927474) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_45 root_commonGeometryArithmetic7045_45 cm_commonGeometryArithmetic7045_45 rl_commonGeometryArithmetic7045_45
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_45_10]
  exact commonGeometryArithmetic7045_45_11

private theorem commonGeometryArithmetic7045_46_0 : triRankChunk 135 57 57 27 70 115 0 = 466187 := by decide +kernel
private theorem commonGeometryArithmetic7045_46_1 : triRankChunk 135 57 57 27 70 45 466187 = 3836868 := by decide +kernel
private theorem commonGeometryArithmetic7045_46_2 : triRankChunk 135 57 57 27 45 0 3836868 = 5345963 := by decide +kernel
theorem commonGeometryArithmetic7045_46 : triRankFastB 135 184 57 57 27 = 5345963 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_46_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_46_1]
  exact commonGeometryArithmetic7045_46_2

private def cML_commonGeometryArithmetic7045_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_commonGeometryArithmetic7045_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865]
private theorem cMF_commonGeometryArithmetic7045_47 : cFastB 57 57 27 241 57 57 = 868 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_47 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_47 : buildCMid 57 57 27 241 (nmin (184 + 1) 57) 0 = cML_commonGeometryArithmetic7045_47 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_47 : buildRInf 15 868 200 1 = rIL_commonGeometryArithmetic7045_47 := by decide +kernel
private theorem commonGeometryArithmetic7045_47_0 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 272 0 0 = (272958, 4867260) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_1 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 246 272958 4867260 = (1861506, 37315149) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_2 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 220 1861506 37315149 = (4681461, 120141257) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_3 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 194 4681461 120141257 = (6992336, 244508924) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_4 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 168 6992336 244508924 = (8716448, 381956754) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_5 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 142 8716448 381956754 = (9853792, 501973248) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_6 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 116 9853792 501973248 = (10406153, 574289517) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_7 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 90 10406153 574289517 = (10500116, 588835157) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_8 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 64 10500116 588835157 = (10500116, 588835157) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_9 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 38 10500116 588835157 = (10500116, 588835157) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_10 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 26 12 10500116 588835157 = (10500116, 588835157) := by decide +kernel
private theorem commonGeometryArithmetic7045_47_11 : pluckerChunk 184 57 57 27 241 15 29 cML_commonGeometryArithmetic7045_47 rIL_commonGeometryArithmetic7045_47 868 12 0 10500116 588835157 = (10500116, 588835157) := by decide +kernel
theorem commonGeometryArithmetic7045_47 : pluckerUGFast 184 57 57 27 241 15 = (10500116, 588835157) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_47 root_commonGeometryArithmetic7045_47 cm_commonGeometryArithmetic7045_47 rl_commonGeometryArithmetic7045_47
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_47_10]
  exact commonGeometryArithmetic7045_47_11

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_commonGeometryArithmetic7045_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_commonGeometryArithmetic7045_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861]
private theorem cMF_commonGeometryArithmetic7045_48 : cFastB 57 57 27 241 57 57 = 868 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_48 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_48 : buildCMid 57 57 27 241 (nmin (184 + 1) 57) 0 = cML_commonGeometryArithmetic7045_48 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_48 : buildRInf 30 868 200 1 = rIL_commonGeometryArithmetic7045_48 := by decide +kernel
private theorem commonGeometryArithmetic7045_48_0 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 272 0 0 = (247023, 8110605) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_1 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 246 247023 8110605 = (1670211, 58548219) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_2 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 220 1670211 58548219 = (4136194, 170334826) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_3 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 194 4136194 170334826 = (6069866, 306911864) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_4 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 168 6069866 306911864 = (7416770, 436954686) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_5 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 142 7416770 436954686 = (8176907, 529951030) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_6 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 116 8176907 529951030 = (8388690, 561151608) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_7 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 90 8388690 561151608 = (8390470, 561460899) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_8 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 64 8390470 561460899 = (8390470, 561460899) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_9 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 38 8390470 561460899 = (8390470, 561460899) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_10 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 26 12 8390470 561460899 = (8390470, 561460899) := by decide +kernel
private theorem commonGeometryArithmetic7045_48_11 : pluckerChunk 184 57 57 27 241 30 29 cML_commonGeometryArithmetic7045_48 rIL_commonGeometryArithmetic7045_48 868 12 0 8390470 561460899 = (8390470, 561460899) := by decide +kernel
theorem commonGeometryArithmetic7045_48 : pluckerUGFast 184 57 57 27 241 30 = (8390470, 561460899) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_48 root_commonGeometryArithmetic7045_48 cm_commonGeometryArithmetic7045_48 rl_commonGeometryArithmetic7045_48
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_48_10]
  exact commonGeometryArithmetic7045_48_11

private theorem commonGeometryArithmetic7045_49_0 : triRankChunk 204 89 89 42 70 208 0 = 766561 := by decide +kernel
private theorem commonGeometryArithmetic7045_49_1 : triRankChunk 204 89 89 42 70 138 766561 = 6336189 := by decide +kernel
private theorem commonGeometryArithmetic7045_49_2 : triRankChunk 204 89 89 42 70 68 6336189 = 20773858 := by decide +kernel
private theorem commonGeometryArithmetic7045_49_3 : triRankChunk 204 89 89 42 68 0 20773858 = 28553563 := by decide +kernel
theorem commonGeometryArithmetic7045_49 : triRankFastB 204 277 89 89 42 = 28553563 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 70 + 208 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_49_0]
  rw [show 208 = 70 + 138 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_49_1]
  rw [show 138 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_49_2]
  exact commonGeometryArithmetic7045_49_3

private def cML_commonGeometryArithmetic7045_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061, 2063]
private def rIL_commonGeometryArithmetic7045_50 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052]
private theorem cMF_commonGeometryArithmetic7045_50 : cFastB 89 89 42 366 89 89 = 2064 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_50 : Nat.sqrt 2064 = 45 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_50 : buildCMid 89 89 42 366 (nmin (277 + 1) 89) 0 = cML_commonGeometryArithmetic7045_50 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_50 : buildRInf 3 2064 200 1 = rIL_commonGeometryArithmetic7045_50 := by decide +kernel
private theorem commonGeometryArithmetic7045_50_0 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 429 0 0 = (454503, 2647224) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_1 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 403 454503 2647224 = (3200571, 25648962) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_2 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 377 3200571 25648962 = (10006789, 102429062) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_3 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 351 10006789 102429062 = (21158137, 276869462) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_4 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 325 21158137 276869462 = (32151631, 592173425) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_5 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 299 32151631 592173425 = (42039145, 1075246163) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_6 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 273 42039145 1075246163 = (50587873, 1704062712) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_7 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 247 50587873 1704062712 = (57742579, 2415243338) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_8 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 221 57742579 2415243338 = (63502021, 3136397668) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_9 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 195 63502021 3136397668 = (67866199, 3794971974) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_10 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 169 67866199 3794971974 = (70836199, 4318619953) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_11 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 143 70836199 4318619953 = (72480179, 4649480017) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_12 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 117 72480179 4649480017 = (73077880, 4784670573) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_13 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 91 73077880 4784670573 = (73137565, 4799644502) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_14 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 65 73137565 4799644502 = (73137565, 4799644502) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_15 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 39 73137565 4799644502 = (73137565, 4799644502) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_16 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 26 13 73137565 4799644502 = (73137565, 4799644502) := by decide +kernel
private theorem commonGeometryArithmetic7045_50_17 : pluckerChunk 277 89 89 42 366 3 45 cML_commonGeometryArithmetic7045_50 rIL_commonGeometryArithmetic7045_50 2064 13 0 73137565 4799644502 = (73137565, 4799644502) := by decide +kernel
theorem commonGeometryArithmetic7045_50 : pluckerUGFast 277 89 89 42 366 3 = (73137565, 4799644502) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_50 root_commonGeometryArithmetic7045_50 cm_commonGeometryArithmetic7045_50 rl_commonGeometryArithmetic7045_50
  rw [show 89 + 366 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_0]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_1]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_2]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_3]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_4]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_5]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_6]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_7]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_8]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_9]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_10]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_11]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_12]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_13]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_14]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_15]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_50_16]
  exact commonGeometryArithmetic7045_50_17

private def cML_commonGeometryArithmetic7045_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_commonGeometryArithmetic7045_51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459]
private theorem cMF_commonGeometryArithmetic7045_51 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_51 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_51 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_commonGeometryArithmetic7045_51 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_51 : buildRInf 10 4473 200 1 = rIL_commonGeometryArithmetic7045_51 := by decide +kernel
private theorem commonGeometryArithmetic7045_51_0 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 646 0 0 = (668899, 8575965) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_1 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 620 668899 8575965 = (4781943, 71725551) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_2 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 594 4781943 71725551 = (15197429, 261405789) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_3 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 568 15197429 261405789 = (34354759, 667226593) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_4 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 542 34354759 667226593 = (64269957, 1392375839) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_5 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 516 64269957 1392375839 = (100476004, 2540312618) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_6 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 490 100476004 2540312618 = (134780510, 4193316778) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_7 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 464 134780510 4193316778 = (166608818, 6393982474) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_8 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 438 166608818 6393982474 = (195603776, 9098471576) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_9 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 412 195603776 9098471576 = (221597726, 12191462021) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_10 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 386 221597726 12191462021 = (244567933, 15520374257) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_11 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 360 244567933 15520374257 = (264514392, 18927974245) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_12 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 334 264514392 18927974245 = (281437103, 22257027089) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_13 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 308 281437103 22257027089 = (295336066, 25350297893) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_14 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 282 295336066 25350297893 = (306211281, 28050551761) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_15 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 256 306211281 28050551761 = (314069183, 30202405075) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_16 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 230 314069183 30202405075 = (319072363, 31699518019) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_17 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 204 319072363 31699518019 = (321673208, 32544598876) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_18 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 178 321673208 32544598876 = (322557182, 32855711289) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_19 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 152 322557182 32855711289 = (322634677, 32885128200) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_20 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 126 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_21 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 100 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_22 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 74 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_23 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 48 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_24 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 26 22 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem commonGeometryArithmetic7045_51_25 : pluckerChunk 408 132 132 62 540 10 66 cML_commonGeometryArithmetic7045_51 rIL_commonGeometryArithmetic7045_51 4473 22 0 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
theorem commonGeometryArithmetic7045_51 : pluckerUGFast 408 132 132 62 540 10 = (322634677, 32885128200) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_51 root_commonGeometryArithmetic7045_51 cm_commonGeometryArithmetic7045_51 rl_commonGeometryArithmetic7045_51
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_51_24]
  exact commonGeometryArithmetic7045_51_25

private theorem commonGeometryArithmetic7045_52_0 : triRankChunk 86 37 37 17 70 48 0 = 339756 := by decide +kernel
private theorem commonGeometryArithmetic7045_52_1 : triRankChunk 86 37 37 17 48 0 339756 = 945564 := by decide +kernel
theorem commonGeometryArithmetic7045_52 : triRankFastB 86 117 37 37 17 = 945564 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_52_0]
  exact commonGeometryArithmetic7045_52_1

private def cML_commonGeometryArithmetic7045_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_commonGeometryArithmetic7045_53 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375]
private theorem cMF_commonGeometryArithmetic7045_53 : cFastB 37 37 17 154 37 37 = 378 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_53 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_53 : buildCMid 37 37 17 154 (nmin (117 + 1) 37) 0 = cML_commonGeometryArithmetic7045_53 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_53 : buildRInf 5 378 200 1 = rIL_commonGeometryArithmetic7045_53 := by decide +kernel
private theorem commonGeometryArithmetic7045_53_0 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 26 165 0 0 = (174405, 1367610) := by decide +kernel
private theorem commonGeometryArithmetic7045_53_1 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 26 139 174405 1367610 = (934169, 11186276) := by decide +kernel
private theorem commonGeometryArithmetic7045_53_2 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 26 113 934169 11186276 = (1578642, 32527289) := by decide +kernel
private theorem commonGeometryArithmetic7045_53_3 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 26 87 1578642 32527289 = (1967914, 55308736) := by decide +kernel
private theorem commonGeometryArithmetic7045_53_4 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 26 61 1967914 55308736 = (2107218, 66793654) := by decide +kernel
private theorem commonGeometryArithmetic7045_53_5 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 26 35 2107218 66793654 = (2112877, 67379148) := by decide +kernel
private theorem commonGeometryArithmetic7045_53_6 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 26 9 2112877 67379148 = (2112877, 67379148) := by decide +kernel
private theorem commonGeometryArithmetic7045_53_7 : pluckerChunk 117 37 37 17 154 5 19 cML_commonGeometryArithmetic7045_53 rIL_commonGeometryArithmetic7045_53 378 9 0 2112877 67379148 = (2112877, 67379148) := by decide +kernel
theorem commonGeometryArithmetic7045_53 : pluckerUGFast 117 37 37 17 154 5 = (2112877, 67379148) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_53 root_commonGeometryArithmetic7045_53 cm_commonGeometryArithmetic7045_53 rl_commonGeometryArithmetic7045_53
  rw [show 37 + 154 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_53_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_53_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_53_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_53_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_53_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_53_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_53_6]
  exact commonGeometryArithmetic7045_53_7

private theorem commonGeometryArithmetic7045_54_0 : triRankChunk 146 63 63 29 70 130 0 = 528574 := by decide +kernel
private theorem commonGeometryArithmetic7045_54_1 : triRankChunk 146 63 63 29 70 60 528574 = 4388389 := by decide +kernel
private theorem commonGeometryArithmetic7045_54_2 : triRankChunk 146 63 63 29 60 0 4388389 = 7497069 := by decide +kernel
theorem commonGeometryArithmetic7045_54 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_54_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_54_1]
  exact commonGeometryArithmetic7045_54_2

private def cML_commonGeometryArithmetic7045_55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_commonGeometryArithmetic7045_55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_commonGeometryArithmetic7045_55 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_55 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_55 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_55 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_55 : buildRInf 50 1050 200 1 = rIL_commonGeometryArithmetic7045_55 := by decide +kernel
private theorem commonGeometryArithmetic7045_55_0 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 299 0 0 = (238378, 12594490) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_1 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 273 238378 12594490 = (1606446, 88447299) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_2 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 247 1606446 88447299 = (4331863, 257818124) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_3 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 221 4331863 257818124 = (6596177, 451362813) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_4 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 195 6596177 451362813 = (8150691, 624595730) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_5 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 169 8150691 624595730 = (8995555, 740623737) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_6 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 143 8995555 740623737 = (9204439, 774594651) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_7 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 117 9204439 774594651 = (9205210, 774741803) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_8 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 91 9205210 774741803 = (9205210, 774741803) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_9 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 65 9205210 774741803 = (9205210, 774741803) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_10 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 39 9205210 774741803 = (9205210, 774741803) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_11 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 26 13 9205210 774741803 = (9205210, 774741803) := by decide +kernel
private theorem commonGeometryArithmetic7045_55_12 : pluckerChunk 199 63 63 29 262 50 32 cML_commonGeometryArithmetic7045_55 rIL_commonGeometryArithmetic7045_55 1050 13 0 9205210 774741803 = (9205210, 774741803) := by decide +kernel
theorem commonGeometryArithmetic7045_55 : pluckerUGFast 199 63 63 29 262 50 = (9205210, 774741803) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_55 root_commonGeometryArithmetic7045_55 cm_commonGeometryArithmetic7045_55 rl_commonGeometryArithmetic7045_55
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_55_11]
  exact commonGeometryArithmetic7045_55_12

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_commonGeometryArithmetic7045_56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_commonGeometryArithmetic7045_56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem cMF_commonGeometryArithmetic7045_56 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_56 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_56 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_56 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_56 : buildRInf 9 1050 200 1 = rIL_commonGeometryArithmetic7045_56 := by decide +kernel
private theorem commonGeometryArithmetic7045_56_0 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 299 0 0 = (309267, 3658458) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_1 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 273 309267 3658458 = (2129319, 29887368) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_2 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 247 2129319 29887368 = (5930158, 104849362) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_3 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 221 5930158 104849362 = (9460496, 242193749) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_4 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 195 9460496 242193749 = (12293456, 424241524) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_5 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 169 12293456 424241524 = (14416616, 615547119) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_6 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 143 14416616 615547119 = (15829976, 779200934) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_7 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 117 15829976 779200934 = (16539887, 879257791) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_8 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 91 16539887 879257791 = (16702647, 906122880) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_9 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 65 16702647 906122880 = (16703751, 906332899) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_10 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 39 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_11 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 26 13 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem commonGeometryArithmetic7045_56_12 : pluckerChunk 199 63 63 29 262 9 32 cML_commonGeometryArithmetic7045_56 rIL_commonGeometryArithmetic7045_56 1050 13 0 16703751 906332899 = (16703751, 906332899) := by decide +kernel
theorem commonGeometryArithmetic7045_56 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_56 root_commonGeometryArithmetic7045_56 cm_commonGeometryArithmetic7045_56 rl_commonGeometryArithmetic7045_56
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_56_11]
  exact commonGeometryArithmetic7045_56_12

private def cML_commonGeometryArithmetic7045_57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_commonGeometryArithmetic7045_57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_commonGeometryArithmetic7045_57 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_57 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_57 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_57 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_57 : buildRInf 40 1054 200 1 = rIL_commonGeometryArithmetic7045_57 := by decide +kernel
private theorem commonGeometryArithmetic7045_57_0 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 299 0 0 = (255668, 10950960) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_1 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 273 255668 10950960 = (1733976, 78117819) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_2 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 247 1733976 78117819 = (4721247, 233766946) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_3 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 221 4721247 233766946 = (7269533, 425990081) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_4 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 195 7269533 425990081 = (9105315, 612142060) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_5 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 169 9105315 612142060 = (10228593, 755172654) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_6 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 143 10228593 755172654 = (10656857, 820708036) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_7 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 117 10656857 820708036 = (10682568, 825282844) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_8 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 91 10682568 825282844 = (10682568, 825282844) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_9 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 65 10682568 825282844 = (10682568, 825282844) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_10 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 39 10682568 825282844 = (10682568, 825282844) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_11 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 26 13 10682568 825282844 = (10682568, 825282844) := by decide +kernel
private theorem commonGeometryArithmetic7045_57_12 : pluckerChunk 199 63 63 30 262 40 32 cML_commonGeometryArithmetic7045_57 rIL_commonGeometryArithmetic7045_57 1054 13 0 10682568 825282844 = (10682568, 825282844) := by decide +kernel
theorem commonGeometryArithmetic7045_57 : pluckerUGFast 199 63 63 30 262 40 = (10682568, 825282844) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_57 root_commonGeometryArithmetic7045_57 cm_commonGeometryArithmetic7045_57 rl_commonGeometryArithmetic7045_57
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_57_11]
  exact commonGeometryArithmetic7045_57_12

private def cML_commonGeometryArithmetic7045_58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_commonGeometryArithmetic7045_58 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem cMF_commonGeometryArithmetic7045_58 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_58 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_58 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_58 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_58 : buildRInf 14 1054 200 1 = rIL_commonGeometryArithmetic7045_58 := by decide +kernel
private theorem commonGeometryArithmetic7045_58_0 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 299 0 0 = (300622, 5059438) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_1 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 273 300622 5059438 = (2065554, 39324363) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_2 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 247 2065554 39324363 = (5735969, 131889466) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_3 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 221 5735969 131889466 = (9073373, 287027054) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_4 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 195 9073373 287027054 = (11700335, 477013175) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_5 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 169 11700335 477013175 = (13614793, 665019292) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_6 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 143 13614793 665019292 = (14816747, 813995197) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_7 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 117 14816747 813995197 = (15323477, 889582096) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_8 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 91 15323477 889582096 = (15384164, 900077569) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_9 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 65 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_10 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 39 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_11 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 26 13 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem commonGeometryArithmetic7045_58_12 : pluckerChunk 199 63 63 30 262 14 32 cML_commonGeometryArithmetic7045_58 rIL_commonGeometryArithmetic7045_58 1054 13 0 15384164 900077569 = (15384164, 900077569) := by decide +kernel
theorem commonGeometryArithmetic7045_58 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_58 root_commonGeometryArithmetic7045_58 cm_commonGeometryArithmetic7045_58 rl_commonGeometryArithmetic7045_58
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_58_11]
  exact commonGeometryArithmetic7045_58_12

private theorem commonGeometryArithmetic7045_59_0 : triRankChunk 140 60 60 27 70 121 0 = 516523 := by decide +kernel
private theorem commonGeometryArithmetic7045_59_1 : triRankChunk 140 60 60 27 70 51 516523 = 4178750 := by decide +kernel
private theorem commonGeometryArithmetic7045_59_2 : triRankChunk 140 60 60 27 51 0 4178750 = 6269179 := by decide +kernel
theorem commonGeometryArithmetic7045_59 : triRankFastB 140 190 60 60 27 = 6269179 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 70 + 121 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_59_0]
  rw [show 121 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_59_1]
  exact commonGeometryArithmetic7045_59_2

private def cML_commonGeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_commonGeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904, 951]
private theorem cMF_commonGeometryArithmetic7045_60 : cFastB 60 60 27 250 60 60 = 952 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_60 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_60 : buildCMid 60 60 27 250 (nmin (190 + 1) 60) 0 = cML_commonGeometryArithmetic7045_60 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_60 : buildRInf 29 952 200 1 = rIL_commonGeometryArithmetic7045_60 := by decide +kernel
private theorem commonGeometryArithmetic7045_60_0 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 284 0 0 = (259126, 8248624) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_1 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 258 259126 8248624 = (1759482, 59910513) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_2 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 232 1759482 59910513 = (4584877, 180336646) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_3 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 206 4584877 180336646 = (6906287, 336085408) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_4 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 180 6906287 336085408 = (8584145, 492203266) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_5 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 154 8584145 492203266 = (9618451, 615225516) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_6 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 128 9618451 615225516 = (10021360, 673452818) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_7 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 102 10021360 673452818 = (10046806, 677754858) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_8 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 76 10046806 677754858 = (10046806, 677754858) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_9 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 50 10046806 677754858 = (10046806, 677754858) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_10 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 26 24 10046806 677754858 = (10046806, 677754858) := by decide +kernel
private theorem commonGeometryArithmetic7045_60_11 : pluckerChunk 190 60 60 27 250 29 30 cML_commonGeometryArithmetic7045_60 rIL_commonGeometryArithmetic7045_60 952 24 0 10046806 677754858 = (10046806, 677754858) := by decide +kernel
theorem commonGeometryArithmetic7045_60 : pluckerUGFast 190 60 60 27 250 29 = (10046806, 677754858) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_60 root_commonGeometryArithmetic7045_60 cm_commonGeometryArithmetic7045_60 rl_commonGeometryArithmetic7045_60
  rw [show 60 + 250 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_0]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_1]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_2]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_3]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_4]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_5]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_6]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_7]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_8]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_9]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_60_10]
  exact commonGeometryArithmetic7045_60_11

private def cML_commonGeometryArithmetic7045_61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_commonGeometryArithmetic7045_61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931]
private theorem cMF_commonGeometryArithmetic7045_61 : cFastB 60 60 27 250 60 60 = 952 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_61 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_61 : buildCMid 60 60 27 250 (nmin (190 + 1) 60) 0 = cML_commonGeometryArithmetic7045_61 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_61 : buildRInf 18 952 200 1 = rIL_commonGeometryArithmetic7045_61 := by decide +kernel
private theorem commonGeometryArithmetic7045_61_0 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 284 0 0 = (278145, 5794095) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_1 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 258 278145 5794095 = (1899765, 43778463) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_2 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 232 1899765 43778463 = (4999586, 140098877) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_3 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 206 4999586 140098877 = (7621577, 283971806) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_4 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 180 7621577 283971806 = (9600021, 443843856) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_5 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 154 9600021 443843856 = (10934913, 586250770) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_6 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 128 10934913 586250770 = (11626878, 677810471) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_7 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 102 11626878 677810471 = (11775141, 701078794) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_8 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 76 11775141 701078794 = (11775418, 701129810) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_9 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 50 11775418 701129810 = (11775418, 701129810) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_10 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 26 24 11775418 701129810 = (11775418, 701129810) := by decide +kernel
private theorem commonGeometryArithmetic7045_61_11 : pluckerChunk 190 60 60 27 250 18 30 cML_commonGeometryArithmetic7045_61 rIL_commonGeometryArithmetic7045_61 952 24 0 11775418 701129810 = (11775418, 701129810) := by decide +kernel
theorem commonGeometryArithmetic7045_61 : pluckerUGFast 190 60 60 27 250 18 = (11775418, 701129810) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_61 root_commonGeometryArithmetic7045_61 cm_commonGeometryArithmetic7045_61 rl_commonGeometryArithmetic7045_61
  rw [show 60 + 250 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_0]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_1]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_2]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_3]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_4]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_5]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_6]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_7]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_8]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_9]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_61_10]
  exact commonGeometryArithmetic7045_61_11

private def cML_commonGeometryArithmetic7045_62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_commonGeometryArithmetic7045_62 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917]
private theorem cMF_commonGeometryArithmetic7045_62 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_62 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_62 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_commonGeometryArithmetic7045_62 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_62 : buildRInf 25 957 200 1 = rIL_commonGeometryArithmetic7045_62 := by decide +kernel
private theorem commonGeometryArithmetic7045_62_0 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 283 0 0 = (264313, 7356390) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_1 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 257 264313 7356390 = (1797741, 54019194) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_2 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 231 1797741 54019194 = (4710125, 166051551) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_3 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 205 4710125 166051551 = (7124290, 317745366) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_4 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 179 7124290 317745366 = (8891523, 474646409) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_5 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 153 8891523 474646409 = (10011824, 603114216) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_6 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 127 10011824 603114216 = (10491754, 670434000) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_7 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 101 10491754 670434000 = (10538419, 678112142) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_8 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 75 10538419 678112142 = (10538419, 678112142) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_9 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 49 10538419 678112142 = (10538419, 678112142) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_10 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 26 23 10538419 678112142 = (10538419, 678112142) := by decide +kernel
private theorem commonGeometryArithmetic7045_62_11 : pluckerChunk 189 60 60 28 249 25 30 cML_commonGeometryArithmetic7045_62 rIL_commonGeometryArithmetic7045_62 957 23 0 10538419 678112142 = (10538419, 678112142) := by decide +kernel
theorem commonGeometryArithmetic7045_62 : pluckerUGFast 189 60 60 28 249 25 = (10538419, 678112142) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_62 root_commonGeometryArithmetic7045_62 cm_commonGeometryArithmetic7045_62 rl_commonGeometryArithmetic7045_62
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_62_10]
  exact commonGeometryArithmetic7045_62_11

private def cML_commonGeometryArithmetic7045_63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_commonGeometryArithmetic7045_63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947]
private theorem cMF_commonGeometryArithmetic7045_63 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_63 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_63 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_commonGeometryArithmetic7045_63 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_63 : buildRInf 21 957 200 1 = rIL_commonGeometryArithmetic7045_63 := by decide +kernel
private theorem commonGeometryArithmetic7045_63_0 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 283 0 0 = (271229, 6463834) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_1 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 257 271229 6463834 = (1848753, 48152994) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_2 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 231 1848753 48152994 = (4861611, 151363473) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_3 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 205 4861611 151363473 = (7385704, 298741366) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_4 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 179 7385704 298741366 = (9262865, 457042743) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_5 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 153 9262865 457042743 = (10493094, 592627140) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_6 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 127 10493094 592627140 = (11078792, 672180572) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_7 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 101 11078792 672180572 = (11167880, 686444721) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_8 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 75 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_9 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 49 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_10 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 26 23 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem commonGeometryArithmetic7045_63_11 : pluckerChunk 189 60 60 28 249 21 30 cML_commonGeometryArithmetic7045_63 rIL_commonGeometryArithmetic7045_63 957 23 0 11167880 686444721 = (11167880, 686444721) := by decide +kernel
theorem commonGeometryArithmetic7045_63 : pluckerUGFast 189 60 60 28 249 21 = (11167880, 686444721) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_63 root_commonGeometryArithmetic7045_63 cm_commonGeometryArithmetic7045_63 rl_commonGeometryArithmetic7045_63
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_63_10]
  exact commonGeometryArithmetic7045_63_11

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem commonGeometryArithmetic7045_64_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem commonGeometryArithmetic7045_64_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem commonGeometryArithmetic7045_64_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
theorem commonGeometryArithmetic7045_64 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_64_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_64_1]
  exact commonGeometryArithmetic7045_64_2

private def cML_commonGeometryArithmetic7045_65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_commonGeometryArithmetic7045_65 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841]
private theorem cMF_commonGeometryArithmetic7045_65 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_65 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_65 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_commonGeometryArithmetic7045_65 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_65 : buildRInf 22 864 200 1 = rIL_commonGeometryArithmetic7045_65 := by decide +kernel
private theorem commonGeometryArithmetic7045_65_0 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 272 0 0 = (260855, 6477645) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_1 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 246 260855 6477645 = (1772235, 47938083) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_2 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 220 1772235 47938083 = (4408937, 145878740) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_3 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 194 4408937 145878740 = (6519955, 277457902) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_4 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 168 6519955 277457902 = (8046909, 412218320) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_5 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 142 8046909 412218320 = (8989799, 519788666) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_6 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 116 8989799 519788666 = (9358625, 571216429) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_7 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 90 9358625 571216429 = (9382748, 575160309) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_8 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 64 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_9 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 38 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_10 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 26 12 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem commonGeometryArithmetic7045_65_11 : pluckerChunk 184 57 57 26 241 22 29 cML_commonGeometryArithmetic7045_65 rIL_commonGeometryArithmetic7045_65 864 12 0 9382748 575160309 = (9382748, 575160309) := by decide +kernel
theorem commonGeometryArithmetic7045_65 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_65 root_commonGeometryArithmetic7045_65 cm_commonGeometryArithmetic7045_65 rl_commonGeometryArithmetic7045_65
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_65_10]
  exact commonGeometryArithmetic7045_65_11

private def cML_commonGeometryArithmetic7045_66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_commonGeometryArithmetic7045_66 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_commonGeometryArithmetic7045_66 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_66 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_66 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_commonGeometryArithmetic7045_66 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_66 : buildRInf 21 864 200 1 = rIL_commonGeometryArithmetic7045_66 := by decide +kernel
private theorem commonGeometryArithmetic7045_66_0 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_1 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_2 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_3 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_4 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_5 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_6 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_7 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_8 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_9 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_10 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem commonGeometryArithmetic7045_66_11 : pluckerChunk 184 57 57 26 241 21 29 cML_commonGeometryArithmetic7045_66 rIL_commonGeometryArithmetic7045_66 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
theorem commonGeometryArithmetic7045_66 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_66 root_commonGeometryArithmetic7045_66 cm_commonGeometryArithmetic7045_66 rl_commonGeometryArithmetic7045_66
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_66_10]
  exact commonGeometryArithmetic7045_66_11

private theorem commonGeometryArithmetic7045_67_0 : triRankChunk 134 57 57 24 70 114 0 = 456275 := by decide +kernel
private theorem commonGeometryArithmetic7045_67_1 : triRankChunk 134 57 57 24 70 44 456275 = 3748985 := by decide +kernel
private theorem commonGeometryArithmetic7045_67_2 : triRankChunk 134 57 57 24 44 0 3748985 = 5146020 := by decide +kernel
theorem commonGeometryArithmetic7045_67 : triRankFastB 134 183 57 57 24 = 5146020 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_67_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_67_1]
  exact commonGeometryArithmetic7045_67_2

private def cML_commonGeometryArithmetic7045_68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 574, 597, 619, 640, 660, 679, 697, 714, 730, 745, 759, 772, 784, 795, 805, 814, 822, 829, 835, 840, 844, 847, 849]
private def rIL_commonGeometryArithmetic7045_68 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819]
private theorem cMF_commonGeometryArithmetic7045_68 : cFastB 57 57 24 240 57 57 = 850 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_68 : Nat.sqrt 850 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_68 : buildCMid 57 57 24 240 (nmin (183 + 1) 57) 0 = cML_commonGeometryArithmetic7045_68 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_68 : buildRInf 18 850 200 1 = rIL_commonGeometryArithmetic7045_68 := by decide +kernel
private theorem commonGeometryArithmetic7045_68_0 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 271 0 0 = (266042, 5542186) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_1 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 245 266042 5542186 = (1810049, 41723040) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_2 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 219 1810049 41723040 = (4475213, 129721473) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_3 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 193 4475213 129721473 = (6626323, 254373728) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_4 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 167 6626323 254373728 = (8202833, 386593803) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_5 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 141 8202833 386593803 = (9204743, 496502498) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_6 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 115 9204743 496502498 = (9637273, 554941847) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_7 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 89 9637273 554941847 = (9682043, 562057267) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_8 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 63 9682043 562057267 = (9682043, 562057267) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_9 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 37 9682043 562057267 = (9682043, 562057267) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_10 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 26 11 9682043 562057267 = (9682043, 562057267) := by decide +kernel
private theorem commonGeometryArithmetic7045_68_11 : pluckerChunk 183 57 57 24 240 18 29 cML_commonGeometryArithmetic7045_68 rIL_commonGeometryArithmetic7045_68 850 11 0 9682043 562057267 = (9682043, 562057267) := by decide +kernel
theorem commonGeometryArithmetic7045_68 : pluckerUGFast 183 57 57 24 240 18 = (9682043, 562057267) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_68 root_commonGeometryArithmetic7045_68 cm_commonGeometryArithmetic7045_68 rl_commonGeometryArithmetic7045_68
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_68_10]
  exact commonGeometryArithmetic7045_68_11

private def cML_commonGeometryArithmetic7045_69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 574, 597, 619, 640, 660, 679, 697, 714, 730, 745, 759, 772, 784, 795, 805, 814, 822, 829, 835, 840, 844, 847, 849]
private def rIL_commonGeometryArithmetic7045_69 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822]
private theorem cMF_commonGeometryArithmetic7045_69 : cFastB 57 57 24 240 57 57 = 850 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_69 : Nat.sqrt 850 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_69 : buildCMid 57 57 24 240 (nmin (183 + 1) 57) 0 = cML_commonGeometryArithmetic7045_69 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_69 : buildRInf 24 850 200 1 = rIL_commonGeometryArithmetic7045_69 := by decide +kernel
private theorem commonGeometryArithmetic7045_69_0 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 271 0 0 = (255668, 6860272) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_1 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 245 255668 6860272 = (1733549, 50366928) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_2 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 219 1733549 50366928 = (4258905, 149981675) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_3 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 193 4258905 149981675 = (6261477, 279579520) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_4 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 167 6261477 279579520 = (7689449, 409021209) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_5 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 141 7689449 409021209 = (8542821, 508427536) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_6 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 115 8542821 508427536 = (8839083, 550434377) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_7 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 89 8839083 550434377 = (8849751, 552210099) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_8 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 63 8849751 552210099 = (8849751, 552210099) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_9 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 37 8849751 552210099 = (8849751, 552210099) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_10 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 26 11 8849751 552210099 = (8849751, 552210099) := by decide +kernel
private theorem commonGeometryArithmetic7045_69_11 : pluckerChunk 183 57 57 24 240 24 29 cML_commonGeometryArithmetic7045_69 rIL_commonGeometryArithmetic7045_69 850 11 0 8849751 552210099 = (8849751, 552210099) := by decide +kernel
theorem commonGeometryArithmetic7045_69 : pluckerUGFast 183 57 57 24 240 24 = (8849751, 552210099) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_69 root_commonGeometryArithmetic7045_69 cm_commonGeometryArithmetic7045_69 rl_commonGeometryArithmetic7045_69
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_69_10]
  exact commonGeometryArithmetic7045_69_11

private theorem commonGeometryArithmetic7045_70_0 : triRankChunk 119 50 50 24 70 93 0 = 420845 := by decide +kernel
private theorem commonGeometryArithmetic7045_70_1 : triRankChunk 119 50 50 24 70 23 420845 = 3005884 := by decide +kernel
private theorem commonGeometryArithmetic7045_70_2 : triRankChunk 119 50 50 24 23 0 3005884 = 3241634 := by decide +kernel
theorem commonGeometryArithmetic7045_70 : triRankFastB 119 162 50 50 24 = 3241634 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 70 + 93 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_70_0]
  rw [show 93 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_70_1]
  exact commonGeometryArithmetic7045_70_2

private def cML_commonGeometryArithmetic7045_71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 399, 422, 444, 465, 485, 504, 522, 539, 555, 570, 584, 597, 609, 620, 630, 639, 647, 654, 660, 665, 669, 672, 674]
private def rIL_commonGeometryArithmetic7045_71 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647]
private theorem cMF_commonGeometryArithmetic7045_71 : cFastB 50 50 24 212 50 50 = 675 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_71 : Nat.sqrt 675 = 25 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_71 : buildCMid 50 50 24 212 (nmin (162 + 1) 50) 0 = cML_commonGeometryArithmetic7045_71 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_71 : buildRInf 10 675 200 1 = rIL_commonGeometryArithmetic7045_71 := by decide +kernel
private theorem commonGeometryArithmetic7045_71_0 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 236 0 0 = (243565, 3125835) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_1 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 210 243565 3125835 = (1641200, 24757386) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_2 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 184 1641200 24757386 = (3558326, 79379195) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_3 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 158 3558326 79379195 = (5029367, 158328806) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_4 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 132 5029367 158328806 = (6044108, 238939349) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_5 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 106 6044108 238939349 = (6602565, 297485002) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_6 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 80 6602565 297485002 = (6749330, 316378252) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_7 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 54 6749330 316378252 = (6750887, 316615591) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_8 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 28 6750887 316615591 = (6750887, 316615591) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_9 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 26 2 6750887 316615591 = (6750887, 316615591) := by decide +kernel
private theorem commonGeometryArithmetic7045_71_10 : pluckerChunk 162 50 50 24 212 10 25 cML_commonGeometryArithmetic7045_71 rIL_commonGeometryArithmetic7045_71 675 2 0 6750887 316615591 = (6750887, 316615591) := by decide +kernel
theorem commonGeometryArithmetic7045_71 : pluckerUGFast 162 50 50 24 212 10 = (6750887, 316615591) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_71 root_commonGeometryArithmetic7045_71 cm_commonGeometryArithmetic7045_71 rl_commonGeometryArithmetic7045_71
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_71_9]
  exact commonGeometryArithmetic7045_71_10

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_commonGeometryArithmetic7045_72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 399, 422, 444, 465, 485, 504, 522, 539, 555, 570, 584, 597, 609, 620, 630, 639, 647, 654, 660, 665, 669, 672, 674]
private def rIL_commonGeometryArithmetic7045_72 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669]
private theorem cMF_commonGeometryArithmetic7045_72 : cFastB 50 50 24 212 50 50 = 675 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_72 : Nat.sqrt 675 = 25 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_72 : buildCMid 50 50 24 212 (nmin (162 + 1) 50) 0 = cML_commonGeometryArithmetic7045_72 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_72 : buildRInf 26 675 200 1 = rIL_commonGeometryArithmetic7045_72 := by decide +kernel
private theorem commonGeometryArithmetic7045_72_0 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 236 0 0 = (215901, 6225771) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_1 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 210 215901 6225771 = (1437377, 44721582) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_2 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 184 1437377 44721582 = (3034596, 119329879) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_3 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 158 3034596 119329879 = (4175411, 202162954) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_4 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 132 4175411 202162954 = (4859926, 269485209) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_5 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 106 4859926 269485209 = (5098141, 298844605) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_6 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 80 5098141 298844605 = (5105036, 299860231) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_7 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 54 5105036 299860231 = (5105036, 299860231) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_8 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 28 5105036 299860231 = (5105036, 299860231) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_9 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 26 2 5105036 299860231 = (5105036, 299860231) := by decide +kernel
private theorem commonGeometryArithmetic7045_72_10 : pluckerChunk 162 50 50 24 212 26 25 cML_commonGeometryArithmetic7045_72 rIL_commonGeometryArithmetic7045_72 675 2 0 5105036 299860231 = (5105036, 299860231) := by decide +kernel
theorem commonGeometryArithmetic7045_72 : pluckerUGFast 162 50 50 24 212 26 = (5105036, 299860231) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_72 root_commonGeometryArithmetic7045_72 cm_commonGeometryArithmetic7045_72 rl_commonGeometryArithmetic7045_72
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_72_9]
  exact commonGeometryArithmetic7045_72_10

private def cML_commonGeometryArithmetic7045_73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_commonGeometryArithmetic7045_73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648]
private theorem cMF_commonGeometryArithmetic7045_73 : cFastB 50 50 23 209 50 50 = 672 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_73 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_73 : buildCMid 50 50 23 209 (nmin (159 + 1) 50) 0 = cML_commonGeometryArithmetic7045_73 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_73 : buildRInf 8 672 200 1 = rIL_commonGeometryArithmetic7045_73 := by decide +kernel
private theorem commonGeometryArithmetic7045_73_0 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 233 0 0 = (241836, 2620008) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_1 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 207 241836 2620008 = (1627316, 21302261) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_2 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 181 1627316 21302261 = (3530961, 70401300) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_3 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 155 3530961 70401300 = (4997828, 144431536) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_4 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 129 4997828 144431536 = (6010424, 221601044) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_5 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 103 6010424 221601044 = (6568787, 278292150) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_6 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 77 6568787 278292150 = (6719894, 297231999) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_7 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 51 6719894 297231999 = (6722054, 297552812) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_8 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 26 25 6722054 297552812 = (6722054, 297552812) := by decide +kernel
private theorem commonGeometryArithmetic7045_73_9 : pluckerChunk 159 50 50 23 209 8 25 cML_commonGeometryArithmetic7045_73 rIL_commonGeometryArithmetic7045_73 672 25 0 6722054 297552812 = (6722054, 297552812) := by decide +kernel
theorem commonGeometryArithmetic7045_73 : pluckerUGFast 159 50 50 23 209 8 = (6722054, 297552812) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_73 root_commonGeometryArithmetic7045_73 cm_commonGeometryArithmetic7045_73 rl_commonGeometryArithmetic7045_73
  rw [show 50 + 209 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_73_8]
  exact commonGeometryArithmetic7045_73_9

private def cML_commonGeometryArithmetic7045_74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_commonGeometryArithmetic7045_74 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_commonGeometryArithmetic7045_74 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_74 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_74 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_74 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_74 : buildRInf 46 1050 200 1 = rIL_commonGeometryArithmetic7045_74 := by decide +kernel
private theorem commonGeometryArithmetic7045_74_0 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 299 0 0 = (245294, 11978574) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_1 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 273 245294 11978574 = (1657458, 84621579) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_2 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 247 1657458 84621579 = (4484243, 248972780) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_3 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 221 4484243 248972780 = (6857757, 442366357) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_4 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 195 6857757 442366357 = (8521471, 621126562) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_5 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 169 8521471 621126562 = (9475390, 748343243) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_6 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 143 9475390 748343243 = (9763704, 794152849) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_7 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 117 9763704 794152849 = (9768946, 795123385) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_8 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 91 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_9 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 65 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_10 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 39 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_11 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 26 13 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem commonGeometryArithmetic7045_74_12 : pluckerChunk 199 63 63 29 262 46 32 cML_commonGeometryArithmetic7045_74 rIL_commonGeometryArithmetic7045_74 1050 13 0 9768946 795123385 = (9768946, 795123385) := by decide +kernel
theorem commonGeometryArithmetic7045_74 : pluckerUGFast 199 63 63 29 262 46 = (9768946, 795123385) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_74 root_commonGeometryArithmetic7045_74 cm_commonGeometryArithmetic7045_74 rl_commonGeometryArithmetic7045_74
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_74_11]
  exact commonGeometryArithmetic7045_74_12

private def cML_commonGeometryArithmetic7045_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_commonGeometryArithmetic7045_75 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_commonGeometryArithmetic7045_75 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_75 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_75 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_commonGeometryArithmetic7045_75 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_75 : buildRInf 37 1054 200 1 = rIL_commonGeometryArithmetic7045_75 := by decide +kernel
private theorem commonGeometryArithmetic7045_75_0 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 299 0 0 = (260855, 10390470) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_1 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 273 260855 10390470 = (1772235, 74521608) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_2 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 247 1772235 74521608 = (4835734, 224943339) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_3 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 221 4835734 224943339 = (7466232, 415482844) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_4 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 195 7466232 415482844 = (9384226, 604226217) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_5 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 169 9384226 604226217 = (10589716, 754123250) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_6 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 143 10589716 754123250 = (11092702, 829618079) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_7 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 117 11092702 829618079 = (11136937, 837348373) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_8 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 91 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_9 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 65 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_10 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 39 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_11 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 26 13 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem commonGeometryArithmetic7045_75_12 : pluckerChunk 199 63 63 30 262 37 32 cML_commonGeometryArithmetic7045_75 rIL_commonGeometryArithmetic7045_75 1054 13 0 11136937 837348373 = (11136937, 837348373) := by decide +kernel
theorem commonGeometryArithmetic7045_75 : pluckerUGFast 199 63 63 30 262 37 = (11136937, 837348373) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_75 root_commonGeometryArithmetic7045_75 cm_commonGeometryArithmetic7045_75 rl_commonGeometryArithmetic7045_75
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_75_11]
  exact commonGeometryArithmetic7045_75_12

private theorem commonGeometryArithmetic7045_76_0 : triRankChunk 139 59 59 28 70 120 0 = 494564 := by decide +kernel
private theorem commonGeometryArithmetic7045_76_1 : triRankChunk 139 59 59 28 70 50 494564 = 4061320 := by decide +kernel
private theorem commonGeometryArithmetic7045_76_2 : triRankChunk 139 59 59 28 50 0 4061320 = 6045355 := by decide +kernel
theorem commonGeometryArithmetic7045_76 : triRankFastB 139 189 59 59 28 = 6045355 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_76_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_76_1]
  exact commonGeometryArithmetic7045_76_2

private def cML_commonGeometryArithmetic7045_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_commonGeometryArithmetic7045_77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883, 927]
private theorem cMF_commonGeometryArithmetic7045_77 : cFastB 59 59 28 248 59 59 = 928 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_77 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_77 : buildCMid 59 59 28 248 (nmin (189 + 1) 59) 0 = cML_commonGeometryArithmetic7045_77 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_77 : buildRInf 26 928 200 1 = rIL_commonGeometryArithmetic7045_77 := by decide +kernel
private theorem commonGeometryArithmetic7045_77_0 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 281 0 0 = (262584, 7570884) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_1 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 255 262584 7570884 = (1784988, 55421979) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_2 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 229 1784988 55421979 = (4604630, 168346760) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_3 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 203 4604630 168346760 = (6910674, 317716968) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_4 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 177 6910674 317716968 = (8589390, 470004792) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_5 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 151 8589390 470004792 = (9640778, 592589176) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_6 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 125 9640778 592589176 = (10072983, 654016698) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_7 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 99 10072983 654016698 = (10107570, 659770873) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_8 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 73 10107570 659770873 = (10107570, 659770873) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_9 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 47 10107570 659770873 = (10107570, 659770873) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_10 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 26 21 10107570 659770873 = (10107570, 659770873) := by decide +kernel
private theorem commonGeometryArithmetic7045_77_11 : pluckerChunk 189 59 59 28 248 26 30 cML_commonGeometryArithmetic7045_77 rIL_commonGeometryArithmetic7045_77 928 21 0 10107570 659770873 = (10107570, 659770873) := by decide +kernel
theorem commonGeometryArithmetic7045_77 : pluckerUGFast 189 59 59 28 248 26 = (10107570, 659770873) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_77 root_commonGeometryArithmetic7045_77 cm_commonGeometryArithmetic7045_77 rl_commonGeometryArithmetic7045_77
  rw [show 59 + 248 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_0]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_1]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_2]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_3]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_4]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_5]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_6]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_7]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_8]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_9]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_77_10]
  exact commonGeometryArithmetic7045_77_11

private def cML_commonGeometryArithmetic7045_78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_commonGeometryArithmetic7045_78 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893]
private theorem cMF_commonGeometryArithmetic7045_78 : cFastB 59 59 28 248 59 59 = 928 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_78 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_78 : buildCMid 59 59 28 248 (nmin (189 + 1) 59) 0 = cML_commonGeometryArithmetic7045_78 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_78 : buildRInf 18 928 200 1 = rIL_commonGeometryArithmetic7045_78 := by decide +kernel
private theorem commonGeometryArithmetic7045_78_0 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 281 0 0 = (276416, 5758108) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_1 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 255 276416 5758108 = (1887012, 43485531) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_2 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 229 1887012 43485531 = (4905197, 138695176) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_3 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 203 4905197 138695176 = (7427951, 279282428) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_4 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 177 7427951 279282428 = (9323377, 434056216) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_5 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 151 9323377 434056216 = (10591475, 570395484) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_6 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 125 10591475 570395484 = (11233160, 655802044) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_7 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 99 11233160 655802044 = (11357977, 675457936) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_8 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 73 11357977 675457936 = (11358012, 675464446) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_9 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 47 11358012 675464446 = (11358012, 675464446) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_10 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 26 21 11358012 675464446 = (11358012, 675464446) := by decide +kernel
private theorem commonGeometryArithmetic7045_78_11 : pluckerChunk 189 59 59 28 248 18 30 cML_commonGeometryArithmetic7045_78 rIL_commonGeometryArithmetic7045_78 928 21 0 11358012 675464446 = (11358012, 675464446) := by decide +kernel
theorem commonGeometryArithmetic7045_78 : pluckerUGFast 189 59 59 28 248 18 = (11358012, 675464446) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_78 root_commonGeometryArithmetic7045_78 cm_commonGeometryArithmetic7045_78 rl_commonGeometryArithmetic7045_78
  rw [show 59 + 248 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_0]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_1]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_2]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_3]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_4]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_5]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_6]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_7]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_8]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_9]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_78_10]
  exact commonGeometryArithmetic7045_78_11

private theorem commonGeometryArithmetic7045_79_0 : triRankChunk 133 56 56 24 70 113 0 = 434790 := by decide +kernel
private theorem commonGeometryArithmetic7045_79_1 : triRankChunk 133 56 56 24 70 43 434790 = 3627424 := by decide +kernel
private theorem commonGeometryArithmetic7045_79_2 : triRankChunk 133 56 56 24 43 0 3627424 = 4938609 := by decide +kernel
theorem commonGeometryArithmetic7045_79 : triRankFastB 133 182 56 56 24 = 4938609 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 70 + 113 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_79_0]
  rw [show 113 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_79_1]
  exact commonGeometryArithmetic7045_79_2

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_commonGeometryArithmetic7045_80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822, 824]
private def rIL_commonGeometryArithmetic7045_80 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799]
private theorem cMF_commonGeometryArithmetic7045_80 : cFastB 56 56 24 238 56 56 = 825 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_80 : Nat.sqrt 825 = 28 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_80 : buildCMid 56 56 24 238 (nmin (182 + 1) 56) 0 = cML_commonGeometryArithmetic7045_80 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_80 : buildRInf 19 825 200 1 = rIL_commonGeometryArithmetic7045_80 := by decide +kernel
private theorem commonGeometryArithmetic7045_80_0 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 268 0 0 = (262584, 5732796) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_1 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 242 262584 5732796 = (1784549, 42921787) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_2 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 216 1784549 42921787 = (4335830, 131528830) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_3 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 190 4335830 131528830 = (6368523, 253517450) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_4 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 164 6368523 253517450 = (7843516, 380262406) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_5 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 138 7843516 380262406 = (8760809, 482763298) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_6 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 112 8760809 482763298 = (9128547, 533162518) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_7 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 86 9128547 533162518 = (9155899, 537562361) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_8 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 60 9155899 537562361 = (9155899, 537562361) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_9 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 34 9155899 537562361 = (9155899, 537562361) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_10 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 26 8 9155899 537562361 = (9155899, 537562361) := by decide +kernel
private theorem commonGeometryArithmetic7045_80_11 : pluckerChunk 182 56 56 24 238 19 28 cML_commonGeometryArithmetic7045_80 rIL_commonGeometryArithmetic7045_80 825 8 0 9155899 537562361 = (9155899, 537562361) := by decide +kernel
theorem commonGeometryArithmetic7045_80 : pluckerUGFast 182 56 56 24 238 19 = (9155899, 537562361) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_80 root_commonGeometryArithmetic7045_80 cm_commonGeometryArithmetic7045_80 rl_commonGeometryArithmetic7045_80
  rw [show 56 + 238 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_80_10]
  exact commonGeometryArithmetic7045_80_11

private def cML_commonGeometryArithmetic7045_81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822, 824]
private def rIL_commonGeometryArithmetic7045_81 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822]
private theorem cMF_commonGeometryArithmetic7045_81 : cFastB 56 56 24 238 56 56 = 825 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_81 : Nat.sqrt 825 = 28 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_81 : buildCMid 56 56 24 238 (nmin (182 + 1) 56) 0 = cML_commonGeometryArithmetic7045_81 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_81 : buildRInf 24 825 200 1 = rIL_commonGeometryArithmetic7045_81 := by decide +kernel
private theorem commonGeometryArithmetic7045_81_0 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 268 0 0 = (253939, 6813911) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_1 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 242 253939 6813911 = (1720799, 49997527) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_2 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 216 1720799 49997527 = (4158915, 147678411) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_3 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 190 4158915 147678411 = (6073412, 273184675) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_4 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 164 6073412 273184675 = (7430209, 397301083) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_5 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 138 7430209 397301083 = (8229306, 491027214) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_6 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 112 8229306 491027214 = (8491439, 528368806) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_7 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 86 8491439 528368806 = (8498239, 529506678) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_8 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 60 8498239 529506678 = (8498239, 529506678) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_9 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 34 8498239 529506678 = (8498239, 529506678) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_10 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 26 8 8498239 529506678 = (8498239, 529506678) := by decide +kernel
private theorem commonGeometryArithmetic7045_81_11 : pluckerChunk 182 56 56 24 238 24 28 cML_commonGeometryArithmetic7045_81 rIL_commonGeometryArithmetic7045_81 825 8 0 8498239 529506678 = (8498239, 529506678) := by decide +kernel
theorem commonGeometryArithmetic7045_81 : pluckerUGFast 182 56 56 24 238 24 = (8498239, 529506678) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_81 root_commonGeometryArithmetic7045_81 cm_commonGeometryArithmetic7045_81 rl_commonGeometryArithmetic7045_81
  rw [show 56 + 238 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_81_10]
  exact commonGeometryArithmetic7045_81_11

private def cML_commonGeometryArithmetic7045_82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_commonGeometryArithmetic7045_82 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649]
private theorem cMF_commonGeometryArithmetic7045_82 : cFastB 50 50 23 209 50 50 = 672 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_82 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_82 : buildCMid 50 50 23 209 (nmin (159 + 1) 50) 0 = cML_commonGeometryArithmetic7045_82 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_82 : buildRInf 9 672 200 1 = rIL_commonGeometryArithmetic7045_82 := by decide +kernel
private theorem commonGeometryArithmetic7045_82_0 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 233 0 0 = (240107, 2841418) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_1 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 207 240107 2841418 = (1614576, 22753953) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_2 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 181 1614576 22753953 = (3493661, 73839471) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_3 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 155 3493661 73839471 = (4931877, 148821495) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_4 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 129 4931877 148821495 = (5915821, 225452959) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_5 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 103 5915821 225452959 = (6445574, 280120815) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_6 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 77 6445574 280120815 = (6575803, 296646811) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_7 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 51 6575803 296646811 = (6576697, 296781675) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_8 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 26 25 6576697 296781675 = (6576697, 296781675) := by decide +kernel
private theorem commonGeometryArithmetic7045_82_9 : pluckerChunk 159 50 50 23 209 9 25 cML_commonGeometryArithmetic7045_82 rIL_commonGeometryArithmetic7045_82 672 25 0 6576697 296781675 = (6576697, 296781675) := by decide +kernel
theorem commonGeometryArithmetic7045_82 : pluckerUGFast 159 50 50 23 209 9 = (6576697, 296781675) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_82 root_commonGeometryArithmetic7045_82 cm_commonGeometryArithmetic7045_82 rl_commonGeometryArithmetic7045_82
  rw [show 50 + 209 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_82_8]
  exact commonGeometryArithmetic7045_82_9

private theorem commonGeometryArithmetic7045_83_0 : triRankChunk 140 60 60 28 70 121 0 = 519413 := by decide +kernel
private theorem commonGeometryArithmetic7045_83_1 : triRankChunk 140 60 60 28 70 51 519413 = 4200825 := by decide +kernel
private theorem commonGeometryArithmetic7045_83_2 : triRankChunk 140 60 60 28 51 0 4200825 = 6301759 := by decide +kernel
theorem commonGeometryArithmetic7045_83 : triRankFastB 140 190 60 60 28 = 6301759 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 70 + 121 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_83_0]
  rw [show 121 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_83_1]
  exact commonGeometryArithmetic7045_83_2

private def cML_commonGeometryArithmetic7045_84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_commonGeometryArithmetic7045_84 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_commonGeometryArithmetic7045_84 : cFastB 60 60 28 250 60 60 = 957 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_84 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_84 : buildCMid 60 60 28 250 (nmin (190 + 1) 60) 0 = cML_commonGeometryArithmetic7045_84 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_84 : buildRInf 35 957 200 1 = rIL_commonGeometryArithmetic7045_84 := by decide +kernel
private theorem commonGeometryArithmetic7045_84_0 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 284 0 0 = (248752, 9411100) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_1 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 258 248752 9411100 = (1682964, 67409007) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_2 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 232 1682964 67409007 = (4377546, 198377375) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_3 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 206 4377546 198377375 = (6562443, 358001905) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_4 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 180 6562443 358001905 = (8100408, 510264795) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_5 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 154 8100408 510264795 = (8991441, 621525329) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_6 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 128 8991441 621525329 = (9268757, 663182596) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_7 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 102 9268757 663182596 = (9274287, 664155821) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_8 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 76 9274287 664155821 = (9274287, 664155821) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_9 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 50 9274287 664155821 = (9274287, 664155821) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_10 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 26 24 9274287 664155821 = (9274287, 664155821) := by decide +kernel
private theorem commonGeometryArithmetic7045_84_11 : pluckerChunk 190 60 60 28 250 35 30 cML_commonGeometryArithmetic7045_84 rIL_commonGeometryArithmetic7045_84 957 24 0 9274287 664155821 = (9274287, 664155821) := by decide +kernel
theorem commonGeometryArithmetic7045_84 : pluckerUGFast 190 60 60 28 250 35 = (9274287, 664155821) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_84 root_commonGeometryArithmetic7045_84 cm_commonGeometryArithmetic7045_84 rl_commonGeometryArithmetic7045_84
  rw [show 60 + 250 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_0]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_1]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_2]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_3]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_4]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_5]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_6]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_7]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_8]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_9]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_84_10]
  exact commonGeometryArithmetic7045_84_11

private def cML_commonGeometryArithmetic7045_85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_commonGeometryArithmetic7045_85 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952]
private theorem cMF_commonGeometryArithmetic7045_85 : cFastB 60 60 28 250 60 60 = 957 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_85 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_85 : buildCMid 60 60 28 250 (nmin (190 + 1) 60) 0 = cML_commonGeometryArithmetic7045_85 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_85 : buildRInf 13 957 200 1 = rIL_commonGeometryArithmetic7045_85 := by decide +kernel
private theorem commonGeometryArithmetic7045_85_0 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 284 0 0 = (286790, 4540080) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_1 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 258 286790 4540080 = (1963530, 35425473) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_2 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 232 1963530 35425473 = (5210819, 118074349) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_3 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 206 5210819 118074349 = (8014068, 252769935) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_4 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 180 8014068 252769935 = (10171119, 412223515) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_5 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 154 10171119 412223515 = (11681238, 562867463) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_6 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 128 11681238 562867463 = (12544464, 671066274) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_7 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 102 12544464 671066274 = (12814524, 711605069) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_8 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 76 12814524 711605069 = (12824504, 713340364) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_9 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 50 12824504 713340364 = (12824504, 713340364) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_10 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 26 24 12824504 713340364 = (12824504, 713340364) := by decide +kernel
private theorem commonGeometryArithmetic7045_85_11 : pluckerChunk 190 60 60 28 250 13 30 cML_commonGeometryArithmetic7045_85 rIL_commonGeometryArithmetic7045_85 957 24 0 12824504 713340364 = (12824504, 713340364) := by decide +kernel
theorem commonGeometryArithmetic7045_85 : pluckerUGFast 190 60 60 28 250 13 = (12824504, 713340364) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_85 root_commonGeometryArithmetic7045_85 cm_commonGeometryArithmetic7045_85 rl_commonGeometryArithmetic7045_85
  rw [show 60 + 250 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_0]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_1]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_2]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_3]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_4]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_5]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_6]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_7]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_8]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_9]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_85_10]
  exact commonGeometryArithmetic7045_85_11

private theorem commonGeometryArithmetic7045_86_0 : triRankChunk 134 57 57 26 70 114 0 = 463879 := by decide +kernel
private theorem commonGeometryArithmetic7045_86_1 : triRankChunk 134 57 57 26 70 44 463879 = 3811140 := by decide +kernel
private theorem commonGeometryArithmetic7045_86_2 : triRankChunk 134 57 57 26 44 0 3811140 = 5229525 := by decide +kernel
theorem commonGeometryArithmetic7045_86 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_86_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_86_1]
  exact commonGeometryArithmetic7045_86_2

private def cML_commonGeometryArithmetic7045_87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_commonGeometryArithmetic7045_87 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem cMF_commonGeometryArithmetic7045_87 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_87 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_87 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_commonGeometryArithmetic7045_87 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_87 : buildRInf 28 864 200 1 = rIL_commonGeometryArithmetic7045_87 := by decide +kernel
private theorem commonGeometryArithmetic7045_87_0 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 271 0 0 = (248752, 7669836) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_1 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 245 248752 7669836 = (1682964, 55628259) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_2 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 219 1682964 55628259 = (4160483, 163048890) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_3 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 193 4160483 163048890 = (6107129, 296708000) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_4 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 167 6107129 296708000 = (7469711, 425585086) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_5 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 141 7469711 425585086 = (8248229, 519308568) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_6 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 115 8248229 519308568 = (8475898, 552422597) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_7 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 89 8475898 552422597 = (8478730, 552907970) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_8 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 63 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_9 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 37 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_10 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 26 11 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem commonGeometryArithmetic7045_87_11 : pluckerChunk 183 57 57 26 240 28 29 cML_commonGeometryArithmetic7045_87 rIL_commonGeometryArithmetic7045_87 864 11 0 8478730 552907970 = (8478730, 552907970) := by decide +kernel
theorem commonGeometryArithmetic7045_87 : pluckerUGFast 183 57 57 26 240 28 = (8478730, 552907970) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_87 root_commonGeometryArithmetic7045_87 cm_commonGeometryArithmetic7045_87 rl_commonGeometryArithmetic7045_87
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_87_10]
  exact commonGeometryArithmetic7045_87_11

end Koala7000.MiddleBanks

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_commonGeometryArithmetic7045_88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_commonGeometryArithmetic7045_88 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841]
private theorem cMF_commonGeometryArithmetic7045_88 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_88 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_88 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_commonGeometryArithmetic7045_88 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_88 : buildRInf 14 864 200 1 = rIL_commonGeometryArithmetic7045_88 := by decide +kernel
private theorem commonGeometryArithmetic7045_88_0 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 271 0 0 = (272958, 4594302) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_1 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 245 272958 4594302 = (1861506, 35453643) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_2 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 219 1861506 35453643 = (4672311, 114931134) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_3 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 193 4672311 114931134 = (6978756, 236079139) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_4 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 167 6978756 236079139 = (8701152, 371154131) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_5 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 141 8701152 371154131 = (9839484, 489786099) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_6 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 115 9839484 489786099 = (10395537, 561845251) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_7 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 89 10395537 561845251 = (10493596, 576895103) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_8 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 63 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_9 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 37 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_10 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 26 11 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem commonGeometryArithmetic7045_88_11 : pluckerChunk 183 57 57 26 240 14 29 cML_commonGeometryArithmetic7045_88 rIL_commonGeometryArithmetic7045_88 864 11 0 10493596 576895103 = (10493596, 576895103) := by decide +kernel
theorem commonGeometryArithmetic7045_88 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_88 root_commonGeometryArithmetic7045_88 cm_commonGeometryArithmetic7045_88 rl_commonGeometryArithmetic7045_88
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_88_10]
  exact commonGeometryArithmetic7045_88_11

private theorem commonGeometryArithmetic7045_89_0 : triRankChunk 138 58 58 23 70 119 0 = 452072 := by decide +kernel
private theorem commonGeometryArithmetic7045_89_1 : triRankChunk 138 58 58 23 70 49 452072 = 3770340 := by decide +kernel
private theorem commonGeometryArithmetic7045_89_2 : triRankChunk 138 58 58 23 49 0 3770340 = 5571375 := by decide +kernel
theorem commonGeometryArithmetic7045_89 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_89_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_89_1]
  exact commonGeometryArithmetic7045_89_2

private def cML_commonGeometryArithmetic7045_90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_commonGeometryArithmetic7045_90 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_commonGeometryArithmetic7045_90 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_90 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_90 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_commonGeometryArithmetic7045_90 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_90 : buildRInf 23 864 200 1 = rIL_commonGeometryArithmetic7045_90 := by decide +kernel
private theorem commonGeometryArithmetic7045_90_0 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_1 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_2 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_3 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_4 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_5 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_6 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_7 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_8 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_9 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_10 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem commonGeometryArithmetic7045_90_11 : pluckerChunk 188 58 58 23 246 23 29 cML_commonGeometryArithmetic7045_90 rIL_commonGeometryArithmetic7045_90 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
theorem commonGeometryArithmetic7045_90 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_90 root_commonGeometryArithmetic7045_90 cm_commonGeometryArithmetic7045_90 rl_commonGeometryArithmetic7045_90
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_90_10]
  exact commonGeometryArithmetic7045_90_11

private theorem commonGeometryArithmetic7045_91_0 : triRankChunk 127 53 53 22 70 104 0 = 421283 := by decide +kernel
private theorem commonGeometryArithmetic7045_91_1 : triRankChunk 127 53 53 22 70 34 421283 = 3331033 := by decide +kernel
private theorem commonGeometryArithmetic7045_91_2 : triRankChunk 127 53 53 22 34 0 3331033 = 4033122 := by decide +kernel
theorem commonGeometryArithmetic7045_91 : triRankFastB 127 173 53 53 22 = 4033122 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 70 + 104 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_91_0]
  rw [show 104 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, commonGeometryArithmetic7045_91_1]
  exact commonGeometryArithmetic7045_91_2

private def cML_commonGeometryArithmetic7045_92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_commonGeometryArithmetic7045_92 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem cMF_commonGeometryArithmetic7045_92 : cFastB 53 53 22 226 53 53 = 736 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_92 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_92 : buildCMid 53 53 22 226 (nmin (173 + 1) 53) 0 = cML_commonGeometryArithmetic7045_92 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_92 : buildRInf 17 736 200 1 = rIL_commonGeometryArithmetic7045_92 := by decide +kernel
private theorem commonGeometryArithmetic7045_92_0 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 253 0 0 = (250481, 4967822) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_1 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 227 250481 4967822 = (1690990, 37344865) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_2 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 201 1690990 37344865 = (3840865, 112274132) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_3 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 175 3840865 112274132 = (5499145, 212689122) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_4 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 149 5499145 212689122 = (6659889, 313012176) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_5 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 123 6659889 313012176 = (7323097, 387371366) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_6 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 97 7323097 387371366 = (7517120, 413915308) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_7 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 71 7517120 413915308 = (7520110, 414397920) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_8 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 45 7520110 414397920 = (7520110, 414397920) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_9 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 26 19 7520110 414397920 = (7520110, 414397920) := by decide +kernel
private theorem commonGeometryArithmetic7045_92_10 : pluckerChunk 173 53 53 22 226 17 27 cML_commonGeometryArithmetic7045_92 rIL_commonGeometryArithmetic7045_92 736 19 0 7520110 414397920 = (7520110, 414397920) := by decide +kernel
theorem commonGeometryArithmetic7045_92 : pluckerUGFast 173 53 53 22 226 17 = (7520110, 414397920) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_92 root_commonGeometryArithmetic7045_92 cm_commonGeometryArithmetic7045_92 rl_commonGeometryArithmetic7045_92
  rw [show 53 + 226 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_0]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_1]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_2]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_3]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_4]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_5]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_6]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_7]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_8]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_92_9]
  exact commonGeometryArithmetic7045_92_10

private def cML_commonGeometryArithmetic7045_93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_commonGeometryArithmetic7045_93 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_commonGeometryArithmetic7045_93 : cFastB 53 53 22 226 53 53 = 736 := by decide +kernel
private theorem root_commonGeometryArithmetic7045_93 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem cm_commonGeometryArithmetic7045_93 : buildCMid 53 53 22 226 (nmin (173 + 1) 53) 0 = cML_commonGeometryArithmetic7045_93 := by decide +kernel
private theorem rl_commonGeometryArithmetic7045_93 : buildRInf 22 736 200 1 = rIL_commonGeometryArithmetic7045_93 := by decide +kernel
private theorem commonGeometryArithmetic7045_93_0 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 253 0 0 = (241836, 6005712) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_1 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 227 241836 6005712 = (1627395, 44082670) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_2 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 201 1627395 44082670 = (3673002, 126534509) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_3 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 175 3673002 126534509 = (5224188, 229200397) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_4 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 149 5224188 229200397 = (6277838, 326205461) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_5 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 123 6277838 326205461 = (6833991, 391681270) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_6 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 97 6833991 391681270 = (6950040, 408153602) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_7 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 71 6950040 408153602 = (6950053, 408155827) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_8 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 45 6950053 408155827 = (6950053, 408155827) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_9 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 26 19 6950053 408155827 = (6950053, 408155827) := by decide +kernel
private theorem commonGeometryArithmetic7045_93_10 : pluckerChunk 173 53 53 22 226 22 27 cML_commonGeometryArithmetic7045_93 rIL_commonGeometryArithmetic7045_93 736 19 0 6950053 408155827 = (6950053, 408155827) := by decide +kernel
theorem commonGeometryArithmetic7045_93 : pluckerUGFast 173 53 53 22 226 22 = (6950053, 408155827) := by
  apply pluckerUGFast_of_chunk cMF_commonGeometryArithmetic7045_93 root_commonGeometryArithmetic7045_93 cm_commonGeometryArithmetic7045_93 rl_commonGeometryArithmetic7045_93
  rw [show 53 + 226 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_0]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_1]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_2]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_3]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_4]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_5]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_6]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_7]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_8]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, commonGeometryArithmetic7045_93_9]
  exact commonGeometryArithmetic7045_93_10

end Koala7000.MiddleBanks

end BundlePiece11
