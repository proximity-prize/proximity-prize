import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_0_0 : triRankChunk 216 96 96 45 70 225 0 = 847895 := by decide +kernel
private theorem w20GeometryArithmetic7045_0_1 : triRankChunk 216 96 96 45 70 155 847895 = 6887778 := by decide +kernel
private theorem w20GeometryArithmetic7045_0_2 : triRankChunk 216 96 96 45 70 85 6887778 = 23033518 := by decide +kernel
private theorem w20GeometryArithmetic7045_0_3 : triRankChunk 216 96 96 45 70 15 23033518 = 36686323 := by decide +kernel
private theorem w20GeometryArithmetic7045_0_4 : triRankChunk 216 96 96 45 15 0 36686323 = 36826063 := by decide +kernel
theorem w20GeometryArithmetic7045_0 : triRankFastB 216 294 96 96 45 = 36826063 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 70 + 225 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_0_0]
  rw [show 225 = 70 + 155 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_0_1]
  rw [show 155 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_0_2]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_0_3]
  exact w20GeometryArithmetic7045_0_4

private def cML_w20GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1402, 1446, 1489, 1531, 1572, 1612, 1651, 1689, 1726, 1762, 1797, 1831, 1864, 1896, 1927, 1957, 1986, 2014, 2041, 2067, 2092, 2116, 2139, 2161, 2182, 2202, 2221, 2239, 2256, 2272, 2287, 2301, 2314, 2326, 2337, 2347, 2356, 2364, 2371, 2377, 2382, 2386, 2389, 2391]
private def rIL_w20GeometryArithmetic7045_1 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343]
private theorem cMF_w20GeometryArithmetic7045_1 : cFastB 96 96 45 390 96 96 = 2392 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_1 : Nat.sqrt 2392 = 48 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_1 : buildCMid 96 96 45 390 (nmin (294 + 1) 96) 0 = cML_w20GeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_1 : buildRInf 2 2392 200 1 = rIL_w20GeometryArithmetic7045_1 := by decide +kernel
private theorem w20GeometryArithmetic7045_1_0 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 460 0 0 = (485625, 2342535) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_1 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 434 485625 2342535 = (3430125, 24048303) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_2 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 408 3430125 24048303 = (10760269, 99303511) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_3 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 382 10760269 99303511 = (23652782, 275064617) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_4 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 356 23652782 275064617 = (37568632, 601729931) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_5 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 330 37568632 601729931 = (50397312, 1121663620) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_6 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 304 50397312 1121663620 = (61792955, 1841862999) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_7 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 278 61792955 1841862999 = (71592340, 2711032376) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_8 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 252 71592340 2711032376 = (79774748, 3648329880) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_9 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 226 79774748 3648329880 = (86340164, 4569673784) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_10 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 200 86340164 4569673784 = (91288588, 5390980504) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_11 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 174 91288588 5390980504 = (94626144, 6029427748) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_12 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 148 94626144 6029427748 = (96465306, 6427107128) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_13 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 122 96465306 6427107128 = (97139889, 6589946211) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_14 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 96 97139889 6589946211 = (97211334, 6608990760) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_15 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 70 97211334 6608990760 = (97211334, 6608990760) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_16 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 44 97211334 6608990760 = (97211334, 6608990760) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_17 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 26 18 97211334 6608990760 = (97211334, 6608990760) := by decide +kernel
private theorem w20GeometryArithmetic7045_1_18 : pluckerChunk 294 96 96 45 390 2 48 cML_w20GeometryArithmetic7045_1 rIL_w20GeometryArithmetic7045_1 2392 18 0 97211334 6608990760 = (97211334, 6608990760) := by decide +kernel
theorem w20GeometryArithmetic7045_1 : pluckerUGFast 294 96 96 45 390 2 = (97211334, 6608990760) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_1 root_w20GeometryArithmetic7045_1 cm_w20GeometryArithmetic7045_1 rl_w20GeometryArithmetic7045_1
  rw [show 96 + 390 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_0]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_1]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_2]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_3]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_4]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_5]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_6]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_7]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_8]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_9]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_10]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_11]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_12]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_13]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_14]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_15]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_16]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_1_17]
  exact w20GeometryArithmetic7045_1_18

private theorem w20GeometryArithmetic7045_2_0 : triRankChunk 322 143 143 67 70 369 0 = 1288406 := by decide +kernel
private theorem w20GeometryArithmetic7045_2_1 : triRankChunk 322 143 143 67 70 299 1288406 = 9961752 := by decide +kernel
private theorem w20GeometryArithmetic7045_2_2 : triRankChunk 322 143 143 67 70 229 9961752 = 34240453 := by decide +kernel
private theorem w20GeometryArithmetic7045_2_3 : triRankChunk 322 143 143 67 70 159 34240453 = 81435734 := by decide +kernel
private theorem w20GeometryArithmetic7045_2_4 : triRankChunk 322 143 143 67 70 89 81435734 = 148098484 := by decide +kernel
private theorem w20GeometryArithmetic7045_2_5 : triRankChunk 322 143 143 67 70 19 148098484 = 178278893 := by decide +kernel
private theorem w20GeometryArithmetic7045_2_6 : triRankChunk 322 143 143 67 19 0 178278893 = 178689198 := by decide +kernel
theorem w20GeometryArithmetic7045_2 : triRankFastB 322 438 143 143 67 = 178689198 := by
  apply triRankFastB_of_chunk
  rw [show 438 + 1 = 70 + 369 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_2_0]
  rw [show 369 = 70 + 299 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_2_1]
  rw [show 299 = 70 + 229 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_2_2]
  rw [show 229 = 70 + 159 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_2_3]
  rw [show 159 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_2_4]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_2_5]
  exact w20GeometryArithmetic7045_2_6

private def cML_w20GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3025, 3091, 3156, 3220, 3283, 3345, 3406, 3466, 3525, 3583, 3640, 3696, 3751, 3805, 3858, 3910, 3961, 4011, 4060, 4108, 4155, 4201, 4246, 4290, 4333, 4375, 4416, 4456, 4495, 4533, 4570, 4606, 4641, 4675, 4708, 4740, 4771, 4801, 4830, 4858, 4885, 4911, 4936, 4960, 4983, 5005, 5026, 5046, 5065, 5083, 5100, 5116, 5131, 5145, 5158, 5170, 5181, 5191, 5200, 5208, 5215, 5221, 5226, 5230, 5233, 5235]
private def rIL_w20GeometryArithmetic7045_3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206, 4272, 4338, 4405, 4472, 4540, 4608, 4677, 4746, 4816, 4886, 4957, 5028, 5100, 5172]
private theorem cMF_w20GeometryArithmetic7045_3 : cFastB 143 143 67 581 143 143 = 5236 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_3 : Nat.sqrt 5236 = 72 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_3 : buildCMid 143 143 67 581 (nmin (438 + 1) 143) 0 = cML_w20GeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_3 : buildRInf 7 5236 200 1 = rIL_w20GeometryArithmetic7045_3 := by decide +kernel
private theorem w20GeometryArithmetic7045_3_0 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 698 0 0 = (725956, 7129212) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_1 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 672 725956 7129212 = (5202792, 62417139) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_2 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 646 5202792 62417139 = (16578809, 235336005) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_3 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 620 16578809 235336005 = (37583413, 616780981) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_4 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 594 37583413 616780981 = (70527116, 1314999278) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_5 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 568 70527116 1314999278 = (115278374, 2449452051) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_6 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 542 115278374 2449452051 = (160287634, 4127765298) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_7 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 516 160287634 4127765298 = (202932344, 6443070435) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_8 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 490 202932344 6443070435 = (242651254, 9439122913) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_9 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 464 242651254 9439122913 = (279050196, 13063770977) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_10 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 438 279050196 13063770977 = (311942466, 17182889305) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_11 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 412 311942466 17182889305 = (341295270, 21619588975) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_12 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 386 341295270 21619588975 = (367108538, 26189827037) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_13 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 360 367108538 26189827037 = (389382270, 30709547619) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_14 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 334 389382270 30709547619 = (408116466, 34994694849) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_15 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 308 408116466 34994694849 = (423311126, 38861212855) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_16 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 282 423311126 38861212855 = (434967160, 42125314215) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_17 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 256 434967160 42125314215 = (443167508, 44629514033) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_18 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 230 443167508 44629514033 = (448247440, 46309576517) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_19 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 204 448247440 46309576517 = (450778176, 47212366102) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_20 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 178 450778176 47212366102 = (451559424, 47512717292) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_21 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 152 451559424 47512717292 = (451606640, 47532212427) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_22 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 126 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_23 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 100 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_24 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 74 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_25 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 48 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_26 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 26 22 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem w20GeometryArithmetic7045_3_27 : pluckerChunk 438 143 143 67 581 7 72 cML_w20GeometryArithmetic7045_3 rIL_w20GeometryArithmetic7045_3 5236 22 0 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
theorem w20GeometryArithmetic7045_3 : pluckerUGFast 438 143 143 67 581 7 = (451606640, 47532212427) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_3 root_w20GeometryArithmetic7045_3 cm_w20GeometryArithmetic7045_3 rl_w20GeometryArithmetic7045_3
  rw [show 143 + 581 = 26 + 698 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_0]
  rw [show 698 = 26 + 672 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_1]
  rw [show 672 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_2]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_3]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_4]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_5]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_6]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_7]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_8]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_9]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_10]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_11]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_12]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_13]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_14]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_15]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_16]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_17]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_18]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_19]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_20]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_21]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_22]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_23]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_24]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_25]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_3_26]
  exact w20GeometryArithmetic7045_3_27

private theorem w20GeometryArithmetic7045_4_0 : triRankChunk 366 162 162 78 70 428 0 = 1513523 := by decide +kernel
private theorem w20GeometryArithmetic7045_4_1 : triRankChunk 366 162 162 78 70 358 1513523 = 11331027 := by decide +kernel
private theorem w20GeometryArithmetic7045_4_2 : triRankChunk 366 162 162 78 70 288 11331027 = 38738712 := by decide +kernel
private theorem w20GeometryArithmetic7045_4_3 : triRankChunk 366 162 162 78 70 218 38738712 = 92830150 := by decide +kernel
private theorem w20GeometryArithmetic7045_4_4 : triRankChunk 366 162 162 78 70 148 92830150 = 178964845 := by decide +kernel
private theorem w20GeometryArithmetic7045_4_5 : triRankChunk 366 162 162 78 70 78 178964845 = 270902460 := by decide +kernel
private theorem w20GeometryArithmetic7045_4_6 : triRankChunk 366 162 162 78 70 8 270902460 = 296184990 := by decide +kernel
private theorem w20GeometryArithmetic7045_4_7 : triRankChunk 366 162 162 78 8 0 296184990 = 296228280 := by decide +kernel
theorem w20GeometryArithmetic7045_4 : triRankFastB 366 497 162 162 78 = 296228280 := by
  apply triRankFastB_of_chunk
  rw [show 497 + 1 = 70 + 428 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_4_0]
  rw [show 428 = 70 + 358 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_4_1]
  rw [show 358 = 70 + 288 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_4_2]
  rw [show 288 = 70 + 218 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_4_3]
  rw [show 218 = 70 + 148 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_4_4]
  rw [show 148 = 70 + 78 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_4_5]
  rw [show 78 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_4_6]
  exact w20GeometryArithmetic7045_4_7

private def cML_w20GeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_w20GeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671]
private theorem cMF_w20GeometryArithmetic7045_5 : cFastB 162 162 78 659 162 162 = 6715 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_5 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_5 : buildCMid 162 162 78 659 (nmin (497 + 1) 162) 0 = cML_w20GeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_5 : buildRInf 9 6715 200 1 = rIL_w20GeometryArithmetic7045_5 := by decide +kernel
private theorem w20GeometryArithmetic7045_5_0 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 795 0 0 = (824509, 9745406) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_1 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 769 824509 9745406 = (5929713, 82977558) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_2 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 743 5929713 82977558 = (18964829, 306986350) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_3 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 717 18964829 306986350 = (43160179, 793988124) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_4 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 691 43160179 793988124 = (81327191, 1677054708) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_5 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 665 81327191 1677054708 = (135858398, 3106043361) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_6 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 639 135858398 3106043361 = (202638180, 5235373068) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_7 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 613 202638180 5235373068 = (267550365, 8196313939) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_8 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 587 267550365 8196313939 = (329315439, 12104702153) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_9 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 561 329315439 12104702153 = (387297532, 17010766328) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_10 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 535 387297532 17010766328 = (441048179, 22848893556) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_11 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 509 441048179 22848893556 = (490326103, 29457827856) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_12 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 483 490326103 29457827856 = (535065980, 36618071804) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_13 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 457 535065980 36618071804 = (575266517, 44093861736) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_14 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 431 575266517 44093861736 = (610927714, 51649151972) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_15 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 405 610927714 51649151972 = (642049571, 59047896832) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_16 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 379 642049571 59047896832 = (668632088, 66054050636) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_17 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 353 668632088 66054050636 = (690675265, 72431567704) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_18 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 327 690675265 72431567704 = (708179183, 77944429086) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_19 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 301 708179183 77944429086 = (721198509, 82376004519) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_20 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 275 721198509 82376004519 = (730045737, 85611882083) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_21 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 249 730045737 85611882083 = (735283294, 87662274097) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_22 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 223 735283294 87662274097 = (737702100, 88674362374) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_23 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 197 737702100 88674362374 = (738321563, 88951558191) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_24 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 171 738321563 88951558191 = (738337383, 88959119148) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_25 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 145 738337383 88959119148 = (738337383, 88959119148) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_26 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 119 738337383 88959119148 = (738337383, 88959119148) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_27 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 93 738337383 88959119148 = (738337383, 88959119148) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_28 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 67 738337383 88959119148 = (738337383, 88959119148) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_29 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 41 738337383 88959119148 = (738337383, 88959119148) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_30 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 26 15 738337383 88959119148 = (738337383, 88959119148) := by decide +kernel
private theorem w20GeometryArithmetic7045_5_31 : pluckerChunk 497 162 162 78 659 9 81 cML_w20GeometryArithmetic7045_5 rIL_w20GeometryArithmetic7045_5 6715 15 0 738337383 88959119148 = (738337383, 88959119148) := by decide +kernel
theorem w20GeometryArithmetic7045_5 : pluckerUGFast 497 162 162 78 659 9 = (738337383, 88959119148) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_5 root_w20GeometryArithmetic7045_5 cm_w20GeometryArithmetic7045_5 rl_w20GeometryArithmetic7045_5
  rw [show 162 + 659 = 26 + 795 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_0]
  rw [show 795 = 26 + 769 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_1]
  rw [show 769 = 26 + 743 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_2]
  rw [show 743 = 26 + 717 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_3]
  rw [show 717 = 26 + 691 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_4]
  rw [show 691 = 26 + 665 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_5]
  rw [show 665 = 26 + 639 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_6]
  rw [show 639 = 26 + 613 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_7]
  rw [show 613 = 26 + 587 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_8]
  rw [show 587 = 26 + 561 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_9]
  rw [show 561 = 26 + 535 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_10]
  rw [show 535 = 26 + 509 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_11]
  rw [show 509 = 26 + 483 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_12]
  rw [show 483 = 26 + 457 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_13]
  rw [show 457 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_14]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_15]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_16]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_17]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_18]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_19]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_20]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_21]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_22]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_23]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_24]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_25]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_26]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_27]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_28]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_29]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_5_30]
  exact w20GeometryArithmetic7045_5_31

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_6_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem w20GeometryArithmetic7045_6_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem w20GeometryArithmetic7045_6_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem w20GeometryArithmetic7045_6_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem w20GeometryArithmetic7045_6_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem w20GeometryArithmetic7045_6_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem w20GeometryArithmetic7045_6_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem w20GeometryArithmetic7045_6_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
theorem w20GeometryArithmetic7045_6 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_6_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_6_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_6_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_6_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_6_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_6_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_6_6]
  exact w20GeometryArithmetic7045_6_7

private def cML_w20GeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_w20GeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671]
private theorem cMF_w20GeometryArithmetic7045_7 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_7 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_7 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_w20GeometryArithmetic7045_7 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_7 : buildRInf 9 6715 200 1 = rIL_w20GeometryArithmetic7045_7 := by decide +kernel
private theorem w20GeometryArithmetic7045_7_0 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 796 0 0 = (826238, 9765832) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_1 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 770 826238 9765832 = (5942466, 83155713) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_2 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 744 5942466 83155713 = (19006689, 307661661) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_3 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 718 19006689 307661661 = (43258017, 795778305) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_4 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 692 43258017 795778305 = (81516666, 1680931922) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_5 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 666 81516666 1680931922 = (136183957, 3113410383) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_6 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 640 136183957 3113410383 = (203136670, 5248139448) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_7 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 614 203136670 5248139448 = (268223445, 8216972164) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_8 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 588 268223445 8216972164 = (330163109, 12136399334) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_9 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 562 330163109 12136399334 = (388319792, 17057285446) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_10 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 536 388319792 17057285446 = (442245029, 22914466057) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_11 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 510 442245029 22914466057 = (491697543, 29546926463) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_12 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 484 491697543 29546926463 = (536612010, 36735234564) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_13 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 458 536612010 36735234564 = (576987137, 44243627989) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_14 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 432 576987137 44243627989 = (612822924, 51836061058) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_15 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 406 612822924 51836061058 = (644119371, 59276488091) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_16 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 380 644119371 59276488091 = (670876478, 66328863408) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_17 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 354 670876478 66328863408 = (693094245, 72757141329) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_18 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 328 693094245 72757141329 = (710772711, 78325289044) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_19 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 302 710772711 78325289044 = (723960624, 82814576247) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_20 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 276 723960624 82814576247 = (732959380, 86106066851) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_21 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 250 732959380 86106066851 = (738322608, 88205632103) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_22 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 224 738322608 88205632103 = (740832440, 89255621315) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_23 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 198 740832440 89255621315 = (741499496, 89554023538) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_24 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 172 741499496 89554023538 = (741520240, 89563929811) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_25 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 146 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_26 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 120 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_27 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 94 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_28 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 68 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_29 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 42 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_30 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 26 16 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w20GeometryArithmetic7045_7_31 : pluckerChunk 498 162 162 78 660 9 81 cML_w20GeometryArithmetic7045_7 rIL_w20GeometryArithmetic7045_7 6715 16 0 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
theorem w20GeometryArithmetic7045_7 : pluckerUGFast 498 162 162 78 660 9 = (741520240, 89563929811) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_7 root_w20GeometryArithmetic7045_7 cm_w20GeometryArithmetic7045_7 rl_w20GeometryArithmetic7045_7
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_7_30]
  exact w20GeometryArithmetic7045_7_31

private theorem w20GeometryArithmetic7045_8_0 : triRankChunk 367 162 162 78 70 430 0 = 1456922 := by decide +kernel
private theorem w20GeometryArithmetic7045_8_1 : triRankChunk 367 162 162 78 70 360 1456922 = 11091061 := by decide +kernel
private theorem w20GeometryArithmetic7045_8_2 : triRankChunk 367 162 162 78 70 290 11091061 = 38181449 := by decide +kernel
private theorem w20GeometryArithmetic7045_8_3 : triRankChunk 367 162 162 78 70 220 38181449 = 91837920 := by decide +kernel
private theorem w20GeometryArithmetic7045_8_4 : triRankChunk 367 162 162 78 70 150 91837920 = 177545063 := by decide +kernel
private theorem w20GeometryArithmetic7045_8_5 : triRankChunk 367 162 162 78 70 80 177545063 = 270896533 := by decide +kernel
private theorem w20GeometryArithmetic7045_8_6 : triRankChunk 367 162 162 78 70 10 270896533 = 298071330 := by decide +kernel
private theorem w20GeometryArithmetic7045_8_7 : triRankChunk 367 162 162 78 10 0 298071330 = 298150585 := by decide +kernel
theorem w20GeometryArithmetic7045_8 : triRankFastB 367 499 162 162 78 = 298150585 := by
  apply triRankFastB_of_chunk
  rw [show 499 + 1 = 70 + 430 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_8_0]
  rw [show 430 = 70 + 360 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_8_1]
  rw [show 360 = 70 + 290 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_8_2]
  rw [show 290 = 70 + 220 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_8_3]
  rw [show 220 = 70 + 150 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_8_4]
  rw [show 150 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_8_5]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_8_6]
  exact w20GeometryArithmetic7045_8_7

private def cML_w20GeometryArithmetic7045_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_w20GeometryArithmetic7045_9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812, 4882, 4952, 5023, 5094, 5166, 5238, 5311, 5384, 5458, 5532, 5607, 5682, 5758, 5834, 5911, 5988, 6066, 6144, 6223, 6302, 6382, 6462, 6543, 6624, 6706]
private theorem cMF_w20GeometryArithmetic7045_9 : cFastB 162 162 78 661 162 162 = 6715 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_9 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_9 : buildCMid 162 162 78 661 (nmin (499 + 1) 162) 0 = cML_w20GeometryArithmetic7045_9 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_9 : buildRInf 3 6715 200 1 = rIL_w20GeometryArithmetic7045_9 := by decide +kernel
private theorem w20GeometryArithmetic7045_9_0 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 797 0 0 = (838341, 4878768) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_1 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 771 838341 4878768 = (6031737, 48212376) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_2 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 745 6031737 48212376 = (19299709, 196590584) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_3 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 719 19299709 196590584 = (43942883, 544652274) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_4 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 693 43942883 544652274 = (82842991, 1211014474) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_5 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 667 82842991 1211014474 = (138462870, 2334202317) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_6 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 641 138462870 2334202317 = (206724428, 4063431084) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_7 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 615 206724428 4063431084 = (273493845, 6538195555) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_8 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 589 273493845 6538195555 = (337536575, 9890044185) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_9 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 563 337536575 9890044185 = (398185806, 14219216552) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_10 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 537 398185806 14219216552 = (454850661, 19539145169) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_11 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 511 454850661 19539145169 = (507153258, 25746293926) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_12 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 485 507153258 25746293926 = (554936212, 32649473386) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_13 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 459 554936212 32649473386 = (598179841, 40017357832) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_14 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 433 598179841 40017357832 = (636884130, 47613904686) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_15 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 407 636884130 47613904686 = (671049079, 55203068268) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_16 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 381 671049079 55203068268 = (700674688, 62548802898) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_17 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 355 700674688 62548802898 = (725760957, 69415062896) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_18 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 329 725760957 69415062896 = (746307886, 75565802582) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_19 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 303 746307886 75565802582 = (762328896, 80769539415) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_20 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 277 762328896 80769539415 = (773979769, 84848085451) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_21 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 251 773979769 84848085451 = (781647143, 87726170840) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_22 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 225 781647143 87726170840 = (785946178, 89451130050) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_23 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 199 785946178 89451130050 = (787720522, 90211778796) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_24 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 173 787720522 90211778796 = (788042311, 90359114259) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_25 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 147 788042311 90359114259 = (788042692, 90359301752) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_26 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 121 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_27 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 95 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_28 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 69 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_29 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 43 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_30 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 26 17 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem w20GeometryArithmetic7045_9_31 : pluckerChunk 499 162 162 78 661 3 81 cML_w20GeometryArithmetic7045_9 rIL_w20GeometryArithmetic7045_9 6715 17 0 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
theorem w20GeometryArithmetic7045_9 : pluckerUGFast 499 162 162 78 661 3 = (788042692, 90359301752) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_9 root_w20GeometryArithmetic7045_9 cm_w20GeometryArithmetic7045_9 rl_w20GeometryArithmetic7045_9
  rw [show 162 + 661 = 26 + 797 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_0]
  rw [show 797 = 26 + 771 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_1]
  rw [show 771 = 26 + 745 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_2]
  rw [show 745 = 26 + 719 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_3]
  rw [show 719 = 26 + 693 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_4]
  rw [show 693 = 26 + 667 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_5]
  rw [show 667 = 26 + 641 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_6]
  rw [show 641 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_7]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_8]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_9]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_10]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_11]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_12]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_13]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_14]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_15]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_16]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_17]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_18]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_19]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_20]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_21]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_22]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_23]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_24]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_25]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_26]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_27]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_28]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_29]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_9_30]
  exact w20GeometryArithmetic7045_9_31

private theorem w20GeometryArithmetic7045_10_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
theorem w20GeometryArithmetic7045_10 : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact w20GeometryArithmetic7045_10_0

private def cML_w20GeometryArithmetic7045_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w20GeometryArithmetic7045_11 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_w20GeometryArithmetic7045_11 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_11 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_11 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w20GeometryArithmetic7045_11 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_11 : buildRInf 2 108 200 1 = rIL_w20GeometryArithmetic7045_11 := by decide +kernel
private theorem w20GeometryArithmetic7045_11_0 : pluckerChunk 64 19 19 8 83 2 10 cML_w20GeometryArithmetic7045_11 rIL_w20GeometryArithmetic7045_11 108 26 76 0 0 = (75291, 421759) := by decide +kernel
private theorem w20GeometryArithmetic7045_11_1 : pluckerChunk 64 19 19 8 83 2 10 cML_w20GeometryArithmetic7045_11 rIL_w20GeometryArithmetic7045_11 108 26 50 75291 421759 = (168717, 2343129) := by decide +kernel
private theorem w20GeometryArithmetic7045_11_2 : pluckerChunk 64 19 19 8 83 2 10 cML_w20GeometryArithmetic7045_11 rIL_w20GeometryArithmetic7045_11 108 26 24 168717 2343129 = (191962, 3331926) := by decide +kernel
private theorem w20GeometryArithmetic7045_11_3 : pluckerChunk 64 19 19 8 83 2 10 cML_w20GeometryArithmetic7045_11 rIL_w20GeometryArithmetic7045_11 108 24 0 191962 3331926 = (191962, 3331926) := by decide +kernel
theorem w20GeometryArithmetic7045_11 : pluckerUGFast 64 19 19 8 83 2 = (191962, 3331926) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_11 root_w20GeometryArithmetic7045_11 cm_w20GeometryArithmetic7045_11 rl_w20GeometryArithmetic7045_11
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_11_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_11_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_11_2]
  exact w20GeometryArithmetic7045_11_3

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_12_0 : triRankChunk 144 63 63 28 70 127 0 = 548888 := by decide +kernel
private theorem w20GeometryArithmetic7045_12_1 : triRankChunk 144 63 63 28 70 57 548888 = 4450085 := by decide +kernel
private theorem w20GeometryArithmetic7045_12_2 : triRankChunk 144 63 63 28 57 0 4450085 = 7216615 := by decide +kernel
theorem w20GeometryArithmetic7045_12 : triRankFastB 144 196 63 63 28 = 7216615 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_12_0]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_12_1]
  exact w20GeometryArithmetic7045_12_2

private def cML_w20GeometryArithmetic7045_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_w20GeometryArithmetic7045_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_w20GeometryArithmetic7045_13 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_13 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_13 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_w20GeometryArithmetic7045_13 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_13 : buildRInf 42 1044 200 1 = rIL_w20GeometryArithmetic7045_13 := by decide +kernel
private theorem w20GeometryArithmetic7045_13_0 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 296 0 0 = (247023, 11074881) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_1 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 270 247023 11074881 = (1670211, 78590751) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_2 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 244 1670211 78590751 = (4509396, 232448874) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_3 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 218 4509396 232448874 = (6894532, 417442046) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_4 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 192 6894532 417442046 = (8573924, 591312314) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_5 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 166 8573924 591312314 = (9547573, 717360341) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_6 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 140 9547573 717360341 = (9853892, 764854151) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_7 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 114 9853892 764854151 = (9860917, 766125833) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_8 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 88 9860917 766125833 = (9860917, 766125833) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_9 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 62 9860917 766125833 = (9860917, 766125833) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_10 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 36 9860917 766125833 = (9860917, 766125833) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_11 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 26 10 9860917 766125833 = (9860917, 766125833) := by decide +kernel
private theorem w20GeometryArithmetic7045_13_12 : pluckerChunk 196 63 63 28 259 42 32 cML_w20GeometryArithmetic7045_13 rIL_w20GeometryArithmetic7045_13 1044 10 0 9860917 766125833 = (9860917, 766125833) := by decide +kernel
theorem w20GeometryArithmetic7045_13 : pluckerUGFast 196 63 63 28 259 42 = (9860917, 766125833) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_13 root_w20GeometryArithmetic7045_13 cm_w20GeometryArithmetic7045_13 rl_w20GeometryArithmetic7045_13
  rw [show 63 + 259 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_13_11]
  exact w20GeometryArithmetic7045_13_12

private def cML_w20GeometryArithmetic7045_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_w20GeometryArithmetic7045_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014]
private theorem cMF_w20GeometryArithmetic7045_14 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_14 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_14 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_w20GeometryArithmetic7045_14 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_14 : buildRInf 8 1044 200 1 = rIL_w20GeometryArithmetic7045_14 := by decide +kernel
private theorem w20GeometryArithmetic7045_14_0 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 296 0 0 = (305809, 3311797) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_1 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 270 305809 3311797 = (2103813, 27427245) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_2 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 244 2103813 27427245 = (5840239, 97171398) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_3 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 218 5840239 97171398 = (9311268, 226788512) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_4 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 192 9311268 226788512 = (12092930, 400684052) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_5 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 166 12092930 400684052 = (14168848, 584076040) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_6 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 140 14168848 584076040 = (15539022, 740265788) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_7 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 114 15539022 740265788 = (16212737, 833950849) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_8 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 88 16212737 833950849 = (16359728, 857915244) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_9 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 62 16359728 857915244 = (16360357, 858033845) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_10 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 36 16360357 858033845 = (16360357, 858033845) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_11 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 26 10 16360357 858033845 = (16360357, 858033845) := by decide +kernel
private theorem w20GeometryArithmetic7045_14_12 : pluckerChunk 196 63 63 28 259 8 32 cML_w20GeometryArithmetic7045_14 rIL_w20GeometryArithmetic7045_14 1044 10 0 16360357 858033845 = (16360357, 858033845) := by decide +kernel
theorem w20GeometryArithmetic7045_14 : pluckerUGFast 196 63 63 28 259 8 = (16360357, 858033845) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_14 root_w20GeometryArithmetic7045_14 cm_w20GeometryArithmetic7045_14 rl_w20GeometryArithmetic7045_14
  rw [show 63 + 259 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_14_11]
  exact w20GeometryArithmetic7045_14_12

private theorem w20GeometryArithmetic7045_15_0 : triRankChunk 136 59 59 28 70 116 0 = 516801 := by decide +kernel
private theorem w20GeometryArithmetic7045_15_1 : triRankChunk 136 59 59 28 70 46 516801 = 4119538 := by decide +kernel
private theorem w20GeometryArithmetic7045_15_2 : triRankChunk 136 59 59 28 46 0 4119538 = 5743219 := by decide +kernel
theorem w20GeometryArithmetic7045_15 : triRankFastB 136 185 59 59 28 = 5743219 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_15_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_15_1]
  exact w20GeometryArithmetic7045_15_2

private def cML_w20GeometryArithmetic7045_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w20GeometryArithmetic7045_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_w20GeometryArithmetic7045_16 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_16 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_16 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_w20GeometryArithmetic7045_16 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_16 : buildRInf 36 928 200 1 = rIL_w20GeometryArithmetic7045_16 := by decide +kernel
private theorem w20GeometryArithmetic7045_16_0 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 277 0 0 = (238378, 9257198) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_1 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 251 238378 9257198 = (1606446, 65957055) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_2 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 225 1606446 65957055 = (4097453, 190853716) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_3 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 199 4097453 190853716 = (6062559, 338026638) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_4 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 173 6062559 338026638 = (7400337, 472897712) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_5 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 147 7400337 472897712 = (8110937, 562862514) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_6 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 121 8110937 562862514 = (8268029, 586643943) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_7 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 95 8268029 586643943 = (8268108, 586658242) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_8 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 69 8268108 586658242 = (8268108, 586658242) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_9 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 43 8268108 586658242 = (8268108, 586658242) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_10 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 26 17 8268108 586658242 = (8268108, 586658242) := by decide +kernel
private theorem w20GeometryArithmetic7045_16_11 : pluckerChunk 185 59 59 28 244 36 30 cML_w20GeometryArithmetic7045_16 rIL_w20GeometryArithmetic7045_16 928 17 0 8268108 586658242 = (8268108, 586658242) := by decide +kernel
theorem w20GeometryArithmetic7045_16 : pluckerUGFast 185 59 59 28 244 36 = (8268108, 586658242) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_16 root_w20GeometryArithmetic7045_16 cm_w20GeometryArithmetic7045_16 rl_w20GeometryArithmetic7045_16
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_16_10]
  exact w20GeometryArithmetic7045_16_11

private def cML_w20GeometryArithmetic7045_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w20GeometryArithmetic7045_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922]
private theorem cMF_w20GeometryArithmetic7045_17 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_17 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_17 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_w20GeometryArithmetic7045_17 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_17 : buildRInf 12 928 200 1 = rIL_w20GeometryArithmetic7045_17 := by decide +kernel
private theorem w20GeometryArithmetic7045_17_0 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 277 0 0 = (279874, 4150838) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_1 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 251 279874 4150838 = (1912518, 32596287) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_2 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 225 1912518 32596287 = (4995803, 109009765) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_3 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 199 4995803 109009765 = (7616978, 233602389) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_4 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 173 7616978 233602389 = (9611568, 379976617) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_5 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 147 9611568 379976617 = (10978830, 515582165) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_6 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 121 10978830 515582165 = (11719174, 607851964) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_7 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 95 11719174 607851964 = (11914533, 636972102) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_8 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 69 11914533 636972102 = (11917525, 637490964) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_9 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 43 11917525 637490964 = (11917525, 637490964) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_10 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 26 17 11917525 637490964 = (11917525, 637490964) := by decide +kernel
private theorem w20GeometryArithmetic7045_17_11 : pluckerChunk 185 59 59 28 244 12 30 cML_w20GeometryArithmetic7045_17 rIL_w20GeometryArithmetic7045_17 928 17 0 11917525 637490964 = (11917525, 637490964) := by decide +kernel
theorem w20GeometryArithmetic7045_17 : pluckerUGFast 185 59 59 28 244 12 = (11917525, 637490964) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_17 root_w20GeometryArithmetic7045_17 cm_w20GeometryArithmetic7045_17 rl_w20GeometryArithmetic7045_17
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_17_10]
  exact w20GeometryArithmetic7045_17_11

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_18_0 : triRankChunk 140 59 59 27 70 122 0 = 470758 := by decide +kernel
private theorem w20GeometryArithmetic7045_18_1 : triRankChunk 140 59 59 27 70 52 470758 = 3968573 := by decide +kernel
private theorem w20GeometryArithmetic7045_18_2 : triRankChunk 140 59 59 27 52 0 3968573 = 6121675 := by decide +kernel
theorem w20GeometryArithmetic7045_18 : triRankFastB 140 191 59 59 27 = 6121675 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_18_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_18_1]
  exact w20GeometryArithmetic7045_18_2

private def cML_w20GeometryArithmetic7045_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w20GeometryArithmetic7045_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916]
private theorem cMF_w20GeometryArithmetic7045_19 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_19 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_19 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_w20GeometryArithmetic7045_19 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_19 : buildRInf 32 924 200 1 = rIL_w20GeometryArithmetic7045_19 := by decide +kernel
private theorem w20GeometryArithmetic7045_19_0 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 283 0 0 = (255668, 8905616) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_1 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 257 255668 8905616 = (1733976, 64246011) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_2 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 231 1733976 64246011 = (4447855, 189568793) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_3 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 205 4447855 189568793 = (6643581, 345385363) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_4 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 179 6643581 345385363 = (8214683, 497638061) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_5 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 153 8214683 497638061 = (9161161, 613846433) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_6 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 127 9161161 613846433 = (9500505, 664146735) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_7 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 101 9500505 664146735 = (9514679, 666599279) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_8 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 75 9514679 666599279 = (9514679, 666599279) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_9 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 49 9514679 666599279 = (9514679, 666599279) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_10 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 26 23 9514679 666599279 = (9514679, 666599279) := by decide +kernel
private theorem w20GeometryArithmetic7045_19_11 : pluckerChunk 191 59 59 27 250 32 30 cML_w20GeometryArithmetic7045_19 rIL_w20GeometryArithmetic7045_19 924 23 0 9514679 666599279 = (9514679, 666599279) := by decide +kernel
theorem w20GeometryArithmetic7045_19 : pluckerUGFast 191 59 59 27 250 32 = (9514679, 666599279) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_19 root_w20GeometryArithmetic7045_19 cm_w20GeometryArithmetic7045_19 rl_w20GeometryArithmetic7045_19
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_19_10]
  exact w20GeometryArithmetic7045_19_11

private def cML_w20GeometryArithmetic7045_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_w20GeometryArithmetic7045_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910]
private theorem cMF_w20GeometryArithmetic7045_20 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_20 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_20 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_w20GeometryArithmetic7045_20 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_20 : buildRInf 17 924 200 1 = rIL_w20GeometryArithmetic7045_20 := by decide +kernel
private theorem w20GeometryArithmetic7045_20_0 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 283 0 0 = (281603, 5584466) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_1 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 257 281603 5584466 = (1925271, 42439056) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_2 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 231 1925271 42439056 = (5004011, 136310920) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_3 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 205 5004011 136310920 = (7592332, 277480223) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_4 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 179 7592332 277480223 = (9556034, 435500397) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_5 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 153 9556034 435500397 = (10895112, 577891451) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_6 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 127 10895112 577891451 = (11609822, 672205945) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_7 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 101 11609822 672205945 = (11779857, 698834301) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_8 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 75 11779857 698834301 = (11780796, 699005777) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_9 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 49 11780796 699005777 = (11780796, 699005777) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_10 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 26 23 11780796 699005777 = (11780796, 699005777) := by decide +kernel
private theorem w20GeometryArithmetic7045_20_11 : pluckerChunk 191 59 59 27 250 17 30 cML_w20GeometryArithmetic7045_20 rIL_w20GeometryArithmetic7045_20 924 23 0 11780796 699005777 = (11780796, 699005777) := by decide +kernel
theorem w20GeometryArithmetic7045_20 : pluckerUGFast 191 59 59 27 250 17 = (11780796, 699005777) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_20 root_w20GeometryArithmetic7045_20 cm_w20GeometryArithmetic7045_20 rl_w20GeometryArithmetic7045_20
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_20_10]
  exact w20GeometryArithmetic7045_20_11

private theorem w20GeometryArithmetic7045_21_0 : triRankChunk 132 56 56 26 70 111 0 = 461597 := by decide +kernel
private theorem w20GeometryArithmetic7045_21_1 : triRankChunk 132 56 56 26 70 41 461597 = 3736883 := by decide +kernel
private theorem w20GeometryArithmetic7045_21_2 : triRankChunk 132 56 56 26 41 0 3736883 = 4921590 := by decide +kernel
theorem w20GeometryArithmetic7045_21 : triRankFastB 132 180 56 56 26 = 4921590 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_21_0]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_21_1]
  exact w20GeometryArithmetic7045_21_2

private def cML_w20GeometryArithmetic7045_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_w20GeometryArithmetic7045_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807]
private theorem cMF_w20GeometryArithmetic7045_22 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_22 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_22 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_w20GeometryArithmetic7045_22 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_22 : buildRInf 28 837 200 1 = rIL_w20GeometryArithmetic7045_22 := by decide +kernel
private theorem w20GeometryArithmetic7045_22_0 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 266 0 0 = (243565, 7510005) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_1 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 240 243565 7510005 = (1644705, 54366873) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_2 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 214 1644705 54366873 = (3988726, 157475354) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_3 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 188 3988726 157475354 = (5801329, 283450918) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_4 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 162 5801329 283450918 = (7048120, 402401490) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_5 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 136 7048120 402401490 = (7729115, 484905719) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_6 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 110 7729115 484905719 = (7894891, 509082282) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_7 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 84 7894891 509082282 = (7895250, 509144602) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_8 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 58 7895250 509144602 = (7895250, 509144602) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_9 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 32 7895250 509144602 = (7895250, 509144602) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_10 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 26 6 7895250 509144602 = (7895250, 509144602) := by decide +kernel
private theorem w20GeometryArithmetic7045_22_11 : pluckerChunk 180 56 56 26 236 28 28 cML_w20GeometryArithmetic7045_22 rIL_w20GeometryArithmetic7045_22 837 6 0 7895250 509144602 = (7895250, 509144602) := by decide +kernel
theorem w20GeometryArithmetic7045_22 : pluckerUGFast 180 56 56 26 236 28 = (7895250, 509144602) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_22 root_w20GeometryArithmetic7045_22 cm_w20GeometryArithmetic7045_22 rl_w20GeometryArithmetic7045_22
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_22_10]
  exact w20GeometryArithmetic7045_22_11

private def cML_w20GeometryArithmetic7045_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_w20GeometryArithmetic7045_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem cMF_w20GeometryArithmetic7045_23 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_23 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_23 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_w20GeometryArithmetic7045_23 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_23 : buildRInf 19 837 200 1 = rIL_w20GeometryArithmetic7045_23 := by decide +kernel
private theorem w20GeometryArithmetic7045_23_0 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 266 0 0 = (259126, 5657364) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_1 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 240 259126 5657364 = (1759482, 42315693) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_2 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 214 1759482 42315693 = (4306573, 130305511) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_3 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 188 4306573 130305511 = (6329308, 251279611) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_4 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 162 6329308 251279611 = (7786231, 376155583) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_5 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 136 7786231 376155583 = (8677342, 475511203) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_6 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 110 8677342 475511203 = (9014796, 521635068) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_7 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 84 9014796 521635068 = (9034852, 524854449) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_8 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 58 9034852 524854449 = (9034852, 524854449) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_9 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 32 9034852 524854449 = (9034852, 524854449) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_10 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 26 6 9034852 524854449 = (9034852, 524854449) := by decide +kernel
private theorem w20GeometryArithmetic7045_23_11 : pluckerChunk 180 56 56 26 236 19 28 cML_w20GeometryArithmetic7045_23 rIL_w20GeometryArithmetic7045_23 837 6 0 9034852 524854449 = (9034852, 524854449) := by decide +kernel
theorem w20GeometryArithmetic7045_23 : pluckerUGFast 180 56 56 26 236 19 = (9034852, 524854449) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_23 root_w20GeometryArithmetic7045_23 cm_w20GeometryArithmetic7045_23 rl_w20GeometryArithmetic7045_23
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_23_10]
  exact w20GeometryArithmetic7045_23_11

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_24_0 : triRankChunk 138 58 58 23 70 119 0 = 452072 := by decide +kernel
private theorem w20GeometryArithmetic7045_24_1 : triRankChunk 138 58 58 23 70 49 452072 = 3770340 := by decide +kernel
private theorem w20GeometryArithmetic7045_24_2 : triRankChunk 138 58 58 23 49 0 3770340 = 5571375 := by decide +kernel
theorem w20GeometryArithmetic7045_24 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_24_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_24_1]
  exact w20GeometryArithmetic7045_24_2

private def cML_w20GeometryArithmetic7045_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w20GeometryArithmetic7045_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_w20GeometryArithmetic7045_25 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_25 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_25 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_w20GeometryArithmetic7045_25 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_25 : buildRInf 25 864 200 1 = rIL_w20GeometryArithmetic7045_25 := by decide +kernel
private theorem w20GeometryArithmetic7045_25_0 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 278 0 0 = (262584, 7308300) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_1 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 252 262584 7308300 = (1783088, 53602003) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_2 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 226 1783088 53602003 = (4424292, 159415978) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_3 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 200 4424292 159415978 = (6552860, 298031260) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_4 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 174 6552860 298031260 = (8097364, 438696174) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_5 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 148 8097364 438696174 = (9057804, 551039392) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_6 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 122 9057804 551039392 = (9442325, 605851457) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_7 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 96 9442325 605851457 = (9468951, 610295285) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_8 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 70 9468951 610295285 = (9468951, 610295285) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_9 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 44 9468951 610295285 = (9468951, 610295285) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_10 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 26 18 9468951 610295285 = (9468951, 610295285) := by decide +kernel
private theorem w20GeometryArithmetic7045_25_11 : pluckerChunk 188 58 58 23 246 25 29 cML_w20GeometryArithmetic7045_25 rIL_w20GeometryArithmetic7045_25 864 18 0 9468951 610295285 = (9468951, 610295285) := by decide +kernel
theorem w20GeometryArithmetic7045_25 : pluckerUGFast 188 58 58 23 246 25 = (9468951, 610295285) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_25 root_w20GeometryArithmetic7045_25 cm_w20GeometryArithmetic7045_25 rl_w20GeometryArithmetic7045_25
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_25_10]
  exact w20GeometryArithmetic7045_25_11

private def cML_w20GeometryArithmetic7045_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_w20GeometryArithmetic7045_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_w20GeometryArithmetic7045_26 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_26 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_26 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_w20GeometryArithmetic7045_26 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_26 : buildRInf 23 864 200 1 = rIL_w20GeometryArithmetic7045_26 := by decide +kernel
private theorem w20GeometryArithmetic7045_26_0 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_1 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_2 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_3 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_4 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_5 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_6 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_7 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_8 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_9 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_10 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem w20GeometryArithmetic7045_26_11 : pluckerChunk 188 58 58 23 246 23 29 cML_w20GeometryArithmetic7045_26 rIL_w20GeometryArithmetic7045_26 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
theorem w20GeometryArithmetic7045_26 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_26 root_w20GeometryArithmetic7045_26 cm_w20GeometryArithmetic7045_26 rl_w20GeometryArithmetic7045_26
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_26_10]
  exact w20GeometryArithmetic7045_26_11

private theorem w20GeometryArithmetic7045_27_0 : triRankChunk 118 49 49 19 70 92 0 = 380994 := by decide +kernel
private theorem w20GeometryArithmetic7045_27_1 : triRankChunk 118 49 49 19 70 22 380994 = 2735946 := by decide +kernel
private theorem w20GeometryArithmetic7045_27_2 : triRankChunk 118 49 49 19 22 0 2735946 = 2942511 := by decide +kernel
theorem w20GeometryArithmetic7045_27 : triRankFastB 118 161 49 49 19 = 2942511 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_27_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_27_1]
  exact w20GeometryArithmetic7045_27_2

private def cML_w20GeometryArithmetic7045_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_w20GeometryArithmetic7045_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem cMF_w20GeometryArithmetic7045_28 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_28 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_28 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_w20GeometryArithmetic7045_28 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_28 : buildRInf 20 620 200 1 = rIL_w20GeometryArithmetic7045_28 := by decide +kernel
private theorem w20GeometryArithmetic7045_28_0 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 233 0 0 = (224546, 5127590) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_1 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 207 224546 5127590 = (1472252, 37290428) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_2 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 181 1472252 37290428 = (3009069, 101700762) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_3 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 155 3009069 101700762 = (4126809, 177498042) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_4 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 129 4126809 177498042 = (4825429, 242891682) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_5 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 103 4825429 242891682 = (5108093, 276471408) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_6 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 77 5108093 276471408 = (5125824, 278992539) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_7 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 51 5125824 278992539 = (5125824, 278992539) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_8 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 26 25 5125824 278992539 = (5125824, 278992539) := by decide +kernel
private theorem w20GeometryArithmetic7045_28_9 : pluckerChunk 161 49 49 19 210 20 24 cML_w20GeometryArithmetic7045_28 rIL_w20GeometryArithmetic7045_28 620 25 0 5125824 278992539 = (5125824, 278992539) := by decide +kernel
theorem w20GeometryArithmetic7045_28 : pluckerUGFast 161 49 49 19 210 20 = (5125824, 278992539) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_28 root_w20GeometryArithmetic7045_28 cm_w20GeometryArithmetic7045_28 rl_w20GeometryArithmetic7045_28
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_28_8]
  exact w20GeometryArithmetic7045_28_9

private def cML_w20GeometryArithmetic7045_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_w20GeometryArithmetic7045_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_w20GeometryArithmetic7045_29 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_29 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_29 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_w20GeometryArithmetic7045_29 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_29 : buildRInf 19 620 200 1 = rIL_w20GeometryArithmetic7045_29 := by decide +kernel
private theorem w20GeometryArithmetic7045_29_0 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 233 0 0 = (226275, 4940760) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_1 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 207 226275 4940760 = (1484770, 36118526) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_2 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 181 1484770 36118526 = (3038821, 99587506) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_3 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 155 3038821 99587506 = (4173851, 175337596) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_4 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 129 4173851 175337596 = (4889761, 241583126) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_5 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 103 4889761 241583126 = (5188952, 276818451) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_6 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 77 5188952 276818451 = (5211001, 279928887) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_7 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 51 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_8 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 26 25 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem w20GeometryArithmetic7045_29_9 : pluckerChunk 161 49 49 19 210 19 24 cML_w20GeometryArithmetic7045_29 rIL_w20GeometryArithmetic7045_29 620 25 0 5211001 279928887 = (5211001, 279928887) := by decide +kernel
theorem w20GeometryArithmetic7045_29 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_29 root_w20GeometryArithmetic7045_29 cm_w20GeometryArithmetic7045_29 rl_w20GeometryArithmetic7045_29
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_29_8]
  exact w20GeometryArithmetic7045_29_9

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_30_0 : triRankChunk 109 45 45 18 70 80 0 = 352560 := by decide +kernel
private theorem w20GeometryArithmetic7045_30_1 : triRankChunk 109 45 45 18 70 10 352560 = 2138544 := by decide +kernel
private theorem w20GeometryArithmetic7045_30_2 : triRankChunk 109 45 45 18 10 0 2138544 = 2161039 := by decide +kernel
theorem w20GeometryArithmetic7045_30 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_30_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_30_1]
  exact w20GeometryArithmetic7045_30_2

private def cML_w20GeometryArithmetic7045_31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w20GeometryArithmetic7045_31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem cMF_w20GeometryArithmetic7045_31 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_31 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_31 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w20GeometryArithmetic7045_31 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_31 : buildRInf 14 532 200 1 = rIL_w20GeometryArithmetic7045_31 := by decide +kernel
private theorem w20GeometryArithmetic7045_31_0 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 213 0 0 = (214172, 3605888) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_1 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 187 214172 3605888 = (1347809, 26742800) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_2 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 161 1347809 26742800 = (2571577, 74046748) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_3 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 135 2571577 74046748 = (3435869, 129778632) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_4 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 109 3435869 129778632 = (3940529, 175250188) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_5 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 83 3940529 175250188 = (4097642, 193228494) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_6 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 57 4097642 193228494 = (4100214, 193583388) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_7 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 31 4100214 193583388 = (4100214, 193583388) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_8 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 26 5 4100214 193583388 = (4100214, 193583388) := by decide +kernel
private theorem w20GeometryArithmetic7045_31_9 : pluckerChunk 149 45 45 18 194 14 23 cML_w20GeometryArithmetic7045_31 rIL_w20GeometryArithmetic7045_31 532 5 0 4100214 193583388 = (4100214, 193583388) := by decide +kernel
theorem w20GeometryArithmetic7045_31 : pluckerUGFast 149 45 45 18 194 14 = (4100214, 193583388) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_31 root_w20GeometryArithmetic7045_31 cm_w20GeometryArithmetic7045_31 rl_w20GeometryArithmetic7045_31
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_31_8]
  exact w20GeometryArithmetic7045_31_9

private def cML_w20GeometryArithmetic7045_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w20GeometryArithmetic7045_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w20GeometryArithmetic7045_32 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_32 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_32 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w20GeometryArithmetic7045_32 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_32 : buildRInf 18 532 200 1 = rIL_w20GeometryArithmetic7045_32 := by decide +kernel
private theorem w20GeometryArithmetic7045_32_0 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 213 0 0 = (207256, 4318628) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_1 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 187 207256 4318628 = (1298832, 31047040) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_2 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 161 1298832 31047040 = (2460017, 81204676) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_3 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 135 2460017 81204676 = (3261571, 136540398) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_4 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 109 3261571 136540398 = (3703493, 178353395) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_5 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 83 3703493 178353395 = (3810127, 190983224) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_6 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 57 3810127 190983224 = (3810222, 190996991) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_7 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 31 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_8 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 26 5 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w20GeometryArithmetic7045_32_9 : pluckerChunk 149 45 45 18 194 18 23 cML_w20GeometryArithmetic7045_32 rIL_w20GeometryArithmetic7045_32 532 5 0 3810222 190996991 = (3810222, 190996991) := by decide +kernel
theorem w20GeometryArithmetic7045_32 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_32 root_w20GeometryArithmetic7045_32 cm_w20GeometryArithmetic7045_32 rl_w20GeometryArithmetic7045_32
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_32_8]
  exact w20GeometryArithmetic7045_32_9

private theorem w20GeometryArithmetic7045_33_0 : triRankChunk 98 40 40 14 70 65 0 = 302309 := by decide +kernel
private theorem w20GeometryArithmetic7045_33_1 : triRankChunk 98 40 40 14 65 0 302309 = 1339040 := by decide +kernel
theorem w20GeometryArithmetic7045_33 : triRankFastB 98 134 40 40 14 = 1339040 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_33_0]
  exact w20GeometryArithmetic7045_33_1

private def cML_w20GeometryArithmetic7045_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_w20GeometryArithmetic7045_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403]
private theorem cMF_w20GeometryArithmetic7045_34 : cFastB 40 40 14 174 40 40 = 405 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_34 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_34 : buildCMid 40 40 14 174 (nmin (134 + 1) 40) 0 = cML_w20GeometryArithmetic7045_34 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_34 : buildRInf 13 405 200 1 = rIL_w20GeometryArithmetic7045_34 := by decide +kernel
private theorem w20GeometryArithmetic7045_34_0 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 188 0 0 = (189966, 3008928) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_1 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 162 189966 3008928 = (1043598, 21085452) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_2 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 136 1043598 21085452 = (1801407, 53332706) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_3 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 110 1801407 53332706 = (2285436, 86383048) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_4 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 84 2285436 86383048 = (2496095, 106039621) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_5 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 58 2496095 106039621 = (2512688, 107958122) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_6 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 32 2512688 107958122 = (2512688, 107958122) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_7 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 26 6 2512688 107958122 = (2512688, 107958122) := by decide +kernel
private theorem w20GeometryArithmetic7045_34_8 : pluckerChunk 134 40 40 14 174 13 20 cML_w20GeometryArithmetic7045_34 rIL_w20GeometryArithmetic7045_34 405 6 0 2512688 107958122 = (2512688, 107958122) := by decide +kernel
theorem w20GeometryArithmetic7045_34 : pluckerUGFast 134 40 40 14 174 13 = (2512688, 107958122) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_34 root_w20GeometryArithmetic7045_34 cm_w20GeometryArithmetic7045_34 rl_w20GeometryArithmetic7045_34
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_34_7]
  exact w20GeometryArithmetic7045_34_8

private def cML_w20GeometryArithmetic7045_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_w20GeometryArithmetic7045_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_w20GeometryArithmetic7045_35 : cFastB 40 40 14 174 40 40 = 405 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_35 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_35 : buildCMid 40 40 14 174 (nmin (134 + 1) 40) 0 = cML_w20GeometryArithmetic7045_35 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_35 : buildRInf 14 405 200 1 = rIL_w20GeometryArithmetic7045_35 := by decide +kernel
private theorem w20GeometryArithmetic7045_35_0 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 188 0 0 = (188237, 3169823) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_1 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 162 188237 3169823 = (1032470, 21930454) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_2 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 136 1032470 21930454 = (1778267, 54519478) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_3 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 110 1778267 54519478 = (2250284, 87286966) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_4 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 84 2250284 87286966 = (2449146, 106057646) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_5 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 58 2449146 106057646 = (2462270, 107590015) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_6 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 32 2462270 107590015 = (2462270, 107590015) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_7 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 26 6 2462270 107590015 = (2462270, 107590015) := by decide +kernel
private theorem w20GeometryArithmetic7045_35_8 : pluckerChunk 134 40 40 14 174 14 20 cML_w20GeometryArithmetic7045_35 rIL_w20GeometryArithmetic7045_35 405 6 0 2462270 107590015 = (2462270, 107590015) := by decide +kernel
theorem w20GeometryArithmetic7045_35 : pluckerUGFast 134 40 40 14 174 14 = (2462270, 107590015) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_35 root_w20GeometryArithmetic7045_35 cm_w20GeometryArithmetic7045_35 rl_w20GeometryArithmetic7045_35
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_35_7]
  exact w20GeometryArithmetic7045_35_8

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_36_0 : triRankChunk 91 37 37 13 70 56 0 = 276460 := by decide +kernel
private theorem w20GeometryArithmetic7045_36_1 : triRankChunk 91 37 37 13 56 0 276460 = 1000436 := by decide +kernel
theorem w20GeometryArithmetic7045_36 : triRankFastB 91 125 37 37 13 = 1000436 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_36_0]
  exact w20GeometryArithmetic7045_36_1

private def cML_w20GeometryArithmetic7045_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w20GeometryArithmetic7045_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem cMF_w20GeometryArithmetic7045_37 : cFastB 37 37 13 162 37 37 = 350 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_37 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_37 : buildCMid 37 37 13 162 (nmin (125 + 1) 37) 0 = cML_w20GeometryArithmetic7045_37 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_37 : buildRInf 12 350 200 1 = rIL_w20GeometryArithmetic7045_37 := by decide +kernel
private theorem w20GeometryArithmetic7045_37_0 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 26 173 0 0 = (176134, 2614058) := by decide +kernel
private theorem w20GeometryArithmetic7045_37_1 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 26 147 176134 2614058 = (887500, 17780512) := by decide +kernel
private theorem w20GeometryArithmetic7045_37_2 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 26 121 887500 17780512 = (1459474, 42973693) := by decide +kernel
private theorem w20GeometryArithmetic7045_37_3 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 26 95 1459474 42973693 = (1794848, 66323422) := by decide +kernel
private theorem w20GeometryArithmetic7045_37_4 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 26 69 1794848 66323422 = (1898827, 76055010) := by decide +kernel
private theorem w20GeometryArithmetic7045_37_5 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 26 43 1898827 76055010 = (1899811, 76169858) := by decide +kernel
private theorem w20GeometryArithmetic7045_37_6 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 26 17 1899811 76169858 = (1899811, 76169858) := by decide +kernel
private theorem w20GeometryArithmetic7045_37_7 : pluckerChunk 125 37 37 13 162 12 18 cML_w20GeometryArithmetic7045_37 rIL_w20GeometryArithmetic7045_37 350 17 0 1899811 76169858 = (1899811, 76169858) := by decide +kernel
theorem w20GeometryArithmetic7045_37 : pluckerUGFast 125 37 37 13 162 12 = (1899811, 76169858) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_37 root_w20GeometryArithmetic7045_37 cm_w20GeometryArithmetic7045_37 rl_w20GeometryArithmetic7045_37
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_37_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_37_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_37_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_37_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_37_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_37_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_37_6]
  exact w20GeometryArithmetic7045_37_7

private def cML_w20GeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w20GeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w20GeometryArithmetic7045_38 : cFastB 37 37 13 162 37 37 = 350 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_38 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_38 : buildCMid 37 37 13 162 (nmin (125 + 1) 37) 0 = cML_w20GeometryArithmetic7045_38 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_38 : buildRInf 13 350 200 1 = rIL_w20GeometryArithmetic7045_38 := by decide +kernel
private theorem w20GeometryArithmetic7045_38_0 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 26 173 0 0 = (174405, 2762850) := by decide +kernel
private theorem w20GeometryArithmetic7045_38_1 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 26 147 174405 2762850 = (877031, 18489524) := by decide +kernel
private theorem w20GeometryArithmetic7045_38_2 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 26 121 877031 18489524 = (1438527, 43868085) := by decide +kernel
private theorem w20GeometryArithmetic7045_38_3 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 26 95 1438527 43868085 = (1763423, 66858338) := by decide +kernel
private theorem w20GeometryArithmetic7045_38_4 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 26 69 1763423 66858338 = (1858265, 75827794) := by decide +kernel
private theorem w20GeometryArithmetic7045_38_5 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 26 43 1858265 75827794 = (1858734, 75883285) := by decide +kernel
private theorem w20GeometryArithmetic7045_38_6 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 26 17 1858734 75883285 = (1858734, 75883285) := by decide +kernel
private theorem w20GeometryArithmetic7045_38_7 : pluckerChunk 125 37 37 13 162 13 18 cML_w20GeometryArithmetic7045_38 rIL_w20GeometryArithmetic7045_38 350 17 0 1858734 75883285 = (1858734, 75883285) := by decide +kernel
theorem w20GeometryArithmetic7045_38 : pluckerUGFast 125 37 37 13 162 13 = (1858734, 75883285) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_38 root_w20GeometryArithmetic7045_38 cm_w20GeometryArithmetic7045_38 rl_w20GeometryArithmetic7045_38
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_38_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_38_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_38_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_38_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_38_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_38_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_38_6]
  exact w20GeometryArithmetic7045_38_7

private theorem w20GeometryArithmetic7045_39_0 : triRankChunk 83 34 34 13 70 44 0 = 281859 := by decide +kernel
private theorem w20GeometryArithmetic7045_39_1 : triRankChunk 83 34 34 13 44 0 281859 = 731308 := by decide +kernel
theorem w20GeometryArithmetic7045_39 : triRankFastB 83 113 34 34 13 = 731308 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_39_0]
  exact w20GeometryArithmetic7045_39_1

private def cML_w20GeometryArithmetic7045_40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w20GeometryArithmetic7045_40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292]
private theorem cMF_w20GeometryArithmetic7045_40 : cFastB 34 34 13 147 34 34 = 308 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_40 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_40 : buildCMid 34 34 13 147 (nmin (113 + 1) 34) 0 = cML_w20GeometryArithmetic7045_40 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_40 : buildRInf 8 308 200 1 = rIL_w20GeometryArithmetic7045_40 := by decide +kernel
private theorem w20GeometryArithmetic7045_40_0 : pluckerChunk 113 34 34 13 147 8 17 cML_w20GeometryArithmetic7045_40 rIL_w20GeometryArithmetic7045_40 308 26 155 0 0 = (162302, 1759946) := by decide +kernel
private theorem w20GeometryArithmetic7045_40_1 : pluckerChunk 113 34 34 13 147 8 17 cML_w20GeometryArithmetic7045_40 rIL_w20GeometryArithmetic7045_40 308 26 129 162302 1759946 = (756584, 12501631) := by decide +kernel
private theorem w20GeometryArithmetic7045_40_2 : pluckerChunk 113 34 34 13 147 8 17 cML_w20GeometryArithmetic7045_40 rIL_w20GeometryArithmetic7045_40 308 26 103 756584 12501631 = (1195256, 30659849) := by decide +kernel
private theorem w20GeometryArithmetic7045_40_3 : pluckerChunk 113 34 34 13 147 8 17 cML_w20GeometryArithmetic7045_40 rIL_w20GeometryArithmetic7045_40 308 26 77 1195256 30659849 = (1425720, 46019427) := by decide +kernel
private theorem w20GeometryArithmetic7045_40_4 : pluckerChunk 113 34 34 13 147 8 17 cML_w20GeometryArithmetic7045_40 rIL_w20GeometryArithmetic7045_40 308 26 51 1425720 46019427 = (1469326, 49896268) := by decide +kernel
private theorem w20GeometryArithmetic7045_40_5 : pluckerChunk 113 34 34 13 147 8 17 cML_w20GeometryArithmetic7045_40 rIL_w20GeometryArithmetic7045_40 308 26 25 1469326 49896268 = (1469326, 49896268) := by decide +kernel
private theorem w20GeometryArithmetic7045_40_6 : pluckerChunk 113 34 34 13 147 8 17 cML_w20GeometryArithmetic7045_40 rIL_w20GeometryArithmetic7045_40 308 25 0 1469326 49896268 = (1469326, 49896268) := by decide +kernel
theorem w20GeometryArithmetic7045_40 : pluckerUGFast 113 34 34 13 147 8 = (1469326, 49896268) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_40 root_w20GeometryArithmetic7045_40 cm_w20GeometryArithmetic7045_40 rl_w20GeometryArithmetic7045_40
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_40_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_40_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_40_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_40_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_40_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_40_5]
  exact w20GeometryArithmetic7045_40_6

private def cML_w20GeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w20GeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_w20GeometryArithmetic7045_41 : cFastB 34 34 13 147 34 34 = 308 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_41 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_41 : buildCMid 34 34 13 147 (nmin (113 + 1) 34) 0 = cML_w20GeometryArithmetic7045_41 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_41 : buildRInf 13 308 200 1 = rIL_w20GeometryArithmetic7045_41 := by decide +kernel
private theorem w20GeometryArithmetic7045_41_0 : pluckerChunk 113 34 34 13 147 13 17 cML_w20GeometryArithmetic7045_41 rIL_w20GeometryArithmetic7045_41 308 26 155 0 0 = (153657, 2434746) := by decide +kernel
private theorem w20GeometryArithmetic7045_41_1 : pluckerChunk 113 34 34 13 147 13 17 cML_w20GeometryArithmetic7045_41 rIL_w20GeometryArithmetic7045_41 308 26 129 153657 2434746 = (706062, 15468542) := by decide +kernel
private theorem w20GeometryArithmetic7045_41_2 : pluckerChunk 113 34 34 13 147 13 17 cML_w20GeometryArithmetic7045_41 rIL_w20GeometryArithmetic7045_41 308 26 103 706062 15468542 = (1096062, 33979710) := by decide +kernel
private theorem w20GeometryArithmetic7045_41_3 : pluckerChunk 113 34 34 13 147 13 17 cML_w20GeometryArithmetic7045_41 rIL_w20GeometryArithmetic7045_41 308 26 77 1096062 33979710 = (1277870, 47162423) := by decide +kernel
private theorem w20GeometryArithmetic7045_41_4 : pluckerChunk 113 34 34 13 147 13 17 cML_w20GeometryArithmetic7045_41 rIL_w20GeometryArithmetic7045_41 308 26 51 1277870 47162423 = (1296173, 48885145) := by decide +kernel
private theorem w20GeometryArithmetic7045_41_5 : pluckerChunk 113 34 34 13 147 13 17 cML_w20GeometryArithmetic7045_41 rIL_w20GeometryArithmetic7045_41 308 26 25 1296173 48885145 = (1296173, 48885145) := by decide +kernel
private theorem w20GeometryArithmetic7045_41_6 : pluckerChunk 113 34 34 13 147 13 17 cML_w20GeometryArithmetic7045_41 rIL_w20GeometryArithmetic7045_41 308 25 0 1296173 48885145 = (1296173, 48885145) := by decide +kernel
theorem w20GeometryArithmetic7045_41 : pluckerUGFast 113 34 34 13 147 13 = (1296173, 48885145) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_41 root_w20GeometryArithmetic7045_41 cm_w20GeometryArithmetic7045_41 rl_w20GeometryArithmetic7045_41
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_41_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_41_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_41_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_41_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_41_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_41_5]
  exact w20GeometryArithmetic7045_41_6

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_42_0 : triRankChunk 82 34 34 15 70 43 0 = 292630 := by decide +kernel
private theorem w20GeometryArithmetic7045_42_1 : triRankChunk 82 34 34 15 43 0 292630 = 738150 := by decide +kernel
theorem w20GeometryArithmetic7045_42 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_42_0]
  exact w20GeometryArithmetic7045_42_1

private def cML_w20GeometryArithmetic7045_43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_w20GeometryArithmetic7045_43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312]
private theorem cMF_w20GeometryArithmetic7045_43 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_43 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_43 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_w20GeometryArithmetic7045_43 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_43 : buildRInf 8 320 200 1 = rIL_w20GeometryArithmetic7045_43 := by decide +kernel
private theorem w20GeometryArithmetic7045_43_0 : pluckerChunk 112 34 34 15 146 8 17 cML_w20GeometryArithmetic7045_43 rIL_w20GeometryArithmetic7045_43 320 26 154 0 0 = (160573, 1741249) := by decide +kernel
private theorem w20GeometryArithmetic7045_43_1 : pluckerChunk 112 34 34 15 146 8 17 cML_w20GeometryArithmetic7045_43 rIL_w20GeometryArithmetic7045_43 320 26 128 160573 1741249 = (768424, 12576705) := by decide +kernel
private theorem w20GeometryArithmetic7045_43_2 : pluckerChunk 112 34 34 15 146 8 17 cML_w20GeometryArithmetic7045_43 rIL_w20GeometryArithmetic7045_43 320 26 102 768424 12576705 = (1218796, 31039877) := by decide +kernel
private theorem w20GeometryArithmetic7045_43_3 : pluckerChunk 112 34 34 15 146 8 17 cML_w20GeometryArithmetic7045_43 rIL_w20GeometryArithmetic7045_43 320 26 76 1218796 31039877 = (1452848, 46531352) := by decide +kernel
private theorem w20GeometryArithmetic7045_43_4 : pluckerChunk 112 34 34 15 146 8 17 cML_w20GeometryArithmetic7045_43 rIL_w20GeometryArithmetic7045_43 320 26 50 1452848 46531352 = (1495252, 50273984) := by decide +kernel
private theorem w20GeometryArithmetic7045_43_5 : pluckerChunk 112 34 34 15 146 8 17 cML_w20GeometryArithmetic7045_43 rIL_w20GeometryArithmetic7045_43 320 26 24 1495252 50273984 = (1495252, 50273984) := by decide +kernel
private theorem w20GeometryArithmetic7045_43_6 : pluckerChunk 112 34 34 15 146 8 17 cML_w20GeometryArithmetic7045_43 rIL_w20GeometryArithmetic7045_43 320 24 0 1495252 50273984 = (1495252, 50273984) := by decide +kernel
theorem w20GeometryArithmetic7045_43 : pluckerUGFast 112 34 34 15 146 8 = (1495252, 50273984) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_43 root_w20GeometryArithmetic7045_43 cm_w20GeometryArithmetic7045_43 rl_w20GeometryArithmetic7045_43
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_43_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_43_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_43_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_43_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_43_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_43_5]
  exact w20GeometryArithmetic7045_43_6

private def cML_w20GeometryArithmetic7045_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_w20GeometryArithmetic7045_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_w20GeometryArithmetic7045_44 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_44 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_44 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_w20GeometryArithmetic7045_44 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_44 : buildRInf 15 320 200 1 = rIL_w20GeometryArithmetic7045_44 := by decide +kernel
private theorem w20GeometryArithmetic7045_44_0 : pluckerChunk 112 34 34 15 146 15 17 cML_w20GeometryArithmetic7045_44 rIL_w20GeometryArithmetic7045_44 320 26 154 0 0 = (148470, 2649660) := by decide +kernel
private theorem w20GeometryArithmetic7045_44_1 : pluckerChunk 112 34 34 15 146 15 17 cML_w20GeometryArithmetic7045_44 rIL_w20GeometryArithmetic7045_44 320 26 128 148470 2649660 = (696600, 16601437) := by decide +kernel
private theorem w20GeometryArithmetic7045_44_2 : pluckerChunk 112 34 34 15 146 15 17 cML_w20GeometryArithmetic7045_44 rIL_w20GeometryArithmetic7045_44 320 26 102 696600 16601437 = (1077994, 35386775) := by decide +kernel
private theorem w20GeometryArithmetic7045_44_3 : pluckerChunk 112 34 34 15 146 15 17 cML_w20GeometryArithmetic7045_44 rIL_w20GeometryArithmetic7045_44 320 26 76 1077994 35386775 = (1243218, 47625568) := by decide +kernel
private theorem w20GeometryArithmetic7045_44_4 : pluckerChunk 112 34 34 15 146 15 17 cML_w20GeometryArithmetic7045_44 rIL_w20GeometryArithmetic7045_44 320 26 50 1243218 47625568 = (1254474, 48700820) := by decide +kernel
private theorem w20GeometryArithmetic7045_44_5 : pluckerChunk 112 34 34 15 146 15 17 cML_w20GeometryArithmetic7045_44 rIL_w20GeometryArithmetic7045_44 320 26 24 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem w20GeometryArithmetic7045_44_6 : pluckerChunk 112 34 34 15 146 15 17 cML_w20GeometryArithmetic7045_44 rIL_w20GeometryArithmetic7045_44 320 24 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
theorem w20GeometryArithmetic7045_44 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_44 root_w20GeometryArithmetic7045_44 cm_w20GeometryArithmetic7045_44 rl_w20GeometryArithmetic7045_44
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_44_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_44_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_44_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_44_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_44_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_44_5]
  exact w20GeometryArithmetic7045_44_6

private theorem w20GeometryArithmetic7045_45_0 : triRankChunk 76 31 31 13 70 35 0 = 259087 := by decide +kernel
private theorem w20GeometryArithmetic7045_45_1 : triRankChunk 76 31 31 13 35 0 259087 = 531072 := by decide +kernel
theorem w20GeometryArithmetic7045_45 : triRankFastB 76 104 31 31 13 = 531072 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_45_0]
  exact w20GeometryArithmetic7045_45_1

private def cML_w20GeometryArithmetic7045_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w20GeometryArithmetic7045_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253]
private theorem cMF_w20GeometryArithmetic7045_46 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_46 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_46 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_w20GeometryArithmetic7045_46 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_46 : buildRInf 8 266 200 1 = rIL_w20GeometryArithmetic7045_46 := by decide +kernel
private theorem w20GeometryArithmetic7045_46_0 : pluckerChunk 104 31 31 13 135 8 16 cML_w20GeometryArithmetic7045_46 rIL_w20GeometryArithmetic7045_46 266 26 140 0 0 = (146741, 1591673) := by decide +kernel
private theorem w20GeometryArithmetic7045_46_1 : pluckerChunk 104 31 31 13 135 8 16 cML_w20GeometryArithmetic7045_46 rIL_w20GeometryArithmetic7045_46 266 26 114 146741 1591673 = (614263, 10726112) := by decide +kernel
private theorem w20GeometryArithmetic7045_46_2 : pluckerChunk 104 31 31 13 135 8 16 cML_w20GeometryArithmetic7045_46 rIL_w20GeometryArithmetic7045_46 266 26 88 614263 10726112 = (922181, 24247997) := by decide +kernel
private theorem w20GeometryArithmetic7045_46_3 : pluckerChunk 104 31 31 13 135 8 16 cML_w20GeometryArithmetic7045_46 rIL_w20GeometryArithmetic7045_46 266 26 62 922181 24247997 = (1050539, 33033087) := by decide +kernel
private theorem w20GeometryArithmetic7045_46_4 : pluckerChunk 104 31 31 13 135 8 16 cML_w20GeometryArithmetic7045_46 rIL_w20GeometryArithmetic7045_46 266 26 36 1050539 33033087 = (1058057, 33704907) := by decide +kernel
private theorem w20GeometryArithmetic7045_46_5 : pluckerChunk 104 31 31 13 135 8 16 cML_w20GeometryArithmetic7045_46 rIL_w20GeometryArithmetic7045_46 266 26 10 1058057 33704907 = (1058057, 33704907) := by decide +kernel
private theorem w20GeometryArithmetic7045_46_6 : pluckerChunk 104 31 31 13 135 8 16 cML_w20GeometryArithmetic7045_46 rIL_w20GeometryArithmetic7045_46 266 10 0 1058057 33704907 = (1058057, 33704907) := by decide +kernel
theorem w20GeometryArithmetic7045_46 : pluckerUGFast 104 31 31 13 135 8 = (1058057, 33704907) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_46 root_w20GeometryArithmetic7045_46 cm_w20GeometryArithmetic7045_46 rl_w20GeometryArithmetic7045_46
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_46_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_46_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_46_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_46_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_46_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_46_5]
  exact w20GeometryArithmetic7045_46_6

private def cML_w20GeometryArithmetic7045_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w20GeometryArithmetic7045_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256]
private theorem cMF_w20GeometryArithmetic7045_47 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_47 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_47 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_w20GeometryArithmetic7045_47 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_47 : buildRInf 13 266 200 1 = rIL_w20GeometryArithmetic7045_47 := by decide +kernel
private theorem w20GeometryArithmetic7045_47_0 : pluckerChunk 104 31 31 13 135 13 16 cML_w20GeometryArithmetic7045_47 rIL_w20GeometryArithmetic7045_47 266 26 140 0 0 = (138096, 2188668) := by decide +kernel
private theorem w20GeometryArithmetic7045_47_1 : pluckerChunk 104 31 31 13 135 13 16 cML_w20GeometryArithmetic7045_47 rIL_w20GeometryArithmetic7045_47 266 26 114 138096 2188668 = (568208, 12960890) := by decide +kernel
private theorem w20GeometryArithmetic7045_47_2 : pluckerChunk 104 31 31 13 135 13 16 cML_w20GeometryArithmetic7045_47 rIL_w20GeometryArithmetic7045_47 266 26 88 568208 12960890 = (835566, 26251427) := by decide +kernel
private theorem w20GeometryArithmetic7045_47_3 : pluckerChunk 104 31 31 13 135 13 16 cML_w20GeometryArithmetic7045_47 rIL_w20GeometryArithmetic7045_47 266 26 62 835566 26251427 = (924893, 32824355) := by decide +kernel
private theorem w20GeometryArithmetic7045_47_4 : pluckerChunk 104 31 31 13 135 13 16 cML_w20GeometryArithmetic7045_47 rIL_w20GeometryArithmetic7045_47 266 26 36 924893 32824355 = (925884, 32919210) := by decide +kernel
private theorem w20GeometryArithmetic7045_47_5 : pluckerChunk 104 31 31 13 135 13 16 cML_w20GeometryArithmetic7045_47 rIL_w20GeometryArithmetic7045_47 266 26 10 925884 32919210 = (925884, 32919210) := by decide +kernel
private theorem w20GeometryArithmetic7045_47_6 : pluckerChunk 104 31 31 13 135 13 16 cML_w20GeometryArithmetic7045_47 rIL_w20GeometryArithmetic7045_47 266 10 0 925884 32919210 = (925884, 32919210) := by decide +kernel
theorem w20GeometryArithmetic7045_47 : pluckerUGFast 104 31 31 13 135 13 = (925884, 32919210) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_47 root_w20GeometryArithmetic7045_47 cm_w20GeometryArithmetic7045_47 rl_w20GeometryArithmetic7045_47
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_47_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_47_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_47_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_47_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_47_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_47_5]
  exact w20GeometryArithmetic7045_47_6

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_48_0 : triRankChunk 76 30 30 13 70 35 0 = 243732 := by decide +kernel
private theorem w20GeometryArithmetic7045_48_1 : triRankChunk 76 30 30 13 35 0 243732 = 508731 := by decide +kernel
theorem w20GeometryArithmetic7045_48 : triRankFastB 76 104 30 30 13 = 508731 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_48_0]
  exact w20GeometryArithmetic7045_48_1

private def cML_w20GeometryArithmetic7045_49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w20GeometryArithmetic7045_49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_w20GeometryArithmetic7045_49 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_49 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_49 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_w20GeometryArithmetic7045_49 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_49 : buildRInf 7 252 200 1 = rIL_w20GeometryArithmetic7045_49 := by decide +kernel
private theorem w20GeometryArithmetic7045_49_0 : pluckerChunk 104 30 30 13 134 7 15 cML_w20GeometryArithmetic7045_49 rIL_w20GeometryArithmetic7045_49 252 26 138 0 0 = (148470, 1461900) := by decide +kernel
private theorem w20GeometryArithmetic7045_49_1 : pluckerChunk 104 30 30 13 134 7 15 cML_w20GeometryArithmetic7045_49 rIL_w20GeometryArithmetic7045_49 252 26 112 148470 1461900 = (601978, 10042125) := by decide +kernel
private theorem w20GeometryArithmetic7045_49_2 : pluckerChunk 104 30 30 13 134 7 15 cML_w20GeometryArithmetic7045_49 rIL_w20GeometryArithmetic7045_49 252 26 86 601978 10042125 = (899704, 22987187) := by decide +kernel
private theorem w20GeometryArithmetic7045_49_3 : pluckerChunk 104 30 30 13 134 7 15 cML_w20GeometryArithmetic7045_49 rIL_w20GeometryArithmetic7045_49 252 26 60 899704 22987187 = (1027228, 31664977) := by decide +kernel
private theorem w20GeometryArithmetic7045_49_4 : pluckerChunk 104 30 30 13 134 7 15 cML_w20GeometryArithmetic7045_49 rIL_w20GeometryArithmetic7045_49 252 26 34 1027228 31664977 = (1035894, 32434345) := by decide +kernel
private theorem w20GeometryArithmetic7045_49_5 : pluckerChunk 104 30 30 13 134 7 15 cML_w20GeometryArithmetic7045_49 rIL_w20GeometryArithmetic7045_49 252 26 8 1035894 32434345 = (1035894, 32434345) := by decide +kernel
private theorem w20GeometryArithmetic7045_49_6 : pluckerChunk 104 30 30 13 134 7 15 cML_w20GeometryArithmetic7045_49 rIL_w20GeometryArithmetic7045_49 252 8 0 1035894 32434345 = (1035894, 32434345) := by decide +kernel
theorem w20GeometryArithmetic7045_49 : pluckerUGFast 104 30 30 13 134 7 = (1035894, 32434345) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_49 root_w20GeometryArithmetic7045_49 cm_w20GeometryArithmetic7045_49 rl_w20GeometryArithmetic7045_49
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_49_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_49_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_49_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_49_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_49_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_49_5]
  exact w20GeometryArithmetic7045_49_6

private def cML_w20GeometryArithmetic7045_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w20GeometryArithmetic7045_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w20GeometryArithmetic7045_50 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_50 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_50 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_w20GeometryArithmetic7045_50 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_50 : buildRInf 13 252 200 1 = rIL_w20GeometryArithmetic7045_50 := by decide +kernel
private theorem w20GeometryArithmetic7045_50_0 : pluckerChunk 104 30 30 13 134 13 15 cML_w20GeometryArithmetic7045_50 rIL_w20GeometryArithmetic7045_50 252 26 138 0 0 = (138096, 2188668) := by decide +kernel
private theorem w20GeometryArithmetic7045_50_1 : pluckerChunk 104 30 30 13 134 13 15 cML_w20GeometryArithmetic7045_50 rIL_w20GeometryArithmetic7045_50 252 26 112 138096 2188668 = (548023, 12692892) := by decide +kernel
private theorem w20GeometryArithmetic7045_50_2 : pluckerChunk 104 30 30 13 134 13 15 cML_w20GeometryArithmetic7045_50 rIL_w20GeometryArithmetic7045_50 252 26 86 548023 12692892 = (798923, 25374002) := by decide +kernel
private theorem w20GeometryArithmetic7045_50_3 : pluckerChunk 104 30 30 13 134 13 15 cML_w20GeometryArithmetic7045_50 rIL_w20GeometryArithmetic7045_50 252 26 60 798923 25374002 = (881256, 31491529) := by decide +kernel
private theorem w20GeometryArithmetic7045_50_4 : pluckerChunk 104 30 30 13 134 13 15 cML_w20GeometryArithmetic7045_50 rIL_w20GeometryArithmetic7045_50 252 26 34 881256 31491529 = (881977, 31561075) := by decide +kernel
private theorem w20GeometryArithmetic7045_50_5 : pluckerChunk 104 30 30 13 134 13 15 cML_w20GeometryArithmetic7045_50 rIL_w20GeometryArithmetic7045_50 252 26 8 881977 31561075 = (881977, 31561075) := by decide +kernel
private theorem w20GeometryArithmetic7045_50_6 : pluckerChunk 104 30 30 13 134 13 15 cML_w20GeometryArithmetic7045_50 rIL_w20GeometryArithmetic7045_50 252 8 0 881977 31561075 = (881977, 31561075) := by decide +kernel
theorem w20GeometryArithmetic7045_50 : pluckerUGFast 104 30 30 13 134 13 = (881977, 31561075) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_50 root_w20GeometryArithmetic7045_50 cm_w20GeometryArithmetic7045_50 rl_w20GeometryArithmetic7045_50
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_50_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_50_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_50_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_50_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_50_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_50_5]
  exact w20GeometryArithmetic7045_50_6

private theorem w20GeometryArithmetic7045_51_0 : triRankChunk 71 29 29 12 70 28 0 = 244652 := by decide +kernel
private theorem w20GeometryArithmetic7045_51_1 : triRankChunk 71 29 29 12 28 0 244652 = 408222 := by decide +kernel
theorem w20GeometryArithmetic7045_51 : triRankFastB 71 97 29 29 12 = 408222 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_51_0]
  exact w20GeometryArithmetic7045_51_1

private def cML_w20GeometryArithmetic7045_52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w20GeometryArithmetic7045_52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_w20GeometryArithmetic7045_52 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_52 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_52 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w20GeometryArithmetic7045_52 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_52 : buildRInf 6 234 200 1 = rIL_w20GeometryArithmetic7045_52 := by decide +kernel
private theorem w20GeometryArithmetic7045_52_0 : pluckerChunk 97 29 29 12 126 6 15 cML_w20GeometryArithmetic7045_52 rIL_w20GeometryArithmetic7045_52 234 26 129 0 0 = (138096, 1221996) := by decide +kernel
private theorem w20GeometryArithmetic7045_52_1 : pluckerChunk 97 29 29 12 126 6 15 cML_w20GeometryArithmetic7045_52 rIL_w20GeometryArithmetic7045_52 234 26 103 138096 1221996 = (526363, 8350022) := by decide +kernel
private theorem w20GeometryArithmetic7045_52_2 : pluckerChunk 97 29 29 12 126 6 15 cML_w20GeometryArithmetic7045_52 rIL_w20GeometryArithmetic7045_52 234 26 77 526363 8350022 = (765277, 18611351) := by decide +kernel
private theorem w20GeometryArithmetic7045_52_3 : pluckerChunk 97 29 29 12 126 6 15 cML_w20GeometryArithmetic7045_52 rIL_w20GeometryArithmetic7045_52 234 26 51 765277 18611351 = (847722, 24111107) := by decide +kernel
private theorem w20GeometryArithmetic7045_52_4 : pluckerChunk 97 29 29 12 126 6 15 cML_w20GeometryArithmetic7045_52 rIL_w20GeometryArithmetic7045_52 234 26 25 847722 24111107 = (849358, 24254321) := by decide +kernel
private theorem w20GeometryArithmetic7045_52_5 : pluckerChunk 97 29 29 12 126 6 15 cML_w20GeometryArithmetic7045_52 rIL_w20GeometryArithmetic7045_52 234 25 0 849358 24254321 = (849358, 24254321) := by decide +kernel
theorem w20GeometryArithmetic7045_52 : pluckerUGFast 97 29 29 12 126 6 = (849358, 24254321) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_52 root_w20GeometryArithmetic7045_52 cm_w20GeometryArithmetic7045_52 rl_w20GeometryArithmetic7045_52
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_52_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_52_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_52_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_52_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_52_4]
  exact w20GeometryArithmetic7045_52_5

private def cML_w20GeometryArithmetic7045_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w20GeometryArithmetic7045_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_w20GeometryArithmetic7045_53 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_53 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_53 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w20GeometryArithmetic7045_53 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_53 : buildRInf 12 234 200 1 = rIL_w20GeometryArithmetic7045_53 := by decide +kernel
private theorem w20GeometryArithmetic7045_53_0 : pluckerChunk 97 29 29 12 126 12 15 cML_w20GeometryArithmetic7045_53 rIL_w20GeometryArithmetic7045_53 234 26 129 0 0 = (127722, 1896894) := by decide +kernel
private theorem w20GeometryArithmetic7045_53_1 : pluckerChunk 97 29 29 12 126 12 15 cML_w20GeometryArithmetic7045_53 rIL_w20GeometryArithmetic7045_53 234 26 103 127722 1896894 = (473987, 10633551) := by decide +kernel
private theorem w20GeometryArithmetic7045_53_2 : pluckerChunk 97 29 29 12 126 12 15 cML_w20GeometryArithmetic7045_53 rIL_w20GeometryArithmetic7045_53 234 26 77 473987 10633551 = (667947, 20371110) := by decide +kernel
private theorem w20GeometryArithmetic7045_53_3 : pluckerChunk 97 29 29 12 126 12 15 cML_w20GeometryArithmetic7045_53 rIL_w20GeometryArithmetic7045_53 234 26 51 667947 20371110 = (711798, 23554169) := by decide +kernel
private theorem w20GeometryArithmetic7045_53_4 : pluckerChunk 97 29 29 12 126 12 15 cML_w20GeometryArithmetic7045_53 rIL_w20GeometryArithmetic7045_53 234 26 25 711798 23554169 = (711798, 23554169) := by decide +kernel
private theorem w20GeometryArithmetic7045_53_5 : pluckerChunk 97 29 29 12 126 12 15 cML_w20GeometryArithmetic7045_53 rIL_w20GeometryArithmetic7045_53 234 25 0 711798 23554169 = (711798, 23554169) := by decide +kernel
theorem w20GeometryArithmetic7045_53 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_53 root_w20GeometryArithmetic7045_53 cm_w20GeometryArithmetic7045_53 rl_w20GeometryArithmetic7045_53
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_53_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_53_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_53_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_53_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_53_4]
  exact w20GeometryArithmetic7045_53_5

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_54_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem w20GeometryArithmetic7045_54_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
theorem w20GeometryArithmetic7045_54 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_54_0]
  exact w20GeometryArithmetic7045_54_1

private def cML_w20GeometryArithmetic7045_55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w20GeometryArithmetic7045_55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_w20GeometryArithmetic7045_55 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_55 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_55 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w20GeometryArithmetic7045_55 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_55 : buildRInf 6 238 200 1 = rIL_w20GeometryArithmetic7045_55 := by decide +kernel
private theorem w20GeometryArithmetic7045_55_0 : pluckerChunk 98 29 29 13 127 6 15 cML_w20GeometryArithmetic7045_55 rIL_w20GeometryArithmetic7045_55 238 26 130 0 0 = (139825, 1237235) := by decide +kernel
private theorem w20GeometryArithmetic7045_55_1 : pluckerChunk 98 29 29 13 127 6 15 cML_w20GeometryArithmetic7045_55 rIL_w20GeometryArithmetic7045_55 238 26 104 139825 1237235 = (541254, 8560715) := by decide +kernel
private theorem w20GeometryArithmetic7045_55_2 : pluckerChunk 98 29 29 13 127 6 15 cML_w20GeometryArithmetic7045_55 rIL_w20GeometryArithmetic7045_55 238 26 78 541254 8560715 = (791296, 19270258) := by decide +kernel
private theorem w20GeometryArithmetic7045_55_3 : pluckerChunk 98 29 29 13 127 6 15 cML_w20GeometryArithmetic7045_55 rIL_w20GeometryArithmetic7045_55 238 26 52 791296 19270258 = (881711, 25304156) := by decide +kernel
private theorem w20GeometryArithmetic7045_55_4 : pluckerChunk 98 29 29 13 127 6 15 cML_w20GeometryArithmetic7045_55 rIL_w20GeometryArithmetic7045_55 238 26 26 881711 25304156 = (884161, 25518213) := by decide +kernel
private theorem w20GeometryArithmetic7045_55_5 : pluckerChunk 98 29 29 13 127 6 15 cML_w20GeometryArithmetic7045_55 rIL_w20GeometryArithmetic7045_55 238 26 0 884161 25518213 = (884161, 25518213) := by decide +kernel
theorem w20GeometryArithmetic7045_55 : pluckerUGFast 98 29 29 13 127 6 = (884161, 25518213) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_55 root_w20GeometryArithmetic7045_55 cm_w20GeometryArithmetic7045_55 rl_w20GeometryArithmetic7045_55
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_55_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_55_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_55_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_55_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_55_4]
  exact w20GeometryArithmetic7045_55_5

private def cML_w20GeometryArithmetic7045_56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w20GeometryArithmetic7045_56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w20GeometryArithmetic7045_56 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_56 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_56 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w20GeometryArithmetic7045_56 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_56 : buildRInf 13 238 200 1 = rIL_w20GeometryArithmetic7045_56 := by decide +kernel
private theorem w20GeometryArithmetic7045_56_0 : pluckerChunk 98 29 29 13 127 13 15 cML_w20GeometryArithmetic7045_56 rIL_w20GeometryArithmetic7045_56 238 26 130 0 0 = (127722, 2024616) := by decide +kernel
private theorem w20GeometryArithmetic7045_56_1 : pluckerChunk 98 29 29 13 127 13 15 cML_w20GeometryArithmetic7045_56 rIL_w20GeometryArithmetic7045_56 238 26 104 127722 2024616 = (479932, 11244060) := by decide +kernel
private theorem w20GeometryArithmetic7045_56_2 : pluckerChunk 98 29 29 13 127 13 15 cML_w20GeometryArithmetic7045_56 rIL_w20GeometryArithmetic7045_56 238 26 78 479932 11244060 = (677506, 21350143) := by decide +kernel
private theorem w20GeometryArithmetic7045_56_3 : pluckerChunk 98 29 29 13 127 13 15 cML_w20GeometryArithmetic7045_56 rIL_w20GeometryArithmetic7045_56 238 26 52 677506 21350143 = (722302, 24643746) := by decide +kernel
private theorem w20GeometryArithmetic7045_56_4 : pluckerChunk 98 29 29 13 127 13 15 cML_w20GeometryArithmetic7045_56 rIL_w20GeometryArithmetic7045_56 238 26 26 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem w20GeometryArithmetic7045_56_5 : pluckerChunk 98 29 29 13 127 13 15 cML_w20GeometryArithmetic7045_56 rIL_w20GeometryArithmetic7045_56 238 26 0 722302 24643746 = (722302, 24643746) := by decide +kernel
theorem w20GeometryArithmetic7045_56 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_56 root_w20GeometryArithmetic7045_56 cm_w20GeometryArithmetic7045_56 rl_w20GeometryArithmetic7045_56
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_56_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_56_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_56_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_56_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_56_4]
  exact w20GeometryArithmetic7045_56_5

private theorem w20GeometryArithmetic7045_57_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem w20GeometryArithmetic7045_57_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
theorem w20GeometryArithmetic7045_57 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_57_0]
  exact w20GeometryArithmetic7045_57_1

private def cML_w20GeometryArithmetic7045_58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w20GeometryArithmetic7045_58 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_w20GeometryArithmetic7045_58 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_58 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_58 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w20GeometryArithmetic7045_58 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_58 : buildRInf 5 221 200 1 = rIL_w20GeometryArithmetic7045_58 := by decide +kernel
private theorem w20GeometryArithmetic7045_58_0 : pluckerChunk 93 28 28 12 121 5 14 cML_w20GeometryArithmetic7045_58 rIL_w20GeometryArithmetic7045_58 221 26 123 0 0 = (132909, 1043370) := by decide +kernel
private theorem w20GeometryArithmetic7045_58_1 : pluckerChunk 93 28 28 12 121 5 14 cML_w20GeometryArithmetic7045_58 rIL_w20GeometryArithmetic7045_58 221 26 97 132909 1043370 = (485261, 7263508) := by decide +kernel
private theorem w20GeometryArithmetic7045_58_2 : pluckerChunk 93 28 28 12 121 5 14 cML_w20GeometryArithmetic7045_58 rIL_w20GeometryArithmetic7045_58 221 26 71 485261 7263508 = (694002, 16079419) := by decide +kernel
private theorem w20GeometryArithmetic7045_58_3 : pluckerChunk 93 28 28 12 121 5 14 cML_w20GeometryArithmetic7045_58 rIL_w20GeometryArithmetic7045_58 221 26 45 694002 16079419 = (756948, 20197286) := by decide +kernel
private theorem w20GeometryArithmetic7045_58_4 : pluckerChunk 93 28 28 12 121 5 14 cML_w20GeometryArithmetic7045_58 rIL_w20GeometryArithmetic7045_58 221 26 19 756948 20197286 = (757407, 20237011) := by decide +kernel
private theorem w20GeometryArithmetic7045_58_5 : pluckerChunk 93 28 28 12 121 5 14 cML_w20GeometryArithmetic7045_58 rIL_w20GeometryArithmetic7045_58 221 19 0 757407 20237011 = (757407, 20237011) := by decide +kernel
theorem w20GeometryArithmetic7045_58 : pluckerUGFast 93 28 28 12 121 5 = (757407, 20237011) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_58 root_w20GeometryArithmetic7045_58 cm_w20GeometryArithmetic7045_58 rl_w20GeometryArithmetic7045_58
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_58_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_58_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_58_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_58_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_58_4]
  exact w20GeometryArithmetic7045_58_5

private def cML_w20GeometryArithmetic7045_59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w20GeometryArithmetic7045_59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_w20GeometryArithmetic7045_59 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_59 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_59 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w20GeometryArithmetic7045_59 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_59 : buildRInf 12 221 200 1 = rIL_w20GeometryArithmetic7045_59 := by decide +kernel
private theorem w20GeometryArithmetic7045_59_0 : pluckerChunk 93 28 28 12 121 12 14 cML_w20GeometryArithmetic7045_59 rIL_w20GeometryArithmetic7045_59 221 26 123 0 0 = (120806, 1794442) := by decide +kernel
private theorem w20GeometryArithmetic7045_59_1 : pluckerChunk 93 28 28 12 121 12 14 cML_w20GeometryArithmetic7045_59 rIL_w20GeometryArithmetic7045_59 221 26 97 120806 1794442 = (425582, 9665473) := by decide +kernel
private theorem w20GeometryArithmetic7045_59_2 : pluckerChunk 93 28 28 12 121 12 14 cML_w20GeometryArithmetic7045_59 rIL_w20GeometryArithmetic7045_59 221 26 71 425582 9665473 = (583727, 17700552) := by decide +kernel
private theorem w20GeometryArithmetic7045_59_3 : pluckerChunk 93 28 28 12 121 12 14 cML_w20GeometryArithmetic7045_59 rIL_w20GeometryArithmetic7045_59 221 26 45 583727 17700552 = (608922, 19521246) := by decide +kernel
private theorem w20GeometryArithmetic7045_59_4 : pluckerChunk 93 28 28 12 121 12 14 cML_w20GeometryArithmetic7045_59 rIL_w20GeometryArithmetic7045_59 221 26 19 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem w20GeometryArithmetic7045_59_5 : pluckerChunk 93 28 28 12 121 12 14 cML_w20GeometryArithmetic7045_59 rIL_w20GeometryArithmetic7045_59 221 19 0 608922 19521246 = (608922, 19521246) := by decide +kernel
theorem w20GeometryArithmetic7045_59 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_59 root_w20GeometryArithmetic7045_59 cm_w20GeometryArithmetic7045_59 rl_w20GeometryArithmetic7045_59
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_59_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_59_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_59_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_59_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_59_4]
  exact w20GeometryArithmetic7045_59_5

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w20GeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w20GeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w20GeometryArithmetic7045_60 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_60 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_60 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w20GeometryArithmetic7045_60 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_60 : buildRInf 5 238 200 1 = rIL_w20GeometryArithmetic7045_60 := by decide +kernel
private theorem w20GeometryArithmetic7045_60_0 : pluckerChunk 98 29 29 13 127 5 15 cML_w20GeometryArithmetic7045_60 rIL_w20GeometryArithmetic7045_60 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem w20GeometryArithmetic7045_60_1 : pluckerChunk 98 29 29 13 127 5 15 cML_w20GeometryArithmetic7045_60 rIL_w20GeometryArithmetic7045_60 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem w20GeometryArithmetic7045_60_2 : pluckerChunk 98 29 29 13 127 5 15 cML_w20GeometryArithmetic7045_60 rIL_w20GeometryArithmetic7045_60 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem w20GeometryArithmetic7045_60_3 : pluckerChunk 98 29 29 13 127 5 15 cML_w20GeometryArithmetic7045_60 rIL_w20GeometryArithmetic7045_60 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem w20GeometryArithmetic7045_60_4 : pluckerChunk 98 29 29 13 127 5 15 cML_w20GeometryArithmetic7045_60 rIL_w20GeometryArithmetic7045_60 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem w20GeometryArithmetic7045_60_5 : pluckerChunk 98 29 29 13 127 5 15 cML_w20GeometryArithmetic7045_60 rIL_w20GeometryArithmetic7045_60 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
theorem w20GeometryArithmetic7045_60 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_60 root_w20GeometryArithmetic7045_60 cm_w20GeometryArithmetic7045_60 rl_w20GeometryArithmetic7045_60
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_60_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_60_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_60_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_60_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_60_4]
  exact w20GeometryArithmetic7045_60_5

private def cML_w20GeometryArithmetic7045_61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w20GeometryArithmetic7045_61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_w20GeometryArithmetic7045_61 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_61 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_61 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w20GeometryArithmetic7045_61 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_61 : buildRInf 14 238 200 1 = rIL_w20GeometryArithmetic7045_61 := by decide +kernel
private theorem w20GeometryArithmetic7045_61_0 : pluckerChunk 98 29 29 13 127 14 15 cML_w20GeometryArithmetic7045_61 rIL_w20GeometryArithmetic7045_61 238 26 130 0 0 = (125993, 2123267) := by decide +kernel
private theorem w20GeometryArithmetic7045_61_1 : pluckerChunk 98 29 29 13 127 14 15 cML_w20GeometryArithmetic7045_61 rIL_w20GeometryArithmetic7045_61 238 26 104 125993 2123267 = (471889, 11530718) := by decide +kernel
private theorem w20GeometryArithmetic7045_61_2 : pluckerChunk 98 29 29 13 127 14 15 cML_w20GeometryArithmetic7045_61 rIL_w20GeometryArithmetic7045_61 238 26 78 471889 11530718 = (663015, 21498195) := by decide +kernel
private theorem w20GeometryArithmetic7045_61_3 : pluckerChunk 98 29 29 13 127 14 15 cML_w20GeometryArithmetic7045_61 rIL_w20GeometryArithmetic7045_61 238 26 52 663015 21498195 = (703195, 24483808) := by decide +kernel
private theorem w20GeometryArithmetic7045_61_4 : pluckerChunk 98 29 29 13 127 14 15 cML_w20GeometryArithmetic7045_61 rIL_w20GeometryArithmetic7045_61 238 26 26 703195 24483808 = (703195, 24483808) := by decide +kernel
private theorem w20GeometryArithmetic7045_61_5 : pluckerChunk 98 29 29 13 127 14 15 cML_w20GeometryArithmetic7045_61 rIL_w20GeometryArithmetic7045_61 238 26 0 703195 24483808 = (703195, 24483808) := by decide +kernel
theorem w20GeometryArithmetic7045_61 : pluckerUGFast 98 29 29 13 127 14 = (703195, 24483808) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_61 root_w20GeometryArithmetic7045_61 cm_w20GeometryArithmetic7045_61 rl_w20GeometryArithmetic7045_61
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_61_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_61_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_61_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_61_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_61_4]
  exact w20GeometryArithmetic7045_61_5

private theorem w20GeometryArithmetic7045_62_0 : triRankChunk 66 27 27 12 70 21 0 = 230948 := by decide +kernel
private theorem w20GeometryArithmetic7045_62_1 : triRankChunk 66 27 27 12 21 0 230948 = 313894 := by decide +kernel
theorem w20GeometryArithmetic7045_62 : triRankFastB 66 90 27 27 12 = 313894 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_62_0]
  exact w20GeometryArithmetic7045_62_1

private def cML_w20GeometryArithmetic7045_63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w20GeometryArithmetic7045_63 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem cMF_w20GeometryArithmetic7045_63 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_63 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_63 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_w20GeometryArithmetic7045_63 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_63 : buildRInf 5 208 200 1 = rIL_w20GeometryArithmetic7045_63 := by decide +kernel
private theorem w20GeometryArithmetic7045_63_0 : pluckerChunk 90 27 27 12 117 5 14 cML_w20GeometryArithmetic7045_63 rIL_w20GeometryArithmetic7045_63 208 26 118 0 0 = (127722, 1002840) := by decide +kernel
private theorem w20GeometryArithmetic7045_63_1 : pluckerChunk 90 27 27 12 117 5 14 cML_w20GeometryArithmetic7045_63 rIL_w20GeometryArithmetic7045_63 208 26 92 127722 1002840 = (442980, 6781279) := by decide +kernel
private theorem w20GeometryArithmetic7045_63_2 : pluckerChunk 90 27 27 12 117 5 14 cML_w20GeometryArithmetic7045_63 rIL_w20GeometryArithmetic7045_63 208 26 66 442980 6781279 = (620534, 14428633) := by decide +kernel
private theorem w20GeometryArithmetic7045_63_3 : pluckerChunk 90 27 27 12 117 5 14 cML_w20GeometryArithmetic7045_63 rIL_w20GeometryArithmetic7045_63 208 26 40 620534 14428633 = (664260, 17291885) := by decide +kernel
private theorem w20GeometryArithmetic7045_63_4 : pluckerChunk 90 27 27 12 117 5 14 cML_w20GeometryArithmetic7045_63 rIL_w20GeometryArithmetic7045_63 208 26 14 664260 17291885 = (664273, 17293031) := by decide +kernel
private theorem w20GeometryArithmetic7045_63_5 : pluckerChunk 90 27 27 12 117 5 14 cML_w20GeometryArithmetic7045_63 rIL_w20GeometryArithmetic7045_63 208 14 0 664273 17293031 = (664273, 17293031) := by decide +kernel
theorem w20GeometryArithmetic7045_63 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_63 root_w20GeometryArithmetic7045_63 cm_w20GeometryArithmetic7045_63 rl_w20GeometryArithmetic7045_63
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_63_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_63_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_63_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_63_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_63_4]
  exact w20GeometryArithmetic7045_63_5

private def cML_w20GeometryArithmetic7045_64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_w20GeometryArithmetic7045_64 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_w20GeometryArithmetic7045_64 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_64 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_64 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_w20GeometryArithmetic7045_64 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_64 : buildRInf 12 208 200 1 = rIL_w20GeometryArithmetic7045_64 := by decide +kernel
private theorem w20GeometryArithmetic7045_64_0 : pluckerChunk 90 27 27 12 117 12 14 cML_w20GeometryArithmetic7045_64 rIL_w20GeometryArithmetic7045_64 208 26 118 0 0 = (115619, 1717603) := by decide +kernel
private theorem w20GeometryArithmetic7045_64_1 : pluckerChunk 90 27 27 12 117 12 14 cML_w20GeometryArithmetic7045_64 rIL_w20GeometryArithmetic7045_64 208 26 92 115619 1717603 = (385971, 8878142) := by decide +kernel
private theorem w20GeometryArithmetic7045_64_2 : pluckerChunk 90 27 27 12 117 12 14 cML_w20GeometryArithmetic7045_64 rIL_w20GeometryArithmetic7045_64 208 26 66 385971 8878142 = (516569, 15593005) := by decide +kernel
private theorem w20GeometryArithmetic7045_64_3 : pluckerChunk 90 27 27 12 117 12 14 cML_w20GeometryArithmetic7045_64 rIL_w20GeometryArithmetic7045_64 208 26 40 516569 15593005 = (531141, 16646422) := by decide +kernel
private theorem w20GeometryArithmetic7045_64_4 : pluckerChunk 90 27 27 12 117 12 14 cML_w20GeometryArithmetic7045_64 rIL_w20GeometryArithmetic7045_64 208 26 14 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem w20GeometryArithmetic7045_64_5 : pluckerChunk 90 27 27 12 117 12 14 cML_w20GeometryArithmetic7045_64 rIL_w20GeometryArithmetic7045_64 208 14 0 531141 16646422 = (531141, 16646422) := by decide +kernel
theorem w20GeometryArithmetic7045_64 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_64 root_w20GeometryArithmetic7045_64 cm_w20GeometryArithmetic7045_64 rl_w20GeometryArithmetic7045_64
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_64_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_64_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_64_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_64_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_64_4]
  exact w20GeometryArithmetic7045_64_5

private def cML_w20GeometryArithmetic7045_65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w20GeometryArithmetic7045_65 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_w20GeometryArithmetic7045_65 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_65 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_65 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w20GeometryArithmetic7045_65 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_65 : buildRInf 15 238 200 1 = rIL_w20GeometryArithmetic7045_65 := by decide +kernel
private theorem w20GeometryArithmetic7045_65_0 : pluckerChunk 98 29 29 13 127 15 15 cML_w20GeometryArithmetic7045_65 rIL_w20GeometryArithmetic7045_65 238 26 130 0 0 = (124264, 2218460) := by decide +kernel
private theorem w20GeometryArithmetic7045_65_1 : pluckerChunk 98 29 29 13 127 15 15 cML_w20GeometryArithmetic7045_65 rIL_w20GeometryArithmetic7045_65 238 26 104 124264 2218460 = (463965, 11797794) := by decide +kernel
private theorem w20GeometryArithmetic7045_65_2 : pluckerChunk 98 29 29 13 127 15 15 cML_w20GeometryArithmetic7045_65 rIL_w20GeometryArithmetic7045_65 238 26 78 463965 11797794 = (648799, 21616369) := by decide +kernel
private theorem w20GeometryArithmetic7045_65_3 : pluckerChunk 98 29 29 13 127 15 15 cML_w20GeometryArithmetic7045_65 rIL_w20GeometryArithmetic7045_65 238 26 52 648799 21616369 = (684753, 24315561) := by decide +kernel
private theorem w20GeometryArithmetic7045_65_4 : pluckerChunk 98 29 29 13 127 15 15 cML_w20GeometryArithmetic7045_65 rIL_w20GeometryArithmetic7045_65 238 26 26 684753 24315561 = (684753, 24315561) := by decide +kernel
private theorem w20GeometryArithmetic7045_65_5 : pluckerChunk 98 29 29 13 127 15 15 cML_w20GeometryArithmetic7045_65 rIL_w20GeometryArithmetic7045_65 238 26 0 684753 24315561 = (684753, 24315561) := by decide +kernel
theorem w20GeometryArithmetic7045_65 : pluckerUGFast 98 29 29 13 127 15 = (684753, 24315561) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_65 root_w20GeometryArithmetic7045_65 cm_w20GeometryArithmetic7045_65 rl_w20GeometryArithmetic7045_65
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_65_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_65_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_65_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_65_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_65_4]
  exact w20GeometryArithmetic7045_65_5

end Koala7000.MiddleBanks

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_66_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem w20GeometryArithmetic7045_66_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
theorem w20GeometryArithmetic7045_66 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_66_0]
  exact w20GeometryArithmetic7045_66_1

private def cML_w20GeometryArithmetic7045_67 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_67 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_w20GeometryArithmetic7045_67 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_67 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_67 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w20GeometryArithmetic7045_67 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_67 : buildRInf 5 192 200 1 = rIL_w20GeometryArithmetic7045_67 := by decide +kernel
private theorem w20GeometryArithmetic7045_67_0 : pluckerChunk 90 26 26 11 116 5 13 cML_w20GeometryArithmetic7045_67 rIL_w20GeometryArithmetic7045_67 192 26 116 0 0 = (127491, 1002385) := by decide +kernel
private theorem w20GeometryArithmetic7045_67_1 : pluckerChunk 90 26 26 11 116 5 13 cML_w20GeometryArithmetic7045_67 rIL_w20GeometryArithmetic7045_67 192 26 90 127491 1002385 = (416831, 6568764) := by decide +kernel
private theorem w20GeometryArithmetic7045_67_2 : pluckerChunk 90 26 26 11 116 5 13 cML_w20GeometryArithmetic7045_67 rIL_w20GeometryArithmetic7045_67 192 26 64 416831 6568764 = (577615, 13671028) := by decide +kernel
private theorem w20GeometryArithmetic7045_67_3 : pluckerChunk 90 26 26 11 116 5 13 cML_w20GeometryArithmetic7045_67 rIL_w20GeometryArithmetic7045_67 192 26 38 577615 13671028 = (615387, 16178596) := by decide +kernel
private theorem w20GeometryArithmetic7045_67_4 : pluckerChunk 90 26 26 11 116 5 13 cML_w20GeometryArithmetic7045_67 rIL_w20GeometryArithmetic7045_67 192 26 12 615387 16178596 = (615387, 16178596) := by decide +kernel
private theorem w20GeometryArithmetic7045_67_5 : pluckerChunk 90 26 26 11 116 5 13 cML_w20GeometryArithmetic7045_67 rIL_w20GeometryArithmetic7045_67 192 12 0 615387 16178596 = (615387, 16178596) := by decide +kernel
theorem w20GeometryArithmetic7045_67 : pluckerUGFast 90 26 26 11 116 5 = (615387, 16178596) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_67 root_w20GeometryArithmetic7045_67 cm_w20GeometryArithmetic7045_67 rl_w20GeometryArithmetic7045_67
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_67_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_67_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_67_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_67_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_67_4]
  exact w20GeometryArithmetic7045_67_5

private def cML_w20GeometryArithmetic7045_68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_68 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_w20GeometryArithmetic7045_68 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_68 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_68 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w20GeometryArithmetic7045_68 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_68 : buildRInf 12 192 200 1 = rIL_w20GeometryArithmetic7045_68 := by decide +kernel
private theorem w20GeometryArithmetic7045_68_0 : pluckerChunk 90 26 26 11 116 12 13 cML_w20GeometryArithmetic7045_68 rIL_w20GeometryArithmetic7045_68 192 26 116 0 0 = (115409, 1715713) := by decide +kernel
private theorem w20GeometryArithmetic7045_68_1 : pluckerChunk 90 26 26 11 116 12 13 cML_w20GeometryArithmetic7045_68 rIL_w20GeometryArithmetic7045_68 192 26 90 115409 1715713 = (363515, 8501289) := by decide +kernel
private theorem w20GeometryArithmetic7045_68_2 : pluckerChunk 90 26 26 11 116 12 13 cML_w20GeometryArithmetic7045_68 rIL_w20GeometryArithmetic7045_68 192 26 64 363515 8501289 = (481815, 14689990) := by decide +kernel
private theorem w20GeometryArithmetic7045_68_3 : pluckerChunk 90 26 26 11 116 12 13 cML_w20GeometryArithmetic7045_68 rIL_w20GeometryArithmetic7045_68 192 26 38 481815 14689990 = (494194, 15594302) := by decide +kernel
private theorem w20GeometryArithmetic7045_68_4 : pluckerChunk 90 26 26 11 116 12 13 cML_w20GeometryArithmetic7045_68 rIL_w20GeometryArithmetic7045_68 192 26 12 494194 15594302 = (494194, 15594302) := by decide +kernel
private theorem w20GeometryArithmetic7045_68_5 : pluckerChunk 90 26 26 11 116 12 13 cML_w20GeometryArithmetic7045_68 rIL_w20GeometryArithmetic7045_68 192 12 0 494194 15594302 = (494194, 15594302) := by decide +kernel
theorem w20GeometryArithmetic7045_68 : pluckerUGFast 90 26 26 11 116 12 = (494194, 15594302) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_68 root_w20GeometryArithmetic7045_68 cm_w20GeometryArithmetic7045_68 rl_w20GeometryArithmetic7045_68
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_68_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_68_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_68_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_68_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_68_4]
  exact w20GeometryArithmetic7045_68_5

private def cML_w20GeometryArithmetic7045_69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_w20GeometryArithmetic7045_69 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_w20GeometryArithmetic7045_69 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_69 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_69 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_w20GeometryArithmetic7045_69 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_69 : buildRInf 16 238 200 1 = rIL_w20GeometryArithmetic7045_69 := by decide +kernel
private theorem w20GeometryArithmetic7045_69_0 : pluckerChunk 98 29 29 13 127 16 15 cML_w20GeometryArithmetic7045_69 rIL_w20GeometryArithmetic7045_69 238 26 130 0 0 = (122535, 2310195) := by decide +kernel
private theorem w20GeometryArithmetic7045_69_1 : pluckerChunk 98 29 29 13 127 16 15 cML_w20GeometryArithmetic7045_69 rIL_w20GeometryArithmetic7045_69 238 26 104 122535 2310195 = (456106, 12047179) := by decide +kernel
private theorem w20GeometryArithmetic7045_69_2 : pluckerChunk 98 29 29 13 127 16 15 cML_w20GeometryArithmetic7045_69 rIL_w20GeometryArithmetic7045_69 238 26 78 456106 12047179 = (634726, 21705776) := by decide +kernel
private theorem w20GeometryArithmetic7045_69_3 : pluckerChunk 98 29 29 13 127 16 15 cML_w20GeometryArithmetic7045_69 rIL_w20GeometryArithmetic7045_69 238 26 52 634726 21705776 = (666763, 24135405) := by decide +kernel
private theorem w20GeometryArithmetic7045_69_4 : pluckerChunk 98 29 29 13 127 16 15 cML_w20GeometryArithmetic7045_69 rIL_w20GeometryArithmetic7045_69 238 26 26 666763 24135405 = (666763, 24135405) := by decide +kernel
private theorem w20GeometryArithmetic7045_69_5 : pluckerChunk 98 29 29 13 127 16 15 cML_w20GeometryArithmetic7045_69 rIL_w20GeometryArithmetic7045_69 238 26 0 666763 24135405 = (666763, 24135405) := by decide +kernel
theorem w20GeometryArithmetic7045_69 : pluckerUGFast 98 29 29 13 127 16 = (666763, 24135405) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_69 root_w20GeometryArithmetic7045_69 cm_w20GeometryArithmetic7045_69 rl_w20GeometryArithmetic7045_69
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_69_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_69_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_69_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_69_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_69_4]
  exact w20GeometryArithmetic7045_69_5

private theorem w20GeometryArithmetic7045_70_0 : triRankChunk 69 28 28 13 70 25 0 = 242216 := by decide +kernel
private theorem w20GeometryArithmetic7045_70_1 : triRankChunk 69 28 28 13 25 0 242216 = 370051 := by decide +kernel
theorem w20GeometryArithmetic7045_70 : triRankFastB 69 94 28 28 13 = 370051 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_70_0]
  exact w20GeometryArithmetic7045_70_1

private def cML_w20GeometryArithmetic7045_71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_w20GeometryArithmetic7045_71 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_w20GeometryArithmetic7045_71 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_71 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_71 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_w20GeometryArithmetic7045_71 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_71 : buildRInf 5 224 200 1 = rIL_w20GeometryArithmetic7045_71 := by decide +kernel
private theorem w20GeometryArithmetic7045_71_0 : pluckerChunk 94 28 28 13 122 5 14 cML_w20GeometryArithmetic7045_71 rIL_w20GeometryArithmetic7045_71 224 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem w20GeometryArithmetic7045_71_1 : pluckerChunk 94 28 28 13 122 5 14 cML_w20GeometryArithmetic7045_71 rIL_w20GeometryArithmetic7045_71 224 26 98 134638 1056880 = (497966, 7437644) := by decide +kernel
private theorem w20GeometryArithmetic7045_71_2 : pluckerChunk 94 28 28 13 122 5 14 cML_w20GeometryArithmetic7045_71 rIL_w20GeometryArithmetic7045_71 224 26 72 497966 7437644 = (716002, 16628930) := by decide +kernel
private theorem w20GeometryArithmetic7045_71_3 : pluckerChunk 94 28 28 13 122 5 14 cML_w20GeometryArithmetic7045_71 rIL_w20GeometryArithmetic7045_71 224 26 46 716002 16628930 = (785448, 21179315) := by decide +kernel
private theorem w20GeometryArithmetic7045_71_4 : pluckerChunk 94 28 28 13 122 5 14 cML_w20GeometryArithmetic7045_71 rIL_w20GeometryArithmetic7045_71 224 26 20 785448 21179315 = (786257, 21249155) := by decide +kernel
private theorem w20GeometryArithmetic7045_71_5 : pluckerChunk 94 28 28 13 122 5 14 cML_w20GeometryArithmetic7045_71 rIL_w20GeometryArithmetic7045_71 224 20 0 786257 21249155 = (786257, 21249155) := by decide +kernel
theorem w20GeometryArithmetic7045_71 : pluckerUGFast 94 28 28 13 122 5 = (786257, 21249155) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_71 root_w20GeometryArithmetic7045_71 cm_w20GeometryArithmetic7045_71 rl_w20GeometryArithmetic7045_71
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_71_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_71_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_71_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_71_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_71_4]
  exact w20GeometryArithmetic7045_71_5

end Koala7000.MiddleBanks

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w20GeometryArithmetic7045_72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_w20GeometryArithmetic7045_72 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_w20GeometryArithmetic7045_72 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_72 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_72 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_w20GeometryArithmetic7045_72 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_72 : buildRInf 15 224 200 1 = rIL_w20GeometryArithmetic7045_72 := by decide +kernel
private theorem w20GeometryArithmetic7045_72_0 : pluckerChunk 94 28 28 13 122 15 14 cML_w20GeometryArithmetic7045_72 rIL_w20GeometryArithmetic7045_72 224 26 124 0 0 = (117348, 2095260) := by decide +kernel
private theorem w20GeometryArithmetic7045_72_1 : pluckerChunk 94 28 28 13 122 15 14 cML_w20GeometryArithmetic7045_72 rIL_w20GeometryArithmetic7045_72 224 26 98 117348 2095260 = (414571, 10651691) := by decide +kernel
private theorem w20GeometryArithmetic7045_72_2 : pluckerChunk 94 28 28 13 122 15 14 cML_w20GeometryArithmetic7045_72 rIL_w20GeometryArithmetic7045_72 224 26 72 414571 10651691 = (563187, 18629843) := by decide +kernel
private theorem w20GeometryArithmetic7045_72_3 : pluckerChunk 94 28 28 13 122 15 14 cML_w20GeometryArithmetic7045_72 rIL_w20GeometryArithmetic7045_72 224 26 46 563187 18629843 = (582591, 20081562) := by decide +kernel
private theorem w20GeometryArithmetic7045_72_4 : pluckerChunk 94 28 28 13 122 15 14 cML_w20GeometryArithmetic7045_72 rIL_w20GeometryArithmetic7045_72 224 26 20 582591 20081562 = (582591, 20081562) := by decide +kernel
private theorem w20GeometryArithmetic7045_72_5 : pluckerChunk 94 28 28 13 122 15 14 cML_w20GeometryArithmetic7045_72 rIL_w20GeometryArithmetic7045_72 224 20 0 582591 20081562 = (582591, 20081562) := by decide +kernel
theorem w20GeometryArithmetic7045_72 : pluckerUGFast 94 28 28 13 122 15 = (582591, 20081562) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_72 root_w20GeometryArithmetic7045_72 cm_w20GeometryArithmetic7045_72 rl_w20GeometryArithmetic7045_72
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_72_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_72_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_72_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_72_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_72_4]
  exact w20GeometryArithmetic7045_72_5

private def cML_w20GeometryArithmetic7045_73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w20GeometryArithmetic7045_73 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_73 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_73 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w20GeometryArithmetic7045_73 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_73 : buildRInf 13 192 200 1 = rIL_w20GeometryArithmetic7045_73 := by decide +kernel
private theorem w20GeometryArithmetic7045_73_0 : pluckerChunk 90 26 26 11 116 13 13 cML_w20GeometryArithmetic7045_73 rIL_w20GeometryArithmetic7045_73 192 26 116 0 0 = (113683, 1803809) := by decide +kernel
private theorem w20GeometryArithmetic7045_73_1 : pluckerChunk 90 26 26 11 116 13 13 cML_w20GeometryArithmetic7045_73 rIL_w20GeometryArithmetic7045_73 192 26 90 113683 1803809 = (356651, 8694540) := by decide +kernel
private theorem w20GeometryArithmetic7045_73_2 : pluckerChunk 90 26 26 11 116 13 13 cML_w20GeometryArithmetic7045_73 rIL_w20GeometryArithmetic7045_73 192 26 64 356651 8694540 = (469803, 14721152) := by decide +kernel
private theorem w20GeometryArithmetic7045_73_3 : pluckerChunk 90 26 26 11 116 13 13 cML_w20GeometryArithmetic7045_73 rIL_w20GeometryArithmetic7045_73 192 26 38 469803 14721152 = (480138, 15484954) := by decide +kernel
private theorem w20GeometryArithmetic7045_73_4 : pluckerChunk 90 26 26 11 116 13 13 cML_w20GeometryArithmetic7045_73 rIL_w20GeometryArithmetic7045_73 192 26 12 480138 15484954 = (480138, 15484954) := by decide +kernel
private theorem w20GeometryArithmetic7045_73_5 : pluckerChunk 90 26 26 11 116 13 13 cML_w20GeometryArithmetic7045_73 rIL_w20GeometryArithmetic7045_73 192 12 0 480138 15484954 = (480138, 15484954) := by decide +kernel
theorem w20GeometryArithmetic7045_73 : pluckerUGFast 90 26 26 11 116 13 = (480138, 15484954) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_73 root_w20GeometryArithmetic7045_73 cm_w20GeometryArithmetic7045_73 rl_w20GeometryArithmetic7045_73
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_73_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_73_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_73_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_73_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_73_4]
  exact w20GeometryArithmetic7045_73_5

private theorem w20GeometryArithmetic7045_74_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem w20GeometryArithmetic7045_74_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
theorem w20GeometryArithmetic7045_74 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_74_0]
  exact w20GeometryArithmetic7045_74_1

private def cML_w20GeometryArithmetic7045_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_75 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_w20GeometryArithmetic7045_75 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_75 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_75 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w20GeometryArithmetic7045_75 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_75 : buildRInf 5 192 200 1 = rIL_w20GeometryArithmetic7045_75 := by decide +kernel
private theorem w20GeometryArithmetic7045_75_0 : pluckerChunk 89 26 26 11 115 5 13 cML_w20GeometryArithmetic7045_75 rIL_w20GeometryArithmetic7045_75 192 26 115 0 0 = (125765, 988880) := by decide +kernel
private theorem w20GeometryArithmetic7045_75_1 : pluckerChunk 89 26 26 11 115 5 13 cML_w20GeometryArithmetic7045_75 rIL_w20GeometryArithmetic7045_75 192 26 89 125765 988880 = (410113, 6455223) := by decide +kernel
private theorem w20GeometryArithmetic7045_75_2 : pluckerChunk 89 26 26 11 115 5 13 cML_w20GeometryArithmetic7045_75 rIL_w20GeometryArithmetic7045_75 192 26 63 410113 6455223 = (565905, 13328895) := by decide +kernel
private theorem w20GeometryArithmetic7045_75_3 : pluckerChunk 89 26 26 11 115 5 13 cML_w20GeometryArithmetic7045_75 rIL_w20GeometryArithmetic7045_75 192 26 37 565905 13328895 = (600085, 15588519) := by decide +kernel
private theorem w20GeometryArithmetic7045_75_4 : pluckerChunk 89 26 26 11 115 5 13 cML_w20GeometryArithmetic7045_75 rIL_w20GeometryArithmetic7045_75 192 26 11 600085 15588519 = (600085, 15588519) := by decide +kernel
private theorem w20GeometryArithmetic7045_75_5 : pluckerChunk 89 26 26 11 115 5 13 cML_w20GeometryArithmetic7045_75 rIL_w20GeometryArithmetic7045_75 192 11 0 600085 15588519 = (600085, 15588519) := by decide +kernel
theorem w20GeometryArithmetic7045_75 : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_75 root_w20GeometryArithmetic7045_75 cm_w20GeometryArithmetic7045_75 rl_w20GeometryArithmetic7045_75
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_75_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_75_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_75_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_75_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_75_4]
  exact w20GeometryArithmetic7045_75_5

private def cML_w20GeometryArithmetic7045_76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w20GeometryArithmetic7045_76 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_76 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_76 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w20GeometryArithmetic7045_76 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_76 : buildRInf 13 192 200 1 = rIL_w20GeometryArithmetic7045_76 := by decide +kernel
private theorem w20GeometryArithmetic7045_76_0 : pluckerChunk 89 26 26 11 115 13 13 cML_w20GeometryArithmetic7045_76 rIL_w20GeometryArithmetic7045_76 192 26 115 0 0 = (111957, 1776496) := by decide +kernel
private theorem w20GeometryArithmetic7045_76_1 : pluckerChunk 89 26 26 11 115 13 13 cML_w20GeometryArithmetic7045_76 rIL_w20GeometryArithmetic7045_76 192 26 89 111957 1776496 = (349933, 8520819) := by decide +kernel
private theorem w20GeometryArithmetic7045_76_2 : pluckerChunk 89 26 26 11 115 13 13 cML_w20GeometryArithmetic7045_76 rIL_w20GeometryArithmetic7045_76 192 26 63 349933 8520819 = (458094, 14271260) := by decide +kernel
private theorem w20GeometryArithmetic7045_76_3 : pluckerChunk 89 26 26 11 115 13 13 cML_w20GeometryArithmetic7045_76 rIL_w20GeometryArithmetic7045_76 192 26 37 458094 14271260 = (466668, 14903505) := by decide +kernel
private theorem w20GeometryArithmetic7045_76_4 : pluckerChunk 89 26 26 11 115 13 13 cML_w20GeometryArithmetic7045_76 rIL_w20GeometryArithmetic7045_76 192 26 11 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem w20GeometryArithmetic7045_76_5 : pluckerChunk 89 26 26 11 115 13 13 cML_w20GeometryArithmetic7045_76 rIL_w20GeometryArithmetic7045_76 192 11 0 466668 14903505 = (466668, 14903505) := by decide +kernel
theorem w20GeometryArithmetic7045_76 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_76 root_w20GeometryArithmetic7045_76 cm_w20GeometryArithmetic7045_76 rl_w20GeometryArithmetic7045_76
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_76_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_76_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_76_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_76_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_76_4]
  exact w20GeometryArithmetic7045_76_5

private def cML_w20GeometryArithmetic7045_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w20GeometryArithmetic7045_77 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w20GeometryArithmetic7045_77 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_77 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_77 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w20GeometryArithmetic7045_77 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_77 : buildRInf 5 234 200 1 = rIL_w20GeometryArithmetic7045_77 := by decide +kernel
private theorem w20GeometryArithmetic7045_77_0 : pluckerChunk 97 29 29 12 126 5 15 cML_w20GeometryArithmetic7045_77 rIL_w20GeometryArithmetic7045_77 234 26 129 0 0 = (139825, 1097410) := by decide +kernel
private theorem w20GeometryArithmetic7045_77_1 : pluckerChunk 97 29 29 12 126 5 15 cML_w20GeometryArithmetic7045_77 rIL_w20GeometryArithmetic7045_77 234 26 103 139825 1097410 = (536192, 7854127) := by decide +kernel
private theorem w20GeometryArithmetic7045_77_2 : pluckerChunk 97 29 29 12 126 5 15 cML_w20GeometryArithmetic7045_77 rIL_w20GeometryArithmetic7045_77 234 26 77 536192 7854127 = (784492, 18137426) := by decide +kernel
private theorem w20GeometryArithmetic7045_77_3 : pluckerChunk 97 29 29 12 126 5 15 cML_w20GeometryArithmetic7045_77 rIL_w20GeometryArithmetic7045_77 234 26 51 784492 18137426 = (875834, 24107341) := by decide +kernel
private theorem w20GeometryArithmetic7045_77_4 : pluckerChunk 97 29 29 12 126 5 15 cML_w20GeometryArithmetic7045_77 rIL_w20GeometryArithmetic7045_77 234 26 25 875834 24107341 = (878729, 24355902) := by decide +kernel
private theorem w20GeometryArithmetic7045_77_5 : pluckerChunk 97 29 29 12 126 5 15 cML_w20GeometryArithmetic7045_77 rIL_w20GeometryArithmetic7045_77 234 25 0 878729 24355902 = (878729, 24355902) := by decide +kernel
theorem w20GeometryArithmetic7045_77 : pluckerUGFast 97 29 29 12 126 5 = (878729, 24355902) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_77 root_w20GeometryArithmetic7045_77 cm_w20GeometryArithmetic7045_77 rl_w20GeometryArithmetic7045_77
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_77_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_77_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_77_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_77_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_77_4]
  exact w20GeometryArithmetic7045_77_5

end Koala7000.MiddleBanks

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w20GeometryArithmetic7045_78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w20GeometryArithmetic7045_78 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_w20GeometryArithmetic7045_78 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_78 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_78 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_w20GeometryArithmetic7045_78 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_78 : buildRInf 17 234 200 1 = rIL_w20GeometryArithmetic7045_78 := by decide +kernel
private theorem w20GeometryArithmetic7045_78_0 : pluckerChunk 97 29 29 12 126 17 15 cML_w20GeometryArithmetic7045_78 rIL_w20GeometryArithmetic7045_78 234 26 129 0 0 = (119077, 2364214) := by decide +kernel
private theorem w20GeometryArithmetic7045_78_1 : pluckerChunk 97 29 29 12 126 17 15 cML_w20GeometryArithmetic7045_78 rIL_w20GeometryArithmetic7045_78 234 26 103 119077 2364214 = (434755, 11915125) := by decide +kernel
private theorem w20GeometryArithmetic7045_78_2 : pluckerChunk 97 29 29 12 126 17 15 cML_w20GeometryArithmetic7045_78 rIL_w20GeometryArithmetic7045_78 234 26 77 434755 11915125 = (597619, 20882980) := by decide +kernel
private theorem w20GeometryArithmetic7045_78_3 : pluckerChunk 97 29 29 12 126 17 15 cML_w20GeometryArithmetic7045_78 rIL_w20GeometryArithmetic7045_78 234 26 51 597619 20882980 = (621820, 22734559) := by decide +kernel
private theorem w20GeometryArithmetic7045_78_4 : pluckerChunk 97 29 29 12 126 17 15 cML_w20GeometryArithmetic7045_78 rIL_w20GeometryArithmetic7045_78 234 26 25 621820 22734559 = (621820, 22734559) := by decide +kernel
private theorem w20GeometryArithmetic7045_78_5 : pluckerChunk 97 29 29 12 126 17 15 cML_w20GeometryArithmetic7045_78 rIL_w20GeometryArithmetic7045_78 234 25 0 621820 22734559 = (621820, 22734559) := by decide +kernel
theorem w20GeometryArithmetic7045_78 : pluckerUGFast 97 29 29 12 126 17 = (621820, 22734559) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_78 root_w20GeometryArithmetic7045_78 cm_w20GeometryArithmetic7045_78 rl_w20GeometryArithmetic7045_78
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_78_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_78_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_78_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_78_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_78_4]
  exact w20GeometryArithmetic7045_78_5

private theorem w20GeometryArithmetic7045_79_0 : triRankChunk 61 24 24 10 70 14 0 = 187824 := by decide +kernel
private theorem w20GeometryArithmetic7045_79_1 : triRankChunk 61 24 24 10 14 0 187824 = 216039 := by decide +kernel
theorem w20GeometryArithmetic7045_79 : triRankFastB 61 83 24 24 10 = 216039 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_79_0]
  exact w20GeometryArithmetic7045_79_1

private def cML_w20GeometryArithmetic7045_80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w20GeometryArithmetic7045_80 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w20GeometryArithmetic7045_80 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_80 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_80 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w20GeometryArithmetic7045_80 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_80 : buildRInf 4 165 200 1 = rIL_w20GeometryArithmetic7045_80 := by decide +kernel
private theorem w20GeometryArithmetic7045_80_0 : pluckerChunk 83 24 24 10 107 4 12 cML_w20GeometryArithmetic7045_80 rIL_w20GeometryArithmetic7045_80 165 26 105 0 0 = (115723, 802822) := by decide +kernel
private theorem w20GeometryArithmetic7045_80_1 : pluckerChunk 83 24 24 10 107 4 12 cML_w20GeometryArithmetic7045_80 rIL_w20GeometryArithmetic7045_80 165 26 79 115723 802822 = (336608, 5121620) := by decide +kernel
private theorem w20GeometryArithmetic7045_80_2 : pluckerChunk 83 24 24 10 107 4 12 cML_w20GeometryArithmetic7045_80 rIL_w20GeometryArithmetic7045_80 165 26 53 336608 5121620 = (446679, 9993123) := by decide +kernel
private theorem w20GeometryArithmetic7045_80_3 : pluckerChunk 83 24 24 10 107 4 12 cML_w20GeometryArithmetic7045_80 rIL_w20GeometryArithmetic7045_80 165 26 27 446679 9993123 = (461774, 10974124) := by decide +kernel
private theorem w20GeometryArithmetic7045_80_4 : pluckerChunk 83 24 24 10 107 4 12 cML_w20GeometryArithmetic7045_80 rIL_w20GeometryArithmetic7045_80 165 26 1 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem w20GeometryArithmetic7045_80_5 : pluckerChunk 83 24 24 10 107 4 12 cML_w20GeometryArithmetic7045_80 rIL_w20GeometryArithmetic7045_80 165 1 0 461774 10974124 = (461774, 10974124) := by decide +kernel
theorem w20GeometryArithmetic7045_80 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_80 root_w20GeometryArithmetic7045_80 cm_w20GeometryArithmetic7045_80 rl_w20GeometryArithmetic7045_80
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_80_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_80_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_80_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_80_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_80_4]
  exact w20GeometryArithmetic7045_80_5

private def cML_w20GeometryArithmetic7045_81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w20GeometryArithmetic7045_81 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w20GeometryArithmetic7045_81 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_81 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_81 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_w20GeometryArithmetic7045_81 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_81 : buildRInf 11 165 200 1 = rIL_w20GeometryArithmetic7045_81 := by decide +kernel
private theorem w20GeometryArithmetic7045_81_0 : pluckerChunk 83 24 24 10 107 11 12 cML_w20GeometryArithmetic7045_81 rIL_w20GeometryArithmetic7045_81 165 26 105 0 0 = (103736, 1449203) := by decide +kernel
private theorem w20GeometryArithmetic7045_81_1 : pluckerChunk 83 24 24 10 107 11 12 cML_w20GeometryArithmetic7045_81 rIL_w20GeometryArithmetic7045_81 165 26 79 103736 1449203 = (287832, 6596462) := by decide +kernel
private theorem w20GeometryArithmetic7045_81_2 : pluckerChunk 83 24 24 10 107 11 12 cML_w20GeometryArithmetic7045_81 rIL_w20GeometryArithmetic7045_81 165 26 53 287832 6596462 = (360466, 10390803) := by decide +kernel
private theorem w20GeometryArithmetic7045_81_3 : pluckerChunk 83 24 24 10 107 11 12 cML_w20GeometryArithmetic7045_81 rIL_w20GeometryArithmetic7045_81 165 26 27 360466 10390803 = (362671, 10550991) := by decide +kernel
private theorem w20GeometryArithmetic7045_81_4 : pluckerChunk 83 24 24 10 107 11 12 cML_w20GeometryArithmetic7045_81 rIL_w20GeometryArithmetic7045_81 165 26 1 362671 10550991 = (362671, 10550991) := by decide +kernel
private theorem w20GeometryArithmetic7045_81_5 : pluckerChunk 83 24 24 10 107 11 12 cML_w20GeometryArithmetic7045_81 rIL_w20GeometryArithmetic7045_81 165 1 0 362671 10550991 = (362671, 10550991) := by decide +kernel
theorem w20GeometryArithmetic7045_81 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_81 root_w20GeometryArithmetic7045_81 cm_w20GeometryArithmetic7045_81 rl_w20GeometryArithmetic7045_81
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_81_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_81_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_81_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_81_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_81_4]
  exact w20GeometryArithmetic7045_81_5

private def cML_w20GeometryArithmetic7045_82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_82 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w20GeometryArithmetic7045_82 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_82 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_82 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w20GeometryArithmetic7045_82 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_82 : buildRInf 4 192 200 1 = rIL_w20GeometryArithmetic7045_82 := by decide +kernel
private theorem w20GeometryArithmetic7045_82_0 : pluckerChunk 90 26 26 11 116 4 13 cML_w20GeometryArithmetic7045_82 rIL_w20GeometryArithmetic7045_82 192 26 116 0 0 = (129217, 886673) := by decide +kernel
private theorem w20GeometryArithmetic7045_82_1 : pluckerChunk 90 26 26 11 116 4 13 cML_w20GeometryArithmetic7045_82 rIL_w20GeometryArithmetic7045_82 192 26 90 129217 886673 = (425857, 6172002) := by decide +kernel
private theorem w20GeometryArithmetic7045_82_2 : pluckerChunk 90 26 26 11 116 4 13 cML_w20GeometryArithmetic7045_82 rIL_w20GeometryArithmetic7045_82 192 26 64 425857 6172002 = (594675, 13362224) := by decide +kernel
private theorem w20GeometryArithmetic7045_82_3 : pluckerChunk 90 26 26 11 116 4 13 cML_w20GeometryArithmetic7045_82 rIL_w20GeometryArithmetic7045_82 192 26 38 594675 13362224 = (638897, 16243544) := by decide +kernel
private theorem w20GeometryArithmetic7045_82_4 : pluckerChunk 90 26 26 11 116 4 13 cML_w20GeometryArithmetic7045_82 rIL_w20GeometryArithmetic7045_82 192 26 12 638897 16243544 = (638947, 16247891) := by decide +kernel
private theorem w20GeometryArithmetic7045_82_5 : pluckerChunk 90 26 26 11 116 4 13 cML_w20GeometryArithmetic7045_82 rIL_w20GeometryArithmetic7045_82 192 12 0 638947 16247891 = (638947, 16247891) := by decide +kernel
theorem w20GeometryArithmetic7045_82 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_82 root_w20GeometryArithmetic7045_82 cm_w20GeometryArithmetic7045_82 rl_w20GeometryArithmetic7045_82
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_82_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_82_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_82_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_82_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_82_4]
  exact w20GeometryArithmetic7045_82_5

private def cML_w20GeometryArithmetic7045_83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_83 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191]
private theorem cMF_w20GeometryArithmetic7045_83 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_83 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_83 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w20GeometryArithmetic7045_83 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_83 : buildRInf 14 192 200 1 = rIL_w20GeometryArithmetic7045_83 := by decide +kernel
private theorem w20GeometryArithmetic7045_83_0 : pluckerChunk 90 26 26 11 116 14 13 cML_w20GeometryArithmetic7045_83 rIL_w20GeometryArithmetic7045_83 192 26 116 0 0 = (111957, 1888453) := by decide +kernel
private theorem w20GeometryArithmetic7045_83_1 : pluckerChunk 90 26 26 11 116 14 13 cML_w20GeometryArithmetic7045_83 rIL_w20GeometryArithmetic7045_83 192 26 90 111957 1888453 = (349859, 8872331) := by decide +kernel
private theorem w20GeometryArithmetic7045_83_2 : pluckerChunk 90 26 26 11 116 14 13 cML_w20GeometryArithmetic7045_83 rIL_w20GeometryArithmetic7045_83 192 26 64 349859 8872331 = (457942, 14728645) := by decide +kernel
private theorem w20GeometryArithmetic7045_83_3 : pluckerChunk 90 26 26 11 116 14 13 cML_w20GeometryArithmetic7045_83 rIL_w20GeometryArithmetic7045_83 192 26 38 457942 14728645 = (466475, 15366545) := by decide +kernel
private theorem w20GeometryArithmetic7045_83_4 : pluckerChunk 90 26 26 11 116 14 13 cML_w20GeometryArithmetic7045_83 rIL_w20GeometryArithmetic7045_83 192 26 12 466475 15366545 = (466475, 15366545) := by decide +kernel
private theorem w20GeometryArithmetic7045_83_5 : pluckerChunk 90 26 26 11 116 14 13 cML_w20GeometryArithmetic7045_83 rIL_w20GeometryArithmetic7045_83 192 12 0 466475 15366545 = (466475, 15366545) := by decide +kernel
theorem w20GeometryArithmetic7045_83 : pluckerUGFast 90 26 26 11 116 14 = (466475, 15366545) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_83 root_w20GeometryArithmetic7045_83 cm_w20GeometryArithmetic7045_83 rl_w20GeometryArithmetic7045_83
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_83_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_83_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_83_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_83_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_83_4]
  exact w20GeometryArithmetic7045_83_5

end Koala7000.MiddleBanks

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w20GeometryArithmetic7045_84_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem w20GeometryArithmetic7045_84_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
theorem w20GeometryArithmetic7045_84 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_84_0]
  exact w20GeometryArithmetic7045_84_1

private def cML_w20GeometryArithmetic7045_85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w20GeometryArithmetic7045_85 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w20GeometryArithmetic7045_85 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_85 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_85 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w20GeometryArithmetic7045_85 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_85 : buildRInf 4 180 200 1 = rIL_w20GeometryArithmetic7045_85 := by decide +kernel
private theorem w20GeometryArithmetic7045_85_0 : pluckerChunk 86 25 25 11 111 4 13 cML_w20GeometryArithmetic7045_85 rIL_w20GeometryArithmetic7045_85 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem w20GeometryArithmetic7045_85_1 : pluckerChunk 86 25 25 11 111 4 13 cML_w20GeometryArithmetic7045_85 rIL_w20GeometryArithmetic7045_85 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem w20GeometryArithmetic7045_85_2 : pluckerChunk 86 25 25 11 111 4 13 cML_w20GeometryArithmetic7045_85 rIL_w20GeometryArithmetic7045_85 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem w20GeometryArithmetic7045_85_3 : pluckerChunk 86 25 25 11 111 4 13 cML_w20GeometryArithmetic7045_85 rIL_w20GeometryArithmetic7045_85 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem w20GeometryArithmetic7045_85_4 : pluckerChunk 86 25 25 11 111 4 13 cML_w20GeometryArithmetic7045_85 rIL_w20GeometryArithmetic7045_85 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem w20GeometryArithmetic7045_85_5 : pluckerChunk 86 25 25 11 111 4 13 cML_w20GeometryArithmetic7045_85 rIL_w20GeometryArithmetic7045_85 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
theorem w20GeometryArithmetic7045_85 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_85 root_w20GeometryArithmetic7045_85 cm_w20GeometryArithmetic7045_85 rl_w20GeometryArithmetic7045_85
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_85_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_85_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_85_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_85_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_85_4]
  exact w20GeometryArithmetic7045_85_5

private def cML_w20GeometryArithmetic7045_86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w20GeometryArithmetic7045_86 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168]
private theorem cMF_w20GeometryArithmetic7045_86 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_86 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_86 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w20GeometryArithmetic7045_86 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_86 : buildRInf 13 180 200 1 = rIL_w20GeometryArithmetic7045_86 := by decide +kernel
private theorem w20GeometryArithmetic7045_86_0 : pluckerChunk 86 25 25 11 111 13 13 cML_w20GeometryArithmetic7045_86 rIL_w20GeometryArithmetic7045_86 180 26 110 0 0 = (106779, 1694557) := by decide +kernel
private theorem w20GeometryArithmetic7045_86_1 : pluckerChunk 86 25 25 11 111 13 13 cML_w20GeometryArithmetic7045_86 rIL_w20GeometryArithmetic7045_86 180 26 84 106779 1694557 = (314239, 7729673) := by decide +kernel
private theorem w20GeometryArithmetic7045_86_2 : pluckerChunk 86 25 25 11 111 13 13 cML_w20GeometryArithmetic7045_86 rIL_w20GeometryArithmetic7045_86 180 26 58 314239 7729673 = (400052, 12326258) := by decide +kernel
private theorem w20GeometryArithmetic7045_86_3 : pluckerChunk 86 25 25 11 111 13 13 cML_w20GeometryArithmetic7045_86 rIL_w20GeometryArithmetic7045_86 180 26 32 400052 12326258 = (403767, 12601065) := by decide +kernel
private theorem w20GeometryArithmetic7045_86_4 : pluckerChunk 86 25 25 11 111 13 13 cML_w20GeometryArithmetic7045_86 rIL_w20GeometryArithmetic7045_86 180 26 6 403767 12601065 = (403767, 12601065) := by decide +kernel
private theorem w20GeometryArithmetic7045_86_5 : pluckerChunk 86 25 25 11 111 13 13 cML_w20GeometryArithmetic7045_86 rIL_w20GeometryArithmetic7045_86 180 6 0 403767 12601065 = (403767, 12601065) := by decide +kernel
theorem w20GeometryArithmetic7045_86 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_86 root_w20GeometryArithmetic7045_86 cm_w20GeometryArithmetic7045_86 rl_w20GeometryArithmetic7045_86
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_86_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_86_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_86_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_86_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_86_4]
  exact w20GeometryArithmetic7045_86_5

private theorem w20GeometryArithmetic7045_87_0 : triRankChunk 61 24 24 10 70 15 0 = 182655 := by decide +kernel
private theorem w20GeometryArithmetic7045_87_1 : triRankChunk 61 24 24 10 15 0 182655 = 216040 := by decide +kernel
theorem w20GeometryArithmetic7045_87 : triRankFastB 61 84 24 24 10 = 216040 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_87_0]
  exact w20GeometryArithmetic7045_87_1

private def cML_w20GeometryArithmetic7045_88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w20GeometryArithmetic7045_88 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w20GeometryArithmetic7045_88 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_88 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_88 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w20GeometryArithmetic7045_88 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_88 : buildRInf 4 165 200 1 = rIL_w20GeometryArithmetic7045_88 := by decide +kernel
private theorem w20GeometryArithmetic7045_88_0 : pluckerChunk 84 24 24 10 108 4 12 cML_w20GeometryArithmetic7045_88 rIL_w20GeometryArithmetic7045_88 165 26 106 0 0 = (117428, 814589) := by decide +kernel
private theorem w20GeometryArithmetic7045_88_1 : pluckerChunk 84 24 24 10 108 4 12 cML_w20GeometryArithmetic7045_88 rIL_w20GeometryArithmetic7045_88 165 26 80 117428 814589 = (342603, 5221382) := by decide +kernel
private theorem w20GeometryArithmetic7045_88_2 : pluckerChunk 84 24 24 10 108 4 12 cML_w20GeometryArithmetic7045_88 rIL_w20GeometryArithmetic7045_88 165 26 54 342603 5221382 = (456964, 10291694) := by decide +kernel
private theorem w20GeometryArithmetic7045_88_3 : pluckerChunk 84 24 24 10 108 4 12 cML_w20GeometryArithmetic7045_88 rIL_w20GeometryArithmetic7045_88 165 26 28 456964 10291694 = (474230, 11418164) := by decide +kernel
private theorem w20GeometryArithmetic7045_88_4 : pluckerChunk 84 24 24 10 108 4 12 cML_w20GeometryArithmetic7045_88 rIL_w20GeometryArithmetic7045_88 165 26 2 474230 11418164 = (474230, 11418164) := by decide +kernel
private theorem w20GeometryArithmetic7045_88_5 : pluckerChunk 84 24 24 10 108 4 12 cML_w20GeometryArithmetic7045_88 rIL_w20GeometryArithmetic7045_88 165 2 0 474230 11418164 = (474230, 11418164) := by decide +kernel
theorem w20GeometryArithmetic7045_88 : pluckerUGFast 84 24 24 10 108 4 = (474230, 11418164) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_88 root_w20GeometryArithmetic7045_88 cm_w20GeometryArithmetic7045_88 rl_w20GeometryArithmetic7045_88
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_88_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_88_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_88_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_88_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_88_4]
  exact w20GeometryArithmetic7045_88_5

private def cML_w20GeometryArithmetic7045_89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w20GeometryArithmetic7045_89 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_w20GeometryArithmetic7045_89 : cFastB 24 24 10 108 24 24 = 165 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_89 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_89 : buildCMid 24 24 10 108 (nmin (84 + 1) 24) 0 = cML_w20GeometryArithmetic7045_89 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_89 : buildRInf 12 165 200 1 = rIL_w20GeometryArithmetic7045_89 := by decide +kernel
private theorem w20GeometryArithmetic7045_89_0 : pluckerChunk 84 24 24 10 108 12 12 cML_w20GeometryArithmetic7045_89 rIL_w20GeometryArithmetic7045_89 165 26 106 0 0 = (103733, 1553071) := by decide +kernel
private theorem w20GeometryArithmetic7045_89_1 : pluckerChunk 84 24 24 10 108 12 12 cML_w20GeometryArithmetic7045_89 rIL_w20GeometryArithmetic7045_89 165 26 80 103733 1553071 = (287698, 6886703) := by decide +kernel
private theorem w20GeometryArithmetic7045_89_2 : pluckerChunk 84 24 24 10 108 12 12 cML_w20GeometryArithmetic7045_89 rIL_w20GeometryArithmetic7045_89 165 26 54 287698 6886703 = (360202, 10749149) := by decide +kernel
private theorem w20GeometryArithmetic7045_89_3 : pluckerChunk 84 24 24 10 108 12 12 cML_w20GeometryArithmetic7045_89 rIL_w20GeometryArithmetic7045_89 165 26 28 360202 10749149 = (362366, 10908618) := by decide +kernel
private theorem w20GeometryArithmetic7045_89_4 : pluckerChunk 84 24 24 10 108 12 12 cML_w20GeometryArithmetic7045_89 rIL_w20GeometryArithmetic7045_89 165 26 2 362366 10908618 = (362366, 10908618) := by decide +kernel
private theorem w20GeometryArithmetic7045_89_5 : pluckerChunk 84 24 24 10 108 12 12 cML_w20GeometryArithmetic7045_89 rIL_w20GeometryArithmetic7045_89 165 2 0 362366 10908618 = (362366, 10908618) := by decide +kernel
theorem w20GeometryArithmetic7045_89 : pluckerUGFast 84 24 24 10 108 12 = (362366, 10908618) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_89 root_w20GeometryArithmetic7045_89 cm_w20GeometryArithmetic7045_89 rl_w20GeometryArithmetic7045_89
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_89_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_89_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_89_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_89_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_89_4]
  exact w20GeometryArithmetic7045_89_5

end Koala7000.MiddleBanks

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w20GeometryArithmetic7045_90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_90 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w20GeometryArithmetic7045_90 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_90 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_90 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w20GeometryArithmetic7045_90 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_90 : buildRInf 15 192 200 1 = rIL_w20GeometryArithmetic7045_90 := by decide +kernel
private theorem w20GeometryArithmetic7045_90_0 : pluckerChunk 90 26 26 11 116 15 13 cML_w20GeometryArithmetic7045_90 rIL_w20GeometryArithmetic7045_90 192 26 116 0 0 = (110231, 1969645) := by decide +kernel
private theorem w20GeometryArithmetic7045_90_1 : pluckerChunk 90 26 26 11 116 15 13 cML_w20GeometryArithmetic7045_90 rIL_w20GeometryArithmetic7045_90 192 26 90 110231 1969645 = (343116, 9035459) := by decide +kernel
private theorem w20GeometryArithmetic7045_90_2 : pluckerChunk 90 26 26 11 116 15 13 cML_w20GeometryArithmetic7045_90 rIL_w20GeometryArithmetic7045_90 192 26 64 343116 9035459 = (446185, 14713006) := by decide +kernel
private theorem w20GeometryArithmetic7045_90_3 : pluckerChunk 90 26 26 11 116 15 13 cML_w20GeometryArithmetic7045_90 rIL_w20GeometryArithmetic7045_90 192 26 38 446185 14713006 = (453136, 15238607) := by decide +kernel
private theorem w20GeometryArithmetic7045_90_4 : pluckerChunk 90 26 26 11 116 15 13 cML_w20GeometryArithmetic7045_90 rIL_w20GeometryArithmetic7045_90 192 26 12 453136 15238607 = (453136, 15238607) := by decide +kernel
private theorem w20GeometryArithmetic7045_90_5 : pluckerChunk 90 26 26 11 116 15 13 cML_w20GeometryArithmetic7045_90 rIL_w20GeometryArithmetic7045_90 192 12 0 453136 15238607 = (453136, 15238607) := by decide +kernel
theorem w20GeometryArithmetic7045_90 : pluckerUGFast 90 26 26 11 116 15 = (453136, 15238607) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_90 root_w20GeometryArithmetic7045_90 cm_w20GeometryArithmetic7045_90 rl_w20GeometryArithmetic7045_90
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_90_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_90_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_90_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_90_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_90_4]
  exact w20GeometryArithmetic7045_90_5

private def cML_w20GeometryArithmetic7045_91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_91 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w20GeometryArithmetic7045_91 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_91 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_91 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w20GeometryArithmetic7045_91 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_91 : buildRInf 4 192 200 1 = rIL_w20GeometryArithmetic7045_91 := by decide +kernel
private theorem w20GeometryArithmetic7045_91_0 : pluckerChunk 89 26 26 11 115 4 13 cML_w20GeometryArithmetic7045_91 rIL_w20GeometryArithmetic7045_91 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem w20GeometryArithmetic7045_91_1 : pluckerChunk 89 26 26 11 115 4 13 cML_w20GeometryArithmetic7045_91 rIL_w20GeometryArithmetic7045_91 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem w20GeometryArithmetic7045_91_2 : pluckerChunk 89 26 26 11 115 4 13 cML_w20GeometryArithmetic7045_91 rIL_w20GeometryArithmetic7045_91 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem w20GeometryArithmetic7045_91_3 : pluckerChunk 89 26 26 11 115 4 13 cML_w20GeometryArithmetic7045_91 rIL_w20GeometryArithmetic7045_91 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem w20GeometryArithmetic7045_91_4 : pluckerChunk 89 26 26 11 115 4 13 cML_w20GeometryArithmetic7045_91 rIL_w20GeometryArithmetic7045_91 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem w20GeometryArithmetic7045_91_5 : pluckerChunk 89 26 26 11 115 4 13 cML_w20GeometryArithmetic7045_91 rIL_w20GeometryArithmetic7045_91 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
theorem w20GeometryArithmetic7045_91 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_91 root_w20GeometryArithmetic7045_91 cm_w20GeometryArithmetic7045_91 rl_w20GeometryArithmetic7045_91
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_91_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_91_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_91_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_91_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_91_4]
  exact w20GeometryArithmetic7045_91_5

private def cML_w20GeometryArithmetic7045_92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_92 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w20GeometryArithmetic7045_92 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_92 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_92 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_w20GeometryArithmetic7045_92 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_92 : buildRInf 15 192 200 1 = rIL_w20GeometryArithmetic7045_92 := by decide +kernel
private theorem w20GeometryArithmetic7045_92_0 : pluckerChunk 89 26 26 11 115 15 13 cML_w20GeometryArithmetic7045_92 rIL_w20GeometryArithmetic7045_92 192 26 115 0 0 = (108505, 1938880) := by decide +kernel
private theorem w20GeometryArithmetic7045_92_1 : pluckerChunk 89 26 26 11 115 15 13 cML_w20GeometryArithmetic7045_92 rIL_w20GeometryArithmetic7045_92 192 26 89 108505 1938880 = (336398, 8848203) := by decide +kernel
private theorem w20GeometryArithmetic7045_92_2 : pluckerChunk 89 26 26 11 115 15 13 cML_w20GeometryArithmetic7045_92 rIL_w20GeometryArithmetic7045_92 192 26 63 336398 8848203 = (434486, 14240121) := by decide +kernel
private theorem w20GeometryArithmetic7045_92_3 : pluckerChunk 89 26 26 11 115 15 13 cML_w20GeometryArithmetic7045_92 rIL_w20GeometryArithmetic7045_92 192 26 37 434486 14240121 = (440054, 14660439) := by decide +kernel
private theorem w20GeometryArithmetic7045_92_4 : pluckerChunk 89 26 26 11 115 15 13 cML_w20GeometryArithmetic7045_92 rIL_w20GeometryArithmetic7045_92 192 26 11 440054 14660439 = (440054, 14660439) := by decide +kernel
private theorem w20GeometryArithmetic7045_92_5 : pluckerChunk 89 26 26 11 115 15 13 cML_w20GeometryArithmetic7045_92 rIL_w20GeometryArithmetic7045_92 192 11 0 440054 14660439 = (440054, 14660439) := by decide +kernel
theorem w20GeometryArithmetic7045_92 : pluckerUGFast 89 26 26 11 115 15 = (440054, 14660439) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_92 root_w20GeometryArithmetic7045_92 cm_w20GeometryArithmetic7045_92 rl_w20GeometryArithmetic7045_92
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_92_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_92_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_92_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_92_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_92_4]
  exact w20GeometryArithmetic7045_92_5

private def cML_w20GeometryArithmetic7045_93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w20GeometryArithmetic7045_93 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w20GeometryArithmetic7045_93 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_93 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_93 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_w20GeometryArithmetic7045_93 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_93 : buildRInf 14 180 200 1 = rIL_w20GeometryArithmetic7045_93 := by decide +kernel
private theorem w20GeometryArithmetic7045_93_0 : pluckerChunk 86 25 25 11 111 14 13 cML_w20GeometryArithmetic7045_93 rIL_w20GeometryArithmetic7045_93 180 26 110 0 0 = (105053, 1772297) := by decide +kernel
private theorem w20GeometryArithmetic7045_93_1 : pluckerChunk 86 25 25 11 111 14 13 cML_w20GeometryArithmetic7045_93 rIL_w20GeometryArithmetic7045_93 180 26 84 105053 1772297 = (307806, 7869478) := by decide +kernel
private theorem w20GeometryArithmetic7045_93_2 : pluckerChunk 86 25 25 11 111 14 13 cML_w20GeometryArithmetic7045_93 rIL_w20GeometryArithmetic7045_93 180 26 58 307806 7869478 = (388955, 12286109) := by decide +kernel
private theorem w20GeometryArithmetic7045_93_3 : pluckerChunk 86 25 25 11 111 14 13 cML_w20GeometryArithmetic7045_93 rIL_w20GeometryArithmetic7045_93 180 26 32 388955 12286109 = (391750, 12495459) := by decide +kernel
private theorem w20GeometryArithmetic7045_93_4 : pluckerChunk 86 25 25 11 111 14 13 cML_w20GeometryArithmetic7045_93 rIL_w20GeometryArithmetic7045_93 180 26 6 391750 12495459 = (391750, 12495459) := by decide +kernel
private theorem w20GeometryArithmetic7045_93_5 : pluckerChunk 86 25 25 11 111 14 13 cML_w20GeometryArithmetic7045_93 rIL_w20GeometryArithmetic7045_93 180 6 0 391750 12495459 = (391750, 12495459) := by decide +kernel
theorem w20GeometryArithmetic7045_93 : pluckerUGFast 86 25 25 11 111 14 = (391750, 12495459) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_93 root_w20GeometryArithmetic7045_93 cm_w20GeometryArithmetic7045_93 rl_w20GeometryArithmetic7045_93
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_93_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_93_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_93_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_93_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_93_4]
  exact w20GeometryArithmetic7045_93_5

private def cML_w20GeometryArithmetic7045_94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w20GeometryArithmetic7045_94 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w20GeometryArithmetic7045_94 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_94 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_94 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_w20GeometryArithmetic7045_94 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_94 : buildRInf 16 192 200 1 = rIL_w20GeometryArithmetic7045_94 := by decide +kernel
private theorem w20GeometryArithmetic7045_94_0 : pluckerChunk 90 26 26 11 116 16 13 cML_w20GeometryArithmetic7045_94 rIL_w20GeometryArithmetic7045_94 192 26 116 0 0 = (108505, 2047385) := by decide +kernel
private theorem w20GeometryArithmetic7045_94_1 : pluckerChunk 90 26 26 11 116 16 13 cML_w20GeometryArithmetic7045_94 rIL_w20GeometryArithmetic7045_94 192 26 90 108505 2047385 = (336398, 9184601) := by decide +kernel
private theorem w20GeometryArithmetic7045_94_2 : pluckerChunk 90 26 26 11 116 16 13 cML_w20GeometryArithmetic7045_94 rIL_w20GeometryArithmetic7045_94 192 26 64 336398 9184601 = (434486, 14674607) := by decide +kernel
private theorem w20GeometryArithmetic7045_94_3 : pluckerChunk 90 26 26 11 116 16 13 cML_w20GeometryArithmetic7045_94 rIL_w20GeometryArithmetic7045_94 192 26 38 434486 14674607 = (440054, 15100493) := by decide +kernel
private theorem w20GeometryArithmetic7045_94_4 : pluckerChunk 90 26 26 11 116 16 13 cML_w20GeometryArithmetic7045_94 rIL_w20GeometryArithmetic7045_94 192 26 12 440054 15100493 = (440054, 15100493) := by decide +kernel
private theorem w20GeometryArithmetic7045_94_5 : pluckerChunk 90 26 26 11 116 16 13 cML_w20GeometryArithmetic7045_94 rIL_w20GeometryArithmetic7045_94 192 12 0 440054 15100493 = (440054, 15100493) := by decide +kernel
theorem w20GeometryArithmetic7045_94 : pluckerUGFast 90 26 26 11 116 16 = (440054, 15100493) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_94 root_w20GeometryArithmetic7045_94 cm_w20GeometryArithmetic7045_94 rl_w20GeometryArithmetic7045_94
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_94_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_94_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_94_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_94_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_94_4]
  exact w20GeometryArithmetic7045_94_5

private theorem w20GeometryArithmetic7045_95_0 : triRankChunk 64 25 25 11 70 19 0 = 197434 := by decide +kernel
private theorem w20GeometryArithmetic7045_95_1 : triRankChunk 64 25 25 11 19 0 197434 = 259674 := by decide +kernel
theorem w20GeometryArithmetic7045_95 : triRankFastB 64 88 25 25 11 = 259674 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_95_0]
  exact w20GeometryArithmetic7045_95_1

end Koala7000.MiddleBanks

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w20GeometryArithmetic7045_96 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w20GeometryArithmetic7045_96 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w20GeometryArithmetic7045_96 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_96 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_96 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w20GeometryArithmetic7045_96 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_96 : buildRInf 4 180 200 1 = rIL_w20GeometryArithmetic7045_96 := by decide +kernel
private theorem w20GeometryArithmetic7045_96_0 : pluckerChunk 88 25 25 11 113 4 13 cML_w20GeometryArithmetic7045_96 rIL_w20GeometryArithmetic7045_96 180 26 112 0 0 = (125765, 863115) := by decide +kernel
private theorem w20GeometryArithmetic7045_96_1 : pluckerChunk 88 25 25 11 113 4 13 cML_w20GeometryArithmetic7045_96 rIL_w20GeometryArithmetic7045_96 180 26 86 125765 863115 = (392700, 5834936) := by decide +kernel
private theorem w20GeometryArithmetic7045_96_2 : pluckerChunk 88 25 25 11 113 4 13 cML_w20GeometryArithmetic7045_96 rIL_w20GeometryArithmetic7045_96 180 26 60 392700 5834936 = (539210, 12204026) := by decide +kernel
private theorem w20GeometryArithmetic7045_96_3 : pluckerChunk 88 25 25 11 113 4 13 cML_w20GeometryArithmetic7045_96 rIL_w20GeometryArithmetic7045_96 180 26 34 539210 12204026 = (571660, 14326102) := by decide +kernel
private theorem w20GeometryArithmetic7045_96_4 : pluckerChunk 88 25 25 11 113 4 13 cML_w20GeometryArithmetic7045_96 rIL_w20GeometryArithmetic7045_96 180 26 8 571660 14326102 = (571660, 14326102) := by decide +kernel
private theorem w20GeometryArithmetic7045_96_5 : pluckerChunk 88 25 25 11 113 4 13 cML_w20GeometryArithmetic7045_96 rIL_w20GeometryArithmetic7045_96 180 8 0 571660 14326102 = (571660, 14326102) := by decide +kernel
theorem w20GeometryArithmetic7045_96 : pluckerUGFast 88 25 25 11 113 4 = (571660, 14326102) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_96 root_w20GeometryArithmetic7045_96 cm_w20GeometryArithmetic7045_96 rl_w20GeometryArithmetic7045_96
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_96_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_96_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_96_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_96_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_96_4]
  exact w20GeometryArithmetic7045_96_5

private def cML_w20GeometryArithmetic7045_97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w20GeometryArithmetic7045_97 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w20GeometryArithmetic7045_97 : cFastB 25 25 11 113 25 25 = 180 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_97 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_97 : buildCMid 25 25 11 113 (nmin (88 + 1) 25) 0 = cML_w20GeometryArithmetic7045_97 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_97 : buildRInf 15 180 200 1 = rIL_w20GeometryArithmetic7045_97 := by decide +kernel
private theorem w20GeometryArithmetic7045_97_0 : pluckerChunk 88 25 25 11 113 15 13 cML_w20GeometryArithmetic7045_97 rIL_w20GeometryArithmetic7045_97 180 26 112 0 0 = (106779, 1908115) := by decide +kernel
private theorem w20GeometryArithmetic7045_97_1 : pluckerChunk 88 25 25 11 113 15 13 cML_w20GeometryArithmetic7045_97 rIL_w20GeometryArithmetic7045_97 180 26 86 106779 1908115 = (314211, 8358679) := by decide +kernel
private theorem w20GeometryArithmetic7045_97_2 : pluckerChunk 88 25 25 11 113 15 13 cML_w20GeometryArithmetic7045_97 rIL_w20GeometryArithmetic7045_97 180 26 60 314211 8358679 = (399998, 13125979) := by decide +kernel
private theorem w20GeometryArithmetic7045_97_3 : pluckerChunk 88 25 25 11 113 15 13 cML_w20GeometryArithmetic7045_97 rIL_w20GeometryArithmetic7045_97 180 26 34 399998 13125979 = (403703, 13407484) := by decide +kernel
private theorem w20GeometryArithmetic7045_97_4 : pluckerChunk 88 25 25 11 113 15 13 cML_w20GeometryArithmetic7045_97 rIL_w20GeometryArithmetic7045_97 180 26 8 403703 13407484 = (403703, 13407484) := by decide +kernel
private theorem w20GeometryArithmetic7045_97_5 : pluckerChunk 88 25 25 11 113 15 13 cML_w20GeometryArithmetic7045_97 rIL_w20GeometryArithmetic7045_97 180 8 0 403703 13407484 = (403703, 13407484) := by decide +kernel
theorem w20GeometryArithmetic7045_97 : pluckerUGFast 88 25 25 11 113 15 = (403703, 13407484) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_97 root_w20GeometryArithmetic7045_97 cm_w20GeometryArithmetic7045_97 rl_w20GeometryArithmetic7045_97
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_97_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_97_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_97_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_97_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_97_4]
  exact w20GeometryArithmetic7045_97_5

private theorem w20GeometryArithmetic7045_98_0 : triRankChunk 136 58 58 28 70 116 0 = 491776 := by decide +kernel
private theorem w20GeometryArithmetic7045_98_1 : triRankChunk 136 58 58 28 70 46 491776 = 3986177 := by decide +kernel
private theorem w20GeometryArithmetic7045_98_2 : triRankChunk 136 58 58 28 46 0 3986177 = 5598378 := by decide +kernel
theorem w20GeometryArithmetic7045_98 : triRankFastB 136 185 58 58 28 = 5598378 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_98_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w20GeometryArithmetic7045_98_1]
  exact w20GeometryArithmetic7045_98_2

private def cML_w20GeometryArithmetic7045_99 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w20GeometryArithmetic7045_99 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861]
private theorem cMF_w20GeometryArithmetic7045_99 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_99 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_99 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w20GeometryArithmetic7045_99 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_99 : buildRInf 30 899 200 1 = rIL_w20GeometryArithmetic7045_99 := by decide +kernel
private theorem w20GeometryArithmetic7045_99_0 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 275 0 0 = (248752, 8167340) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_1 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 249 248752 8167340 = (1682964, 58994187) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_2 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 223 1682964 58994187 = (4247056, 173606211) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_3 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 197 4247056 173606211 = (6282687, 315570397) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_4 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 171 6282687 315570397 = (7710594, 452173903) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_5 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 145 7710594 452173903 = (8530777, 551814829) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_6 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 119 8530777 551814829 = (8776451, 587839397) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_7 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 93 8776451 587839397 = (8780118, 588471946) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_8 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 67 8780118 588471946 = (8780118, 588471946) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_9 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 41 8780118 588471946 = (8780118, 588471946) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_10 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 26 15 8780118 588471946 = (8780118, 588471946) := by decide +kernel
private theorem w20GeometryArithmetic7045_99_11 : pluckerChunk 185 58 58 28 243 30 29 cML_w20GeometryArithmetic7045_99 rIL_w20GeometryArithmetic7045_99 899 15 0 8780118 588471946 = (8780118, 588471946) := by decide +kernel
theorem w20GeometryArithmetic7045_99 : pluckerUGFast 185 58 58 28 243 30 = (8780118, 588471946) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_99 root_w20GeometryArithmetic7045_99 cm_w20GeometryArithmetic7045_99 rl_w20GeometryArithmetic7045_99
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_99_10]
  exact w20GeometryArithmetic7045_99_11

private def cML_w20GeometryArithmetic7045_100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w20GeometryArithmetic7045_100 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem cMF_w20GeometryArithmetic7045_100 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_100 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_100 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w20GeometryArithmetic7045_100 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_100 : buildRInf 16 899 200 1 = rIL_w20GeometryArithmetic7045_100 := by decide +kernel
private theorem w20GeometryArithmetic7045_100_0 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 275 0 0 = (272958, 5140218) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_1 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 249 272958 5140218 = (1861506, 39176655) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_2 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 223 1861506 39176655 = (4763298, 125899122) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_3 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 197 4763298 125899122 = (7161702, 255719873) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_4 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 171 7161702 255719873 = (8952387, 399043963) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_5 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 145 8952387 399043963 = (10135348, 524270181) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_6 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 119 10135348 524270181 = (10712370, 600038335) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_7 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 93 10712370 600038335 = (10812062, 615523638) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_8 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 67 10812062 615523638 = (10812062, 615523638) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_9 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 41 10812062 615523638 = (10812062, 615523638) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_10 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 26 15 10812062 615523638 = (10812062, 615523638) := by decide +kernel
private theorem w20GeometryArithmetic7045_100_11 : pluckerChunk 185 58 58 28 243 16 29 cML_w20GeometryArithmetic7045_100 rIL_w20GeometryArithmetic7045_100 899 15 0 10812062 615523638 = (10812062, 615523638) := by decide +kernel
theorem w20GeometryArithmetic7045_100 : pluckerUGFast 185 58 58 28 243 16 = (10812062, 615523638) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_100 root_w20GeometryArithmetic7045_100 cm_w20GeometryArithmetic7045_100 rl_w20GeometryArithmetic7045_100
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_100_10]
  exact w20GeometryArithmetic7045_100_11

private def cML_w20GeometryArithmetic7045_101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w20GeometryArithmetic7045_101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_w20GeometryArithmetic7045_101 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_101 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_101 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w20GeometryArithmetic7045_101 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_101 : buildRInf 41 899 200 1 = rIL_w20GeometryArithmetic7045_101 := by decide +kernel
private theorem w20GeometryArithmetic7045_101_0 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 275 0 0 = (229733, 10070318) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_1 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 249 229733 10070318 = (1542681, 71058030) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_2 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 223 1542681 71058030 = (3856036, 199921150) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_3 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 197 3856036 199921150 = (5634293, 343475496) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_4 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 171 5634293 343475496 = (6804826, 468285714) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_5 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 145 6804826 468285714 = (7368931, 542918538) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_6 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 119 7368931 542918538 = (7452707, 556029462) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_7 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 93 7452707 556029462 = (7452707, 556029462) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_8 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 67 7452707 556029462 = (7452707, 556029462) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_9 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 41 7452707 556029462 = (7452707, 556029462) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_10 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 26 15 7452707 556029462 = (7452707, 556029462) := by decide +kernel
private theorem w20GeometryArithmetic7045_101_11 : pluckerChunk 185 58 58 28 243 41 29 cML_w20GeometryArithmetic7045_101 rIL_w20GeometryArithmetic7045_101 899 15 0 7452707 556029462 = (7452707, 556029462) := by decide +kernel
theorem w20GeometryArithmetic7045_101 : pluckerUGFast 185 58 58 28 243 41 = (7452707, 556029462) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_101 root_w20GeometryArithmetic7045_101 cm_w20GeometryArithmetic7045_101 rl_w20GeometryArithmetic7045_101
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_101_10]
  exact w20GeometryArithmetic7045_101_11

end Koala7000.MiddleBanks

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w20GeometryArithmetic7045_102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_w20GeometryArithmetic7045_102 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877]
private theorem cMF_w20GeometryArithmetic7045_102 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_w20GeometryArithmetic7045_102 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_w20GeometryArithmetic7045_102 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_w20GeometryArithmetic7045_102 := by decide +kernel
private theorem rl_w20GeometryArithmetic7045_102 : buildRInf 7 899 200 1 = rIL_w20GeometryArithmetic7045_102 := by decide +kernel
private theorem w20GeometryArithmetic7045_102_0 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 275 0 0 = (288519, 2836308) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_1 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 249 288519 2836308 = (1976283, 23796942) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_2 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 223 1976283 23796942 = (5121314, 84418822) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_3 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 197 5121314 84418822 = (7840322, 193864702) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_4 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 171 7840322 193864702 = (9956865, 333203070) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_5 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 145 9956865 333203070 = (11465684, 471388182) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_6 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 119 11465684 471388182 = (12366795, 576820480) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_7 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 93 12366795 576820480 = (12700149, 623970513) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_8 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 67 12700149 623970513 = (12727095, 628391483) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_9 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 41 12727095 628391483 = (12727095, 628391483) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_10 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 26 15 12727095 628391483 = (12727095, 628391483) := by decide +kernel
private theorem w20GeometryArithmetic7045_102_11 : pluckerChunk 185 58 58 28 243 7 29 cML_w20GeometryArithmetic7045_102 rIL_w20GeometryArithmetic7045_102 899 15 0 12727095 628391483 = (12727095, 628391483) := by decide +kernel
theorem w20GeometryArithmetic7045_102 : pluckerUGFast 185 58 58 28 243 7 = (12727095, 628391483) := by
  apply pluckerUGFast_of_chunk cMF_w20GeometryArithmetic7045_102 root_w20GeometryArithmetic7045_102 cm_w20GeometryArithmetic7045_102 rl_w20GeometryArithmetic7045_102
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w20GeometryArithmetic7045_102_10]
  exact w20GeometryArithmetic7045_102_11

end Koala7000.MiddleBanks

end BundlePiece17
