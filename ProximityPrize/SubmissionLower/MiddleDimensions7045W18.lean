import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704518 : WindowCert :=
  { lo := 2901, hi := 3000
    ones := ![
    ⟨214,291,94,94,44,2,105819⟩,
    ⟨214,291,94,94,44,2,105819⟩,
    ⟨214,291,94,94,44,2,105819⟩,
    ⟨214,291,94,94,44,2,105819⟩,
    ⟨214,291,94,94,44,2,105819⟩,
    ⟨214,291,94,94,44,2,105819⟩,
    ⟨322,438,143,143,67,7,14205⟩,
    ⟨366,498,162,162,78,9,12377⟩,
    ⟨366,498,162,162,78,10,147901⟩,
    ⟨367,499,162,162,78,3,1781⟩]
    h0 := ⟨49,67,20,20,9,2,99⟩
    h1 := ⟨49,67,20,20,9,2,99⟩
    mI := 0
    skI := ⟨49,196,63,63,29,5,2⟩
    mT := 0
    skT := ⟨49,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨49,229,73,73,35,6,1⟩
  }

private theorem stats_w18_7045_row0 : triStatsFast 291 94 94 44 = (562275, 94582305, 34193535) := by decide +kernel
private theorem rank_w18_7045_row0_0 : triRankChunk 214 94 94 44 70 222 0 = 809123 := by decide +kernel
private theorem rank_w18_7045_row0_1 : triRankChunk 214 94 94 44 70 152 809123 = 6664458 := by decide +kernel
private theorem rank_w18_7045_row0_2 : triRankChunk 214 94 94 44 70 82 6664458 = 22298177 := by decide +kernel
private theorem rank_w18_7045_row0_3 : triRankChunk 214 94 94 44 70 12 22298177 = 34761251 := by decide +kernel
private theorem rank_w18_7045_row0_4 : triRankChunk 214 94 94 44 12 0 34761251 = 34836144 := by decide +kernel
private theorem rank_w18_7045_row0 : triRankFastB 214 291 94 94 44 = 34836144 := by
  apply triRankFastB_of_chunk
  rw [show 291 + 1 = 70 + 222 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row0_0]
  rw [show 222 = 70 + 152 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row0_1]
  rw [show 152 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row0_2]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row0_3]
  exact rank_w18_7045_row0_4
private def cML_ug_w18_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_ug_w18_7045_row0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247]
private theorem cMF_ug_w18_7045_row0 : cFastB 94 94 44 385 94 94 = 2295 := by decide +kernel
private theorem root_ug_w18_7045_row0 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem cm_ug_w18_7045_row0 : buildCMid 94 94 44 385 (nmin (291 + 1) 94) 0 = cML_ug_w18_7045_row0 := by decide +kernel
private theorem rl_ug_w18_7045_row0 : buildRInf 2 2295 200 1 = rIL_ug_w18_7045_row0 := by decide +kernel
private theorem ug_w18_7045_row0_0 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 453 0 0 = (480438, 2317566) := by decide +kernel
private theorem ug_w18_7045_row0_1 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 427 480438 2317566 = (3391866, 23781651) := by decide +kernel
private theorem ug_w18_7045_row0_2 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 401 3391866 23781651 = (10634689, 98156638) := by decide +kernel
private theorem ug_w18_7045_row0_3 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 375 10634689 98156638 = (23177750, 271653442) := by decide +kernel
private theorem ug_w18_7045_row0_4 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 349 23177750 271653442 = (36351327, 593249543) := by decide +kernel
private theorem ug_w18_7045_row0_5 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 323 36351327 593249543 = (48440742, 1102796275) := by decide +kernel
private theorem ug_w18_7045_row0_6 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 297 48440742 1102796275 = (59123710, 1801204631) := by decide +kernel
private theorem ug_w18_7045_row0_7 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 271 59123710 1801204631 = (68267429, 2633474849) := by decide +kernel
private theorem ug_w18_7045_row0_8 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 245 68267429 2633474849 = (75859728, 3520783635) := by decide +kernel
private theorem ug_w18_7045_row0_9 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 219 75859728 3520783635 = (81900607, 4382457149) := by decide +kernel
private theorem ug_w18_7045_row0_10 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 193 81900607 4382457149 = (86390066, 5137821551) := by decide +kernel
private theorem ug_w18_7045_row0_11 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 167 86390066 5137821551 = (89338280, 5708325037) := by decide +kernel
private theorem ug_w18_7045_row0_12 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 141 89338280 5708325037 = (90880444, 6045138207) := by decide +kernel
private theorem ug_w18_7045_row0_13 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 115 90880444 6045138207 = (91376836, 6166065657) := by decide +kernel
private theorem ug_w18_7045_row0_14 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 89 91376836 6166065657 = (91408132, 6174480346) := by decide +kernel
private theorem ug_w18_7045_row0_15 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 63 91408132 6174480346 = (91408132, 6174480346) := by decide +kernel
private theorem ug_w18_7045_row0_16 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 37 91408132 6174480346 = (91408132, 6174480346) := by decide +kernel
private theorem ug_w18_7045_row0_17 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 26 11 91408132 6174480346 = (91408132, 6174480346) := by decide +kernel
private theorem ug_w18_7045_row0_18 : pluckerChunk 291 94 94 44 385 2 47 cML_ug_w18_7045_row0 rIL_ug_w18_7045_row0 2295 11 0 91408132 6174480346 = (91408132, 6174480346) := by decide +kernel
private theorem ug_w18_7045_row0 : pluckerUGFast 291 94 94 44 385 2 = (91408132, 6174480346) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_row0 root_ug_w18_7045_row0 cm_ug_w18_7045_row0 rl_ug_w18_7045_row0
  rw [show 94 + 385 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_0]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_1]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_2]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_3]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_4]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_5]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_6]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_7]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_8]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_9]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_10]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_11]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_12]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_13]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_14]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_15]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_16]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row0_17]
  exact ug_w18_7045_row0_18
private theorem w18_7045_row0 : rowCheck 2901 3000 1 ⟨214,291,94,94,44,2,105819⟩ = true :=
  rowCheck_of_vals stats_w18_7045_row0 rank_w18_7045_row0 ug_w18_7045_row0 (by decide +kernel)

private theorem stats_w18_7045_row6 : triStatsFast 438 143 143 67 = (1924230, 487895716, 178185602) := by decide +kernel
private theorem rank_w18_7045_row6_0 : triRankChunk 322 143 143 67 70 369 0 = 1288406 := by decide +kernel
private theorem rank_w18_7045_row6_1 : triRankChunk 322 143 143 67 70 299 1288406 = 9961752 := by decide +kernel
private theorem rank_w18_7045_row6_2 : triRankChunk 322 143 143 67 70 229 9961752 = 34240453 := by decide +kernel
private theorem rank_w18_7045_row6_3 : triRankChunk 322 143 143 67 70 159 34240453 = 81435734 := by decide +kernel
private theorem rank_w18_7045_row6_4 : triRankChunk 322 143 143 67 70 89 81435734 = 148098484 := by decide +kernel
private theorem rank_w18_7045_row6_5 : triRankChunk 322 143 143 67 70 19 148098484 = 178278893 := by decide +kernel
private theorem rank_w18_7045_row6_6 : triRankChunk 322 143 143 67 19 0 178278893 = 178689198 := by decide +kernel
private theorem rank_w18_7045_row6 : triRankFastB 322 438 143 143 67 = 178689198 := by
  apply triRankFastB_of_chunk
  rw [show 438 + 1 = 70 + 369 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row6_0]
  rw [show 369 = 70 + 299 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row6_1]
  rw [show 299 = 70 + 229 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row6_2]
  rw [show 229 = 70 + 159 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row6_3]
  rw [show 159 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row6_4]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row6_5]
  exact rank_w18_7045_row6_6
private def cML_ug_w18_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3025, 3091, 3156, 3220, 3283, 3345, 3406, 3466, 3525, 3583, 3640, 3696, 3751, 3805, 3858, 3910, 3961, 4011, 4060, 4108, 4155, 4201, 4246, 4290, 4333, 4375, 4416, 4456, 4495, 4533, 4570, 4606, 4641, 4675, 4708, 4740, 4771, 4801, 4830, 4858, 4885, 4911, 4936, 4960, 4983, 5005, 5026, 5046, 5065, 5083, 5100, 5116, 5131, 5145, 5158, 5170, 5181, 5191, 5200, 5208, 5215, 5221, 5226, 5230, 5233, 5235]
private def rIL_ug_w18_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206, 4272, 4338, 4405, 4472, 4540, 4608, 4677, 4746, 4816, 4886, 4957, 5028, 5100, 5172]
private theorem cMF_ug_w18_7045_row6 : cFastB 143 143 67 581 143 143 = 5236 := by decide +kernel
private theorem root_ug_w18_7045_row6 : Nat.sqrt 5236 = 72 := by decide +kernel
private theorem cm_ug_w18_7045_row6 : buildCMid 143 143 67 581 (nmin (438 + 1) 143) 0 = cML_ug_w18_7045_row6 := by decide +kernel
private theorem rl_ug_w18_7045_row6 : buildRInf 7 5236 200 1 = rIL_ug_w18_7045_row6 := by decide +kernel
private theorem ug_w18_7045_row6_0 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 698 0 0 = (725956, 7129212) := by decide +kernel
private theorem ug_w18_7045_row6_1 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 672 725956 7129212 = (5202792, 62417139) := by decide +kernel
private theorem ug_w18_7045_row6_2 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 646 5202792 62417139 = (16578809, 235336005) := by decide +kernel
private theorem ug_w18_7045_row6_3 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 620 16578809 235336005 = (37583413, 616780981) := by decide +kernel
private theorem ug_w18_7045_row6_4 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 594 37583413 616780981 = (70527116, 1314999278) := by decide +kernel
private theorem ug_w18_7045_row6_5 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 568 70527116 1314999278 = (115278374, 2449452051) := by decide +kernel
private theorem ug_w18_7045_row6_6 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 542 115278374 2449452051 = (160287634, 4127765298) := by decide +kernel
private theorem ug_w18_7045_row6_7 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 516 160287634 4127765298 = (202932344, 6443070435) := by decide +kernel
private theorem ug_w18_7045_row6_8 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 490 202932344 6443070435 = (242651254, 9439122913) := by decide +kernel
private theorem ug_w18_7045_row6_9 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 464 242651254 9439122913 = (279050196, 13063770977) := by decide +kernel
private theorem ug_w18_7045_row6_10 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 438 279050196 13063770977 = (311942466, 17182889305) := by decide +kernel
private theorem ug_w18_7045_row6_11 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 412 311942466 17182889305 = (341295270, 21619588975) := by decide +kernel
private theorem ug_w18_7045_row6_12 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 386 341295270 21619588975 = (367108538, 26189827037) := by decide +kernel
private theorem ug_w18_7045_row6_13 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 360 367108538 26189827037 = (389382270, 30709547619) := by decide +kernel
private theorem ug_w18_7045_row6_14 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 334 389382270 30709547619 = (408116466, 34994694849) := by decide +kernel
private theorem ug_w18_7045_row6_15 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 308 408116466 34994694849 = (423311126, 38861212855) := by decide +kernel
private theorem ug_w18_7045_row6_16 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 282 423311126 38861212855 = (434967160, 42125314215) := by decide +kernel
private theorem ug_w18_7045_row6_17 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 256 434967160 42125314215 = (443167508, 44629514033) := by decide +kernel
private theorem ug_w18_7045_row6_18 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 230 443167508 44629514033 = (448247440, 46309576517) := by decide +kernel
private theorem ug_w18_7045_row6_19 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 204 448247440 46309576517 = (450778176, 47212366102) := by decide +kernel
private theorem ug_w18_7045_row6_20 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 178 450778176 47212366102 = (451559424, 47512717292) := by decide +kernel
private theorem ug_w18_7045_row6_21 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 152 451559424 47512717292 = (451606640, 47532212427) := by decide +kernel
private theorem ug_w18_7045_row6_22 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 126 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem ug_w18_7045_row6_23 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 100 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem ug_w18_7045_row6_24 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 74 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem ug_w18_7045_row6_25 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 48 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem ug_w18_7045_row6_26 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 26 22 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem ug_w18_7045_row6_27 : pluckerChunk 438 143 143 67 581 7 72 cML_ug_w18_7045_row6 rIL_ug_w18_7045_row6 5236 22 0 451606640 47532212427 = (451606640, 47532212427) := by decide +kernel
private theorem ug_w18_7045_row6 : pluckerUGFast 438 143 143 67 581 7 = (451606640, 47532212427) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_row6 root_ug_w18_7045_row6 cm_ug_w18_7045_row6 rl_ug_w18_7045_row6
  rw [show 143 + 581 = 26 + 698 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_0]
  rw [show 698 = 26 + 672 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_1]
  rw [show 672 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_2]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_3]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_4]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_5]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_6]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_7]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_8]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_9]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_10]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_11]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_12]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_13]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_14]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_15]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_16]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_17]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_18]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_19]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_20]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_21]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_22]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_23]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_24]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_25]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row6_26]
  exact ug_w18_7045_row6_27
private theorem w18_7045_row6 : rowCheck 2901 3000 1 ⟨322,438,143,143,67,7,14205⟩ = true :=
  rowCheck_of_vals stats_w18_7045_row6 rank_w18_7045_row6 ug_w18_7045_row6 (by decide +kernel)

private theorem stats_w18_7045_row7 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w18_7045_row7_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem rank_w18_7045_row7_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem rank_w18_7045_row7_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem rank_w18_7045_row7_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem rank_w18_7045_row7_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem rank_w18_7045_row7_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem rank_w18_7045_row7_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem rank_w18_7045_row7_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
private theorem rank_w18_7045_row7 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row7_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row7_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row7_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row7_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row7_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row7_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row7_6]
  exact rank_w18_7045_row7_7
private def cML_ug_w18_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_ug_w18_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671]
private theorem cMF_ug_w18_7045_row7 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_ug_w18_7045_row7 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_ug_w18_7045_row7 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_ug_w18_7045_row7 := by decide +kernel
private theorem rl_ug_w18_7045_row7 : buildRInf 9 6715 200 1 = rIL_ug_w18_7045_row7 := by decide +kernel
private theorem ug_w18_7045_row7_0 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 796 0 0 = (826238, 9765832) := by decide +kernel
private theorem ug_w18_7045_row7_1 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 770 826238 9765832 = (5942466, 83155713) := by decide +kernel
private theorem ug_w18_7045_row7_2 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 744 5942466 83155713 = (19006689, 307661661) := by decide +kernel
private theorem ug_w18_7045_row7_3 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 718 19006689 307661661 = (43258017, 795778305) := by decide +kernel
private theorem ug_w18_7045_row7_4 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 692 43258017 795778305 = (81516666, 1680931922) := by decide +kernel
private theorem ug_w18_7045_row7_5 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 666 81516666 1680931922 = (136183957, 3113410383) := by decide +kernel
private theorem ug_w18_7045_row7_6 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 640 136183957 3113410383 = (203136670, 5248139448) := by decide +kernel
private theorem ug_w18_7045_row7_7 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 614 203136670 5248139448 = (268223445, 8216972164) := by decide +kernel
private theorem ug_w18_7045_row7_8 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 588 268223445 8216972164 = (330163109, 12136399334) := by decide +kernel
private theorem ug_w18_7045_row7_9 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 562 330163109 12136399334 = (388319792, 17057285446) := by decide +kernel
private theorem ug_w18_7045_row7_10 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 536 388319792 17057285446 = (442245029, 22914466057) := by decide +kernel
private theorem ug_w18_7045_row7_11 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 510 442245029 22914466057 = (491697543, 29546926463) := by decide +kernel
private theorem ug_w18_7045_row7_12 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 484 491697543 29546926463 = (536612010, 36735234564) := by decide +kernel
private theorem ug_w18_7045_row7_13 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 458 536612010 36735234564 = (576987137, 44243627989) := by decide +kernel
private theorem ug_w18_7045_row7_14 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 432 576987137 44243627989 = (612822924, 51836061058) := by decide +kernel
private theorem ug_w18_7045_row7_15 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 406 612822924 51836061058 = (644119371, 59276488091) := by decide +kernel
private theorem ug_w18_7045_row7_16 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 380 644119371 59276488091 = (670876478, 66328863408) := by decide +kernel
private theorem ug_w18_7045_row7_17 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 354 670876478 66328863408 = (693094245, 72757141329) := by decide +kernel
private theorem ug_w18_7045_row7_18 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 328 693094245 72757141329 = (710772711, 78325289044) := by decide +kernel
private theorem ug_w18_7045_row7_19 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 302 710772711 78325289044 = (723960624, 82814576247) := by decide +kernel
private theorem ug_w18_7045_row7_20 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 276 723960624 82814576247 = (732959380, 86106066851) := by decide +kernel
private theorem ug_w18_7045_row7_21 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 250 732959380 86106066851 = (738322608, 88205632103) := by decide +kernel
private theorem ug_w18_7045_row7_22 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 224 738322608 88205632103 = (740832440, 89255621315) := by decide +kernel
private theorem ug_w18_7045_row7_23 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 198 740832440 89255621315 = (741499496, 89554023538) := by decide +kernel
private theorem ug_w18_7045_row7_24 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 172 741499496 89554023538 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7_25 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 146 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7_26 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 120 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7_27 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 94 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7_28 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 68 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7_29 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 42 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7_30 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 26 16 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7_31 : pluckerChunk 498 162 162 78 660 9 81 cML_ug_w18_7045_row7 rIL_ug_w18_7045_row7 6715 16 0 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem ug_w18_7045_row7 : pluckerUGFast 498 162 162 78 660 9 = (741520240, 89563929811) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_row7 root_ug_w18_7045_row7 cm_ug_w18_7045_row7 rl_ug_w18_7045_row7
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row7_30]
  exact ug_w18_7045_row7_31
private theorem w18_7045_row7 : rowCheck 2901 3000 1 ⟨366,498,162,162,78,9,12377⟩ = true :=
  rowCheck_of_vals stats_w18_7045_row7 rank_w18_7045_row7 ug_w18_7045_row7 (by decide +kernel)

private theorem stats_w18_7045_row8 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w18_7045_row8_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem rank_w18_7045_row8_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem rank_w18_7045_row8_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem rank_w18_7045_row8_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem rank_w18_7045_row8_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem rank_w18_7045_row8_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem rank_w18_7045_row8_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem rank_w18_7045_row8_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
private theorem rank_w18_7045_row8 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row8_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row8_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row8_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row8_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row8_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row8_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row8_6]
  exact rank_w18_7045_row8_7
private def cML_ug_w18_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_ug_w18_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091, 5164, 5237, 5311, 5385, 5460, 5535, 5611, 5687, 5764, 5841, 5919, 5997, 6076, 6155, 6235, 6315, 6396, 6477, 6559, 6641]
private theorem cMF_ug_w18_7045_row8 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_ug_w18_7045_row8 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_ug_w18_7045_row8 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_ug_w18_7045_row8 := by decide +kernel
private theorem rl_ug_w18_7045_row8 : buildRInf 10 6715 200 1 = rIL_ug_w18_7045_row8 := by decide +kernel
private theorem ug_w18_7045_row8_0 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 796 0 0 = (824509, 10569915) := by decide +kernel
private theorem ug_w18_7045_row8_1 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 770 824509 10569915 = (5929713, 88907271) := by decide +kernel
private theorem ug_w18_7045_row8_2 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 744 5929713 88907271 = (18964829, 325951179) := by decide +kernel
private theorem ug_w18_7045_row8_3 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 718 18964829 325951179 = (43160179, 837148303) := by decide +kernel
private theorem ug_w18_7045_row8_4 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 692 43160179 837148303 = (81327191, 1758381899) := by decide +kernel
private theorem ug_w18_7045_row8_5 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 666 81327191 1758381899 = (135858398, 3241901759) := by decide +kernel
private theorem ug_w18_7045_row8_6 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 640 135858398 3241901759 = (202621792, 5443530707) := by decide +kernel
private theorem ug_w18_7045_row8_7 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 614 202621792 5443530707 = (267457226, 8493618864) := by decide +kernel
private theorem ug_w18_7045_row8_8 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 588 267457226 8493618864 = (329077746, 12505192629) := by decide +kernel
private theorem ug_w18_7045_row8_9 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 562 329077746 12505192629 = (386862304, 17518194421) := by decide +kernel
private theorem ug_w18_7045_row8_10 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 536 386862304 17518194421 = (440386913, 23455746889) := by decide +kernel
private theorem ug_w18_7045_row8_11 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 510 440386913 23455746889 = (489426045, 30150456875) := by decide +kernel
private theorem ug_w18_7045_row8_12 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 484 489426045 30150456875 = (533926332, 37379653486) := by decide +kernel
private theorem ug_w18_7045_row8_13 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 458 533926332 37379653486 = (573887279, 44907398061) := by decide +kernel
private theorem ug_w18_7045_row8_14 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 432 573887279 44907398061 = (609308886, 52497644920) := by decide +kernel
private theorem ug_w18_7045_row8_15 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 406 609308886 52497644920 = (640191153, 59914348383) := by decide +kernel
private theorem ug_w18_7045_row8_16 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 380 640191153 59914348383 = (666534080, 66921462770) := by decide +kernel
private theorem ug_w18_7045_row8_17 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 354 666534080 66921462770 = (688337667, 73282942401) := by decide +kernel
private theorem ug_w18_7045_row8_18 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 328 688337667 73282942401 = (705601995, 78762768488) := by decide +kernel
private theorem ug_w18_7045_row8_19 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 302 705601995 78762768488 = (718383502, 83145063057) := by decide +kernel
private theorem ug_w18_7045_row8_20 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 276 718383502 83145063057 = (727007793, 86321086926) := by decide +kernel
private theorem ug_w18_7045_row8_21 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 250 727007793 86321086926 = (732054861, 88309945441) := by decide +kernel
private theorem ug_w18_7045_row8_22 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 224 732054861 88309945441 = (734333202, 89269463295) := by decide +kernel
private theorem ug_w18_7045_row8_23 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 198 734333202 89269463295 = (734879800, 89515599524) := by decide +kernel
private theorem ug_w18_7045_row8_24 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 172 734879800 89515599524 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8_25 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 146 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8_26 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 120 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8_27 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 94 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8_28 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 68 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8_29 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 42 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8_30 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 26 16 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8_31 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w18_7045_row8 rIL_ug_w18_7045_row8 6715 16 0 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w18_7045_row8 : pluckerUGFast 498 162 162 78 660 10 = (734889306, 89520174648) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_row8 root_ug_w18_7045_row8 cm_ug_w18_7045_row8 rl_ug_w18_7045_row8
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row8_30]
  exact ug_w18_7045_row8_31
private theorem w18_7045_row8 : rowCheck 2901 3000 1 ⟨366,498,162,162,78,10,147901⟩ = true :=
  rowCheck_of_vals stats_w18_7045_row8 rank_w18_7045_row8 ug_w18_7045_row8 (by decide +kernel)

private theorem stats_w18_7045_row9 : triStatsFast 499 162 162 78 = (2813585, 812172535, 295670930) := by decide +kernel
private theorem rank_w18_7045_row9_0 : triRankChunk 367 162 162 78 70 430 0 = 1456922 := by decide +kernel
private theorem rank_w18_7045_row9_1 : triRankChunk 367 162 162 78 70 360 1456922 = 11091061 := by decide +kernel
private theorem rank_w18_7045_row9_2 : triRankChunk 367 162 162 78 70 290 11091061 = 38181449 := by decide +kernel
private theorem rank_w18_7045_row9_3 : triRankChunk 367 162 162 78 70 220 38181449 = 91837920 := by decide +kernel
private theorem rank_w18_7045_row9_4 : triRankChunk 367 162 162 78 70 150 91837920 = 177545063 := by decide +kernel
private theorem rank_w18_7045_row9_5 : triRankChunk 367 162 162 78 70 80 177545063 = 270896533 := by decide +kernel
private theorem rank_w18_7045_row9_6 : triRankChunk 367 162 162 78 70 10 270896533 = 298071330 := by decide +kernel
private theorem rank_w18_7045_row9_7 : triRankChunk 367 162 162 78 10 0 298071330 = 298150585 := by decide +kernel
private theorem rank_w18_7045_row9 : triRankFastB 367 499 162 162 78 = 298150585 := by
  apply triRankFastB_of_chunk
  rw [show 499 + 1 = 70 + 430 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row9_0]
  rw [show 430 = 70 + 360 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row9_1]
  rw [show 360 = 70 + 290 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row9_2]
  rw [show 290 = 70 + 220 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row9_3]
  rw [show 220 = 70 + 150 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row9_4]
  rw [show 150 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row9_5]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_row9_6]
  exact rank_w18_7045_row9_7
private def cML_ug_w18_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_ug_w18_7045_row9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812, 4882, 4952, 5023, 5094, 5166, 5238, 5311, 5384, 5458, 5532, 5607, 5682, 5758, 5834, 5911, 5988, 6066, 6144, 6223, 6302, 6382, 6462, 6543, 6624, 6706]
private theorem cMF_ug_w18_7045_row9 : cFastB 162 162 78 661 162 162 = 6715 := by decide +kernel
private theorem root_ug_w18_7045_row9 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_ug_w18_7045_row9 : buildCMid 162 162 78 661 (nmin (499 + 1) 162) 0 = cML_ug_w18_7045_row9 := by decide +kernel
private theorem rl_ug_w18_7045_row9 : buildRInf 3 6715 200 1 = rIL_ug_w18_7045_row9 := by decide +kernel
private theorem ug_w18_7045_row9_0 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 797 0 0 = (838341, 4878768) := by decide +kernel
private theorem ug_w18_7045_row9_1 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 771 838341 4878768 = (6031737, 48212376) := by decide +kernel
private theorem ug_w18_7045_row9_2 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 745 6031737 48212376 = (19299709, 196590584) := by decide +kernel
private theorem ug_w18_7045_row9_3 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 719 19299709 196590584 = (43942883, 544652274) := by decide +kernel
private theorem ug_w18_7045_row9_4 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 693 43942883 544652274 = (82842991, 1211014474) := by decide +kernel
private theorem ug_w18_7045_row9_5 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 667 82842991 1211014474 = (138462870, 2334202317) := by decide +kernel
private theorem ug_w18_7045_row9_6 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 641 138462870 2334202317 = (206724428, 4063431084) := by decide +kernel
private theorem ug_w18_7045_row9_7 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 615 206724428 4063431084 = (273493845, 6538195555) := by decide +kernel
private theorem ug_w18_7045_row9_8 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 589 273493845 6538195555 = (337536575, 9890044185) := by decide +kernel
private theorem ug_w18_7045_row9_9 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 563 337536575 9890044185 = (398185806, 14219216552) := by decide +kernel
private theorem ug_w18_7045_row9_10 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 537 398185806 14219216552 = (454850661, 19539145169) := by decide +kernel
private theorem ug_w18_7045_row9_11 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 511 454850661 19539145169 = (507153258, 25746293926) := by decide +kernel
private theorem ug_w18_7045_row9_12 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 485 507153258 25746293926 = (554936212, 32649473386) := by decide +kernel
private theorem ug_w18_7045_row9_13 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 459 554936212 32649473386 = (598179841, 40017357832) := by decide +kernel
private theorem ug_w18_7045_row9_14 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 433 598179841 40017357832 = (636884130, 47613904686) := by decide +kernel
private theorem ug_w18_7045_row9_15 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 407 636884130 47613904686 = (671049079, 55203068268) := by decide +kernel
private theorem ug_w18_7045_row9_16 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 381 671049079 55203068268 = (700674688, 62548802898) := by decide +kernel
private theorem ug_w18_7045_row9_17 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 355 700674688 62548802898 = (725760957, 69415062896) := by decide +kernel
private theorem ug_w18_7045_row9_18 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 329 725760957 69415062896 = (746307886, 75565802582) := by decide +kernel
private theorem ug_w18_7045_row9_19 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 303 746307886 75565802582 = (762328896, 80769539415) := by decide +kernel
private theorem ug_w18_7045_row9_20 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 277 762328896 80769539415 = (773979769, 84848085451) := by decide +kernel
private theorem ug_w18_7045_row9_21 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 251 773979769 84848085451 = (781647143, 87726170840) := by decide +kernel
private theorem ug_w18_7045_row9_22 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 225 781647143 87726170840 = (785946178, 89451130050) := by decide +kernel
private theorem ug_w18_7045_row9_23 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 199 785946178 89451130050 = (787720522, 90211778796) := by decide +kernel
private theorem ug_w18_7045_row9_24 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 173 787720522 90211778796 = (788042311, 90359114259) := by decide +kernel
private theorem ug_w18_7045_row9_25 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 147 788042311 90359114259 = (788042692, 90359301752) := by decide +kernel
private theorem ug_w18_7045_row9_26 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 121 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem ug_w18_7045_row9_27 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 95 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem ug_w18_7045_row9_28 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 69 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem ug_w18_7045_row9_29 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 43 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem ug_w18_7045_row9_30 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 26 17 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem ug_w18_7045_row9_31 : pluckerChunk 499 162 162 78 661 3 81 cML_ug_w18_7045_row9 rIL_ug_w18_7045_row9 6715 17 0 788042692 90359301752 = (788042692, 90359301752) := by decide +kernel
private theorem ug_w18_7045_row9 : pluckerUGFast 499 162 162 78 661 3 = (788042692, 90359301752) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_row9 root_ug_w18_7045_row9 cm_ug_w18_7045_row9 rl_ug_w18_7045_row9
  rw [show 162 + 661 = 26 + 797 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_0]
  rw [show 797 = 26 + 771 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_1]
  rw [show 771 = 26 + 745 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_2]
  rw [show 745 = 26 + 719 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_3]
  rw [show 719 = 26 + 693 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_4]
  rw [show 693 = 26 + 667 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_5]
  rw [show 667 = 26 + 641 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_6]
  rw [show 641 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_7]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_8]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_9]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_10]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_11]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_12]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_13]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_14]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_15]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_16]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_17]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_18]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_19]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_20]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_21]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_22]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_23]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_24]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_25]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_26]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_27]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_28]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_29]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row9_30]
  exact ug_w18_7045_row9_31
private theorem w18_7045_row9 : rowCheck 2901 3000 1 ⟨367,499,162,162,78,3,1781⟩ = true :=
  rowCheck_of_vals stats_w18_7045_row9 rank_w18_7045_row9 ug_w18_7045_row9 (by decide +kernel)

private theorem stats_w18_7045_row10 : triStatsFast 67 20 20 9 = (6960, 266750, 88930) := by decide +kernel
private theorem rank_w18_7045_row10_0 : triRankChunk 49 20 20 9 68 0 0 = 100804 := by decide +kernel
private theorem rank_w18_7045_row10 : triRankFastB 49 67 20 20 9 = 100804 := by
  apply triRankFastB_of_chunk
  exact rank_w18_7045_row10_0
private def cML_ug_w18_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_ug_w18_7045_row10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_ug_w18_7045_row10 : cFastB 20 20 9 87 20 20 = 120 := by decide +kernel
private theorem root_ug_w18_7045_row10 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_ug_w18_7045_row10 : buildCMid 20 20 9 87 (nmin (67 + 1) 20) 0 = cML_ug_w18_7045_row10 := by decide +kernel
private theorem rl_ug_w18_7045_row10 : buildRInf 2 120 200 1 = rIL_ug_w18_7045_row10 := by decide +kernel
private theorem ug_w18_7045_row10_0 : pluckerChunk 67 20 20 9 87 2 10 cML_ug_w18_7045_row10 rIL_ug_w18_7045_row10 120 26 81 0 0 = (83710, 449422) := by decide +kernel
private theorem ug_w18_7045_row10_1 : pluckerChunk 67 20 20 9 87 2 10 cML_ug_w18_7045_row10 rIL_ug_w18_7045_row10 120 26 55 83710 449422 = (198893, 2706860) := by decide +kernel
private theorem ug_w18_7045_row10_2 : pluckerChunk 67 20 20 9 87 2 10 cML_ug_w18_7045_row10 rIL_ug_w18_7045_row10 120 26 29 198893 2706860 = (234477, 4216458) := by decide +kernel
private theorem ug_w18_7045_row10_3 : pluckerChunk 67 20 20 9 87 2 10 cML_ug_w18_7045_row10 rIL_ug_w18_7045_row10 120 26 3 234477 4216458 = (234663, 4228037) := by decide +kernel
private theorem ug_w18_7045_row10_4 : pluckerChunk 67 20 20 9 87 2 10 cML_ug_w18_7045_row10 rIL_ug_w18_7045_row10 120 3 0 234663 4228037 = (234663, 4228037) := by decide +kernel
private theorem ug_w18_7045_row10 : pluckerUGFast 67 20 20 9 87 2 = (234663, 4228037) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_row10 root_ug_w18_7045_row10 cm_ug_w18_7045_row10 rl_ug_w18_7045_row10
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row10_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row10_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row10_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_row10_3]
  exact ug_w18_7045_row10_4
private theorem w18_7045_row10 : rowCheck 2901 3000 2 ⟨49,67,20,20,9,2,99⟩ = true :=
  rowCheck_of_vals stats_w18_7045_row10 rank_w18_7045_row10 ug_w18_7045_row10 (by decide +kernel)

private theorem stats_w18_7045_stage0 : triStatsFast 196 63 63 28 = (172782, 19561080, 7003906) := by decide +kernel
private theorem rank_w18_7045_stage0_0 : triRankChunk 144 63 63 28 70 127 0 = 548888 := by decide +kernel
private theorem rank_w18_7045_stage0_1 : triRankChunk 144 63 63 28 70 57 548888 = 4450085 := by decide +kernel
private theorem rank_w18_7045_stage0_2 : triRankChunk 144 63 63 28 57 0 4450085 = 7216615 := by decide +kernel
private theorem rank_w18_7045_stage0 : triRankFastB 144 196 63 63 28 = 7216615 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage0_0]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage0_1]
  exact rank_w18_7045_stage0_2
private def cML_ug_w18_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_ug_w18_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w18_7045_stage0 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem root_ug_w18_7045_stage0 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem cm_ug_w18_7045_stage0 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_ug_w18_7045_stage0 := by decide +kernel
private theorem rl_ug_w18_7045_stage0 : buildRInf 44 1044 200 1 = rIL_ug_w18_7045_stage0 := by decide +kernel
private theorem ug_w18_7045_stage0_0 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 296 0 0 = (243565, 11407045) := by decide +kernel
private theorem ug_w18_7045_stage0_1 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 270 243565 11407045 = (1644705, 80682153) := by decide +kernel
private theorem ug_w18_7045_stage0_2 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 244 1644705 80682153 = (4433416, 237388318) := by decide +kernel
private theorem ug_w18_7045_stage0_3 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 218 4433416 237388318 = (6764264, 422828794) := by decide +kernel
private theorem ug_w18_7045_stage0_4 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 192 6764264 422828794 = (8389368, 594323390) := by decide +kernel
private theorem ug_w18_7045_stage0_5 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 166 8389368 594323390 = (9308744, 715173736) := by decide +kernel
private theorem ug_w18_7045_stage0_6 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 140 9308744 715173736 = (9572969, 756643631) := by decide +kernel
private theorem ug_w18_7045_stage0_7 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 114 9572969 756643631 = (9576409, 757275337) := by decide +kernel
private theorem ug_w18_7045_stage0_8 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 88 9576409 757275337 = (9576409, 757275337) := by decide +kernel
private theorem ug_w18_7045_stage0_9 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 62 9576409 757275337 = (9576409, 757275337) := by decide +kernel
private theorem ug_w18_7045_stage0_10 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 36 9576409 757275337 = (9576409, 757275337) := by decide +kernel
private theorem ug_w18_7045_stage0_11 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 26 10 9576409 757275337 = (9576409, 757275337) := by decide +kernel
private theorem ug_w18_7045_stage0_12 : pluckerChunk 196 63 63 28 259 44 32 cML_ug_w18_7045_stage0 rIL_ug_w18_7045_stage0 1044 10 0 9576409 757275337 = (9576409, 757275337) := by decide +kernel
private theorem ug_w18_7045_stage0 : pluckerUGFast 196 63 63 28 259 44 = (9576409, 757275337) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage0 root_ug_w18_7045_stage0 cm_ug_w18_7045_stage0 rl_ug_w18_7045_stage0
  rw [show 63 + 259 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage0_11]
  exact ug_w18_7045_stage0_12
private def cML_other_w18_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_other_w18_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014]
private theorem cMF_other_w18_7045_stage0 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem root_other_w18_7045_stage0 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem cm_other_w18_7045_stage0 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_other_w18_7045_stage0 := by decide +kernel
private theorem rl_other_w18_7045_stage0 : buildRInf 8 1044 200 1 = rIL_other_w18_7045_stage0 := by decide +kernel
private theorem other_w18_7045_stage0_0 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 296 0 0 = (305809, 3311797) := by decide +kernel
private theorem other_w18_7045_stage0_1 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 270 305809 3311797 = (2103813, 27427245) := by decide +kernel
private theorem other_w18_7045_stage0_2 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 244 2103813 27427245 = (5840239, 97171398) := by decide +kernel
private theorem other_w18_7045_stage0_3 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 218 5840239 97171398 = (9311268, 226788512) := by decide +kernel
private theorem other_w18_7045_stage0_4 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 192 9311268 226788512 = (12092930, 400684052) := by decide +kernel
private theorem other_w18_7045_stage0_5 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 166 12092930 400684052 = (14168848, 584076040) := by decide +kernel
private theorem other_w18_7045_stage0_6 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 140 14168848 584076040 = (15539022, 740265788) := by decide +kernel
private theorem other_w18_7045_stage0_7 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 114 15539022 740265788 = (16212737, 833950849) := by decide +kernel
private theorem other_w18_7045_stage0_8 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 88 16212737 833950849 = (16359728, 857915244) := by decide +kernel
private theorem other_w18_7045_stage0_9 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 62 16359728 857915244 = (16360357, 858033845) := by decide +kernel
private theorem other_w18_7045_stage0_10 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 36 16360357 858033845 = (16360357, 858033845) := by decide +kernel
private theorem other_w18_7045_stage0_11 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 26 10 16360357 858033845 = (16360357, 858033845) := by decide +kernel
private theorem other_w18_7045_stage0_12 : pluckerChunk 196 63 63 28 259 8 32 cML_other_w18_7045_stage0 rIL_other_w18_7045_stage0 1044 10 0 16360357 858033845 = (16360357, 858033845) := by decide +kernel
private theorem other_w18_7045_stage0 : pluckerUGFast 196 63 63 28 259 8 = (16360357, 858033845) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage0 root_other_w18_7045_stage0 cm_other_w18_7045_stage0 rl_other_w18_7045_stage0
  rw [show 63 + 259 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage0_11]
  exact other_w18_7045_stage0_12
theorem w18_7045_stage0 : skewCheck 2901 3000 25000 8 ⟨144,196,63,63,28,44,133⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage0 rank_w18_7045_stage0 other_w18_7045_stage0 ug_w18_7045_stage0 (by decide +kernel)

private theorem stats_w18_7045_stage1 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem rank_w18_7045_stage1_0 : triRankChunk 138 59 59 28 70 119 0 = 494564 := by decide +kernel
private theorem rank_w18_7045_stage1_1 : triRankChunk 138 59 59 28 70 49 494564 = 4056590 := by decide +kernel
private theorem rank_w18_7045_stage1_2 : triRankChunk 138 59 59 28 49 0 4056590 = 5943739 := by decide +kernel
private theorem rank_w18_7045_stage1 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage1_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage1_1]
  exact rank_w18_7045_stage1_2
private def cML_ug_w18_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_ug_w18_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug_w18_7045_stage1 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_ug_w18_7045_stage1 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_ug_w18_7045_stage1 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_ug_w18_7045_stage1 := by decide +kernel
private theorem rl_ug_w18_7045_stage1 : buildRInf 36 928 200 1 = rIL_ug_w18_7045_stage1 := by decide +kernel
private theorem ug_w18_7045_stage1_0 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 280 0 0 = (243565, 9458525) := by decide +kernel
private theorem ug_w18_7045_stage1_1 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 254 243565 9458525 = (1644705, 67524513) := by decide +kernel
private theorem ug_w18_7045_stage1_2 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 228 1644705 67524513 = (4205681, 195931255) := by decide +kernel
private theorem ug_w18_7045_stage1_3 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 202 4205681 195931255 = (6243171, 348536955) := by decide +kernel
private theorem ug_w18_7045_stage1_4 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 176 6243171 348536955 = (7653333, 490722791) := by decide +kernel
private theorem ug_w18_7045_stage1_5 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 150 7653333 490722791 = (8436183, 589868660) := by decide +kernel
private theorem ug_w18_7045_stage1_6 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 124 8436183 589868660 = (8642298, 621136455) := by decide +kernel
private theorem ug_w18_7045_stage1_7 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 98 8642298 621136455 = (8643447, 621342023) := by decide +kernel
private theorem ug_w18_7045_stage1_8 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 72 8643447 621342023 = (8643447, 621342023) := by decide +kernel
private theorem ug_w18_7045_stage1_9 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 46 8643447 621342023 = (8643447, 621342023) := by decide +kernel
private theorem ug_w18_7045_stage1_10 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 26 20 8643447 621342023 = (8643447, 621342023) := by decide +kernel
private theorem ug_w18_7045_stage1_11 : pluckerChunk 188 59 59 28 247 36 30 cML_ug_w18_7045_stage1 rIL_ug_w18_7045_stage1 928 20 0 8643447 621342023 = (8643447, 621342023) := by decide +kernel
private theorem ug_w18_7045_stage1 : pluckerUGFast 188 59 59 28 247 36 = (8643447, 621342023) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage1 root_ug_w18_7045_stage1 cm_ug_w18_7045_stage1 rl_ug_w18_7045_stage1
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage1_10]
  exact ug_w18_7045_stage1_11
private def cML_other_w18_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_other_w18_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922]
private theorem cMF_other_w18_7045_stage1 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_other_w18_7045_stage1 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_other_w18_7045_stage1 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_other_w18_7045_stage1 := by decide +kernel
private theorem rl_other_w18_7045_stage1 : buildRInf 12 928 200 1 = rIL_other_w18_7045_stage1 := by decide +kernel
private theorem other_w18_7045_stage1_0 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 280 0 0 = (285061, 4227677) := by decide +kernel
private theorem other_w18_7045_stage1_1 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 254 285061 4227677 = (1950777, 33245529) := by decide +kernel
private theorem other_w18_7045_stage1_2 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 228 1950777 33245529 = (5104031, 111392254) := by decide +kernel
private theorem other_w18_7045_stage1_3 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 202 5104031 111392254 = (7797590, 239449449) := by decide +kernel
private theorem other_w18_7045_stage1_4 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 176 7797590 239449449 = (9864564, 391168003) := by decide +kernel
private theorem other_w18_7045_stage1_5 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 150 9864564 391168003 = (11304210, 533999861) := by decide +kernel
private theorem other_w18_7045_stage1_6 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 124 11304210 533999861 = (12116609, 635334434) := by decide +kernel
private theorem other_w18_7045_stage1_7 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 98 12116609 635334434 = (12361069, 671841434) := by decide +kernel
private theorem other_w18_7045_stage1_8 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 72 12361069 671841434 = (12368650, 673153333) := by decide +kernel
private theorem other_w18_7045_stage1_9 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 46 12368650 673153333 = (12368650, 673153333) := by decide +kernel
private theorem other_w18_7045_stage1_10 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 26 20 12368650 673153333 = (12368650, 673153333) := by decide +kernel
private theorem other_w18_7045_stage1_11 : pluckerChunk 188 59 59 28 247 12 30 cML_other_w18_7045_stage1 rIL_other_w18_7045_stage1 928 20 0 12368650 673153333 = (12368650, 673153333) := by decide +kernel
private theorem other_w18_7045_stage1 : pluckerUGFast 188 59 59 28 247 12 = (12368650, 673153333) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage1 root_other_w18_7045_stage1 cm_other_w18_7045_stage1 rl_other_w18_7045_stage1
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage1_10]
  exact other_w18_7045_stage1_11
theorem w18_7045_stage1 : skewCheck 2901 3000 25000 12 ⟨138,188,59,59,28,36,147⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage1 rank_w18_7045_stage1 other_w18_7045_stage1 ug_w18_7045_stage1 (by decide +kernel)

private theorem stats_w18_7045_stage2 : triStatsFast 185 59 59 28 = (145232, 15504096, 5538130) := by decide +kernel
private theorem rank_w18_7045_stage2_0 : triRankChunk 136 59 59 28 70 116 0 = 516801 := by decide +kernel
private theorem rank_w18_7045_stage2_1 : triRankChunk 136 59 59 28 70 46 516801 = 4119538 := by decide +kernel
private theorem rank_w18_7045_stage2_2 : triRankChunk 136 59 59 28 46 0 4119538 = 5743219 := by decide +kernel
private theorem rank_w18_7045_stage2 : triRankFastB 136 185 59 59 28 = 5743219 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage2_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage2_1]
  exact rank_w18_7045_stage2_2
private def cML_ug_w18_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_ug_w18_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909]
private theorem cMF_ug_w18_7045_stage2 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem root_ug_w18_7045_stage2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_ug_w18_7045_stage2 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_ug_w18_7045_stage2 := by decide +kernel
private theorem rl_ug_w18_7045_stage2 : buildRInf 30 928 200 1 = rIL_ug_w18_7045_stage2 := by decide +kernel
private theorem ug_w18_7045_stage2_0 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 277 0 0 = (248752, 8167340) := by decide +kernel
private theorem ug_w18_7045_stage2_1 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 251 248752 8167340 = (1682964, 58994187) := by decide +kernel
private theorem ug_w18_7045_stage2_2 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 225 1682964 58994187 = (4314296, 175096558) := by decide +kernel
private theorem ug_w18_7045_stage2_3 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 199 4314296 175096558 = (6424690, 320460582) := by decide +kernel
private theorem ug_w18_7045_stage2_4 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 173 6424690 320460582 = (7907756, 461077734) := by decide +kernel
private theorem ug_w18_7045_stage2_5 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 147 7907756 461077734 = (8763494, 564326706) := by decide +kernel
private theorem ug_w18_7045_stage2_6 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 121 8763494 564326706 = (9025119, 602498102) := by decide +kernel
private theorem ug_w18_7045_stage2_7 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 95 9025119 602498102 = (9029750, 603293191) := by decide +kernel
private theorem ug_w18_7045_stage2_8 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 69 9029750 603293191 = (9029750, 603293191) := by decide +kernel
private theorem ug_w18_7045_stage2_9 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 43 9029750 603293191 = (9029750, 603293191) := by decide +kernel
private theorem ug_w18_7045_stage2_10 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 26 17 9029750 603293191 = (9029750, 603293191) := by decide +kernel
private theorem ug_w18_7045_stage2_11 : pluckerChunk 185 59 59 28 244 30 30 cML_ug_w18_7045_stage2 rIL_ug_w18_7045_stage2 928 17 0 9029750 603293191 = (9029750, 603293191) := by decide +kernel
private theorem ug_w18_7045_stage2 : pluckerUGFast 185 59 59 28 244 30 = (9029750, 603293191) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage2 root_ug_w18_7045_stage2 cm_ug_w18_7045_stage2 rl_ug_w18_7045_stage2
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage2_10]
  exact ug_w18_7045_stage2_11
private def cML_other_w18_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_other_w18_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924]
private theorem cMF_other_w18_7045_stage2 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem root_other_w18_7045_stage2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_other_w18_7045_stage2 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_other_w18_7045_stage2 := by decide +kernel
private theorem rl_other_w18_7045_stage2 : buildRInf 16 928 200 1 = rIL_other_w18_7045_stage2 := by decide +kernel
private theorem other_w18_7045_stage2_0 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 277 0 0 = (272958, 5140218) := by decide +kernel
private theorem other_w18_7045_stage2_1 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 251 272958 5140218 = (1861506, 39176655) := by decide +kernel
private theorem other_w18_7045_stage2_2 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 225 1861506 39176655 = (4838232, 126483164) := by decide +kernel
private theorem other_w18_7045_stage2_3 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 199 4838232 126483164 = (7325313, 258713839) := by decide +kernel
private theorem other_w18_7045_stage2_4 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 173 7325313 258713839 = (9185093, 405784399) := by decide +kernel
private theorem other_w18_7045_stage2_5 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 147 9185093 405784399 = (10417545, 535076159) := by decide +kernel
private theorem other_w18_7045_stage2_6 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 121 10417545 535076159 = (11024454, 614207478) := by decide +kernel
private theorem other_w18_7045_stage2_7 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 95 11024454 614207478 = (11134429, 631203847) := by decide +kernel
private theorem other_w18_7045_stage2_8 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 69 11134429 631203847 = (11134433, 631204584) := by decide +kernel
private theorem other_w18_7045_stage2_9 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 43 11134433 631204584 = (11134433, 631204584) := by decide +kernel
private theorem other_w18_7045_stage2_10 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 26 17 11134433 631204584 = (11134433, 631204584) := by decide +kernel
private theorem other_w18_7045_stage2_11 : pluckerChunk 185 59 59 28 244 16 30 cML_other_w18_7045_stage2 rIL_other_w18_7045_stage2 928 17 0 11134433 631204584 = (11134433, 631204584) := by decide +kernel
private theorem other_w18_7045_stage2 : pluckerUGFast 185 59 59 28 244 16 = (11134433, 631204584) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage2 root_other_w18_7045_stage2 cm_other_w18_7045_stage2 rl_other_w18_7045_stage2
  rw [show 59 + 244 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage2_10]
  exact other_w18_7045_stage2_11
theorem w18_7045_stage2 : skewCheck 2901 3000 25000 16 ⟨136,185,59,59,28,30,154⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage2 rank_w18_7045_stage2 other_w18_7045_stage2 ug_w18_7045_stage2 (by decide +kernel)

private theorem stats_w18_7045_stage3 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem rank_w18_7045_stage3_0 : triRankChunk 130 55 55 25 70 108 0 = 456579 := by decide +kernel
private theorem rank_w18_7045_stage3_1 : triRankChunk 130 55 55 25 70 38 456579 = 3634976 := by decide +kernel
private theorem rank_w18_7045_stage3_2 : triRankChunk 130 55 55 25 38 0 3634976 = 4602415 := by decide +kernel
private theorem rank_w18_7045_stage3 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage3_0]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage3_1]
  exact rank_w18_7045_stage3_2
private def cML_ug_w18_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_ug_w18_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802]
private theorem cMF_ug_w18_7045_stage3 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem root_ug_w18_7045_stage3 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_ug_w18_7045_stage3 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_ug_w18_7045_stage3 := by decide +kernel
private theorem rl_ug_w18_7045_stage3 : buildRInf 27 806 200 1 = rIL_ug_w18_7045_stage3 := by decide +kernel
private theorem ug_w18_7045_stage3_0 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 261 0 0 = (240107, 7163344) := by decide +kernel
private theorem ug_w18_7045_stage3_1 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 235 240107 7163344 = (1619199, 51906750) := by decide +kernel
private theorem ug_w18_7045_stage3_2 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 209 1619199 51906750 = (3839629, 148948778) := by decide +kernel
private theorem ug_w18_7045_stage3_3 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 183 3839629 148948778 = (5534543, 266563925) := by decide +kernel
private theorem ug_w18_7045_stage3_4 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 157 5534543 266563925 = (6684601, 376147516) := by decide +kernel
private theorem ug_w18_7045_stage3_5 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 131 6684601 376147516 = (7289884, 449374971) := by decide +kernel
private theorem ug_w18_7045_stage3_6 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 105 7289884 449374971 = (7415670, 467653903) := by decide +kernel
private theorem ug_w18_7045_stage3_7 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 79 7415670 467653903 = (7415674, 467654608) := by decide +kernel
private theorem ug_w18_7045_stage3_8 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 53 7415674 467654608 = (7415674, 467654608) := by decide +kernel
private theorem ug_w18_7045_stage3_9 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 27 7415674 467654608 = (7415674, 467654608) := by decide +kernel
private theorem ug_w18_7045_stage3_10 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 26 1 7415674 467654608 = (7415674, 467654608) := by decide +kernel
private theorem ug_w18_7045_stage3_11 : pluckerChunk 177 55 55 25 232 27 28 cML_ug_w18_7045_stage3 rIL_ug_w18_7045_stage3 806 1 0 7415674 467654608 = (7415674, 467654608) := by decide +kernel
private theorem ug_w18_7045_stage3 : pluckerUGFast 177 55 55 25 232 27 = (7415674, 467654608) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage3 root_ug_w18_7045_stage3 cm_ug_w18_7045_stage3 rl_ug_w18_7045_stage3
  rw [show 55 + 232 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage3_10]
  exact ug_w18_7045_stage3_11
private def cML_other_w18_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_other_w18_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783]
private theorem cMF_other_w18_7045_stage3 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem root_other_w18_7045_stage3 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_other_w18_7045_stage3 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_other_w18_7045_stage3 := by decide +kernel
private theorem rl_other_w18_7045_stage3 : buildRInf 18 806 200 1 = rIL_other_w18_7045_stage3 := by decide +kernel
private theorem other_w18_7045_stage3_0 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 261 0 0 = (255668, 5326264) := by decide +kernel
private theorem other_w18_7045_stage3_1 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 235 255668 5326264 = (1733976, 39970347) := by decide +kernel
private theorem other_w18_7045_stage3_2 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 209 1733976 39970347 = (4152679, 122637867) := by decide +kernel
private theorem other_w18_7045_stage3_3 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 183 4152679 122637867 = (6051979, 235831168) := by decide +kernel
private theorem other_w18_7045_stage3_4 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 157 6051979 235831168 = (7406423, 351620985) := by decide +kernel
private theorem other_w18_7045_stage3_5 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 131 7406423 351620985 = (8216011, 441674805) := by decide +kernel
private theorem other_w18_7045_stage3_6 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 105 8216011 441674805 = (8498218, 480123113) := by decide +kernel
private theorem other_w18_7045_stage3_7 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 79 8498218 480123113 = (8509888, 481992210) := by decide +kernel
private theorem other_w18_7045_stage3_8 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 53 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w18_7045_stage3_9 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 27 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w18_7045_stage3_10 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 26 1 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w18_7045_stage3_11 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w18_7045_stage3 rIL_other_w18_7045_stage3 806 1 0 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w18_7045_stage3 : pluckerUGFast 177 55 55 25 232 18 = (8509888, 481992210) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage3 root_other_w18_7045_stage3 cm_other_w18_7045_stage3 rl_other_w18_7045_stage3
  rw [show 55 + 232 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage3_10]
  exact other_w18_7045_stage3_11
theorem w18_7045_stage3 : skewCheck 2901 3000 25000 18 ⟨130,177,55,55,25,27,167⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage3 rank_w18_7045_stage3 other_w18_7045_stage3 ug_w18_7045_stage3 (by decide +kernel)

private theorem stats_w18_7045_stage4 : triStatsFast 169 52 52 24 = (104400, 10134775, 3504350) := by decide +kernel
private theorem rank_w18_7045_stage4_0 : triRankChunk 124 52 52 24 70 100 0 = 426797 := by decide +kernel
private theorem rank_w18_7045_stage4_1 : triRankChunk 124 52 52 24 70 30 426797 = 3277229 := by decide +kernel
private theorem rank_w18_7045_stage4_2 : triRankChunk 124 52 52 24 30 0 3277229 = 3780934 := by decide +kernel
private theorem rank_w18_7045_stage4 : triRankFastB 124 169 52 52 24 = 3780934 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage4_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage4_1]
  exact rank_w18_7045_stage4_2
private def cML_ug_w18_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_ug_w18_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem cMF_ug_w18_7045_stage4 : cFastB 52 52 24 221 52 52 = 725 := by decide +kernel
private theorem root_ug_w18_7045_stage4 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem cm_ug_w18_7045_stage4 : buildCMid 52 52 24 221 (nmin (169 + 1) 52) 0 = cML_ug_w18_7045_stage4 := by decide +kernel
private theorem rl_ug_w18_7045_stage4 : buildRInf 21 725 200 1 = rIL_ug_w18_7045_stage4 := by decide +kernel
private theorem ug_w18_7045_stage4_0 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 247 0 0 = (236649, 5640354) := by decide +kernel
private theorem ug_w18_7045_stage4_1 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 221 236649 5640354 = (1593299, 41523620) := by decide +kernel
private theorem ug_w18_7045_stage4_2 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 195 1593299 41523620 = (3552870, 119537949) := by decide +kernel
private theorem ug_w18_7045_stage4_3 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 169 3552870 119537949 = (5022481, 216127780) := by decide +kernel
private theorem ug_w18_7045_stage4_4 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 143 5022481 216127780 = (6001992, 305820383) := by decide +kernel
private theorem ug_w18_7045_stage4_5 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 117 6001992 305820383 = (6491659, 363159713) := by decide +kernel
private theorem ug_w18_7045_stage4_6 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 91 6491659 363159713 = (6573208, 374641927) := by decide +kernel
private theorem ug_w18_7045_stage4_7 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 65 6573208 374641927 = (6573208, 374641927) := by decide +kernel
private theorem ug_w18_7045_stage4_8 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 39 6573208 374641927 = (6573208, 374641927) := by decide +kernel
private theorem ug_w18_7045_stage4_9 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 26 13 6573208 374641927 = (6573208, 374641927) := by decide +kernel
private theorem ug_w18_7045_stage4_10 : pluckerChunk 169 52 52 24 221 21 26 cML_ug_w18_7045_stage4 rIL_ug_w18_7045_stage4 725 13 0 6573208 374641927 = (6573208, 374641927) := by decide +kernel
private theorem ug_w18_7045_stage4 : pluckerUGFast 169 52 52 24 221 21 = (6573208, 374641927) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage4 root_ug_w18_7045_stage4 cm_ug_w18_7045_stage4 rl_ug_w18_7045_stage4
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage4_9]
  exact ug_w18_7045_stage4_10
private def cML_other_w18_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_other_w18_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem cMF_other_w18_7045_stage4 : cFastB 52 52 24 221 52 52 = 725 := by decide +kernel
private theorem root_other_w18_7045_stage4 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem cm_other_w18_7045_stage4 : buildCMid 52 52 24 221 (nmin (169 + 1) 52) 0 = cML_other_w18_7045_stage4 := by decide +kernel
private theorem rl_other_w18_7045_stage4 : buildRInf 19 725 200 1 = rIL_other_w18_7045_stage4 := by decide +kernel
private theorem other_w18_7045_stage4_0 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 247 0 0 = (240107, 5242488) := by decide +kernel
private theorem other_w18_7045_stage4_1 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 221 240107 5242488 = (1618799, 38948324) := by decide +kernel
private theorem other_w18_7045_stage4_2 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 195 1618799 38948324 = (3619177, 114256302) := by decide +kernel
private theorem other_w18_7045_stage4_3 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 169 3619177 114256302 = (5130232, 210233157) := by decide +kernel
private theorem other_w18_7045_stage4_4 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 143 5130232 210233157 = (6151187, 301467872) := by decide +kernel
private theorem other_w18_7045_stage4_5 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 117 6151187 301467872 = (6682123, 362483694) := by decide +kernel
private theorem other_w18_7045_stage4_6 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 91 6682123 362483694 = (6787332, 377091295) := by decide +kernel
private theorem other_w18_7045_stage4_7 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 65 6787332 377091295 = (6787332, 377091295) := by decide +kernel
private theorem other_w18_7045_stage4_8 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 39 6787332 377091295 = (6787332, 377091295) := by decide +kernel
private theorem other_w18_7045_stage4_9 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 26 13 6787332 377091295 = (6787332, 377091295) := by decide +kernel
private theorem other_w18_7045_stage4_10 : pluckerChunk 169 52 52 24 221 19 26 cML_other_w18_7045_stage4 rIL_other_w18_7045_stage4 725 13 0 6787332 377091295 = (6787332, 377091295) := by decide +kernel
private theorem other_w18_7045_stage4 : pluckerUGFast 169 52 52 24 221 19 = (6787332, 377091295) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage4 root_other_w18_7045_stage4 cm_other_w18_7045_stage4 rl_other_w18_7045_stage4
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage4_9]
  exact other_w18_7045_stage4_10
theorem w18_7045_stage4 : skewCheck 2901 3000 25000 19 ⟨124,169,52,52,24,21,153⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage4 rank_w18_7045_stage4 other_w18_7045_stage4 ug_w18_7045_stage4 (by decide +kernel)

private theorem stats_w18_7045_stage5 : triStatsFast 169 52 52 21 = (101376, 9839984, 3356848) := by decide +kernel
private theorem rank_w18_7045_stage5_0 : triRankChunk 124 52 52 21 70 100 0 = 414619 := by decide +kernel
private theorem rank_w18_7045_stage5_1 : triRankChunk 124 52 52 21 70 30 414619 = 3177559 := by decide +kernel
private theorem rank_w18_7045_stage5_2 : triRankChunk 124 52 52 21 30 0 3177559 = 3673109 := by decide +kernel
private theorem rank_w18_7045_stage5 : triRankFastB 124 169 52 52 21 = 3673109 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage5_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage5_1]
  exact rank_w18_7045_stage5_2
private def cML_ug_w18_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_ug_w18_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem cMF_ug_w18_7045_stage5 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_ug_w18_7045_stage5 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_ug_w18_7045_stage5 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_ug_w18_7045_stage5 := by decide +kernel
private theorem rl_ug_w18_7045_stage5 : buildRInf 19 704 200 1 = rIL_ug_w18_7045_stage5 := by decide +kernel
private theorem ug_w18_7045_stage5_0 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 247 0 0 = (240107, 5242488) := by decide +kernel
private theorem ug_w18_7045_stage5_1 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 221 240107 5242488 = (1609899, 38830464) := by decide +kernel
private theorem ug_w18_7045_stage5_2 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 195 1609899 38830464 = (3546074, 112436680) := by decide +kernel
private theorem ug_w18_7045_stage5_3 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 169 3546074 112436680 = (5007170, 205784090) := by decide +kernel
private theorem ug_w18_7045_stage5_4 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 143 5007170 205784090 = (5992362, 294204812) := by decide +kernel
private theorem ug_w18_7045_stage5_5 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 117 5992362 294204812 = (6501731, 352960269) := by decide +kernel
private theorem ug_w18_7045_stage5_6 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 91 6501731 352960269 = (6599569, 366592493) := by decide +kernel
private theorem ug_w18_7045_stage5_7 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 65 6599569 366592493 = (6599569, 366592493) := by decide +kernel
private theorem ug_w18_7045_stage5_8 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 39 6599569 366592493 = (6599569, 366592493) := by decide +kernel
private theorem ug_w18_7045_stage5_9 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 26 13 6599569 366592493 = (6599569, 366592493) := by decide +kernel
private theorem ug_w18_7045_stage5_10 : pluckerChunk 169 52 52 21 221 19 26 cML_ug_w18_7045_stage5 rIL_ug_w18_7045_stage5 704 13 0 6599569 366592493 = (6599569, 366592493) := by decide +kernel
private theorem ug_w18_7045_stage5 : pluckerUGFast 169 52 52 21 221 19 = (6599569, 366592493) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage5 root_ug_w18_7045_stage5 cm_ug_w18_7045_stage5 rl_ug_w18_7045_stage5
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage5_9]
  exact ug_w18_7045_stage5_10
private def cML_other_w18_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_other_w18_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem cMF_other_w18_7045_stage5 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_other_w18_7045_stage5 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_other_w18_7045_stage5 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_other_w18_7045_stage5 := by decide +kernel
private theorem rl_other_w18_7045_stage5 : buildRInf 21 704 200 1 = rIL_other_w18_7045_stage5 := by decide +kernel
private theorem other_w18_7045_stage5_0 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 247 0 0 = (236649, 5640354) := by decide +kernel
private theorem other_w18_7045_stage5_1 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 221 236649 5640354 = (1584533, 41389920) := by decide +kernel
private theorem other_w18_7045_stage5_2 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 195 1584533 41389920 = (3481191, 117590976) := by decide +kernel
private theorem other_w18_7045_stage5_3 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 169 3481191 117590976 = (4902169, 211505576) := by decide +kernel
private theorem other_w18_7045_stage5_4 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 143 4902169 211505576 = (5847243, 298407352) := by decide +kernel
private theorem other_w18_7045_stage5_5 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 117 5847243 298407352 = (6316669, 353577667) := by decide +kernel
private theorem other_w18_7045_stage5_6 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 91 6316669 353577667 = (6392134, 364241618) := by decide +kernel
private theorem other_w18_7045_stage5_7 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 65 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w18_7045_stage5_8 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 39 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w18_7045_stage5_9 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 26 13 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w18_7045_stage5_10 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w18_7045_stage5 rIL_other_w18_7045_stage5 704 13 0 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w18_7045_stage5 : pluckerUGFast 169 52 52 21 221 21 = (6392134, 364241618) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage5 root_other_w18_7045_stage5 cm_other_w18_7045_stage5 rl_other_w18_7045_stage5
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage5_9]
  exact other_w18_7045_stage5_10
theorem w18_7045_stage5 : skewCheck 2901 3000 25000 21 ⟨124,169,52,52,21,19,159⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage5 rank_w18_7045_stage5 other_w18_7045_stage5 ug_w18_7045_stage5 (by decide +kernel)

private theorem stats_w18_7045_stage6 : triStatsFast 154 46 46 17 = (71280, 6280785, 2062422) := by decide +kernel
private theorem rank_w18_7045_stage6_0 : triRankChunk 113 46 46 17 70 85 0 = 347574 := by decide +kernel
private theorem rank_w18_7045_stage6_1 : triRankChunk 113 46 46 17 70 15 347574 = 2299403 := by decide +kernel
private theorem rank_w18_7045_stage6_2 : triRankChunk 113 46 46 17 15 0 2299403 = 2369103 := by decide +kernel
private theorem rank_w18_7045_stage6 : triRankFastB 113 154 46 46 17 = 2369103 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage6_0]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage6_1]
  exact rank_w18_7045_stage6_2
private def cML_ug_w18_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_ug_w18_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem cMF_ug_w18_7045_stage6 : cFastB 46 46 17 200 46 46 = 540 := by decide +kernel
private theorem root_ug_w18_7045_stage6 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_ug_w18_7045_stage6 : buildCMid 46 46 17 200 (nmin (154 + 1) 46) 0 = cML_ug_w18_7045_stage6 := by decide +kernel
private theorem rl_ug_w18_7045_stage6 : buildRInf 15 540 200 1 = rIL_ug_w18_7045_stage6 := by decide +kernel
private theorem ug_w18_7045_stage6_0 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 220 0 0 = (221088, 3943260) := by decide +kernel
private theorem ug_w18_7045_stage6_1 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 194 221088 3943260 = (1394344, 28987903) := by decide +kernel
private theorem ug_w18_7045_stage6_2 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 168 1394344 28987903 = (2692272, 79921221) := by decide +kernel
private theorem ug_w18_7045_stage6_3 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 142 2692272 79921221 = (3625282, 140666581) := by decide +kernel
private theorem ug_w18_7045_stage6_4 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 116 3625282 140666581 = (4193252, 192252141) := by decide +kernel
private theorem ug_w18_7045_stage6_5 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 90 4193252 192252141 = (4401402, 216325074) := by decide +kernel
private theorem ug_w18_7045_stage6_6 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 64 4401402 216325074 = (4409562, 217457882) := by decide +kernel
private theorem ug_w18_7045_stage6_7 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 38 4409562 217457882 = (4409562, 217457882) := by decide +kernel
private theorem ug_w18_7045_stage6_8 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 26 12 4409562 217457882 = (4409562, 217457882) := by decide +kernel
private theorem ug_w18_7045_stage6_9 : pluckerChunk 154 46 46 17 200 15 23 cML_ug_w18_7045_stage6 rIL_ug_w18_7045_stage6 540 12 0 4409562 217457882 = (4409562, 217457882) := by decide +kernel
private theorem ug_w18_7045_stage6 : pluckerUGFast 154 46 46 17 200 15 = (4409562, 217457882) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage6 root_ug_w18_7045_stage6 cm_ug_w18_7045_stage6 rl_ug_w18_7045_stage6
  rw [show 46 + 200 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage6_8]
  exact ug_w18_7045_stage6_9
private def cML_other_w18_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_other_w18_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_other_w18_7045_stage6 : cFastB 46 46 17 200 46 46 = 540 := by decide +kernel
private theorem root_other_w18_7045_stage6 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_other_w18_7045_stage6 : buildCMid 46 46 17 200 (nmin (154 + 1) 46) 0 = cML_other_w18_7045_stage6 := by decide +kernel
private theorem rl_other_w18_7045_stage6 : buildRInf 17 540 200 1 = rIL_other_w18_7045_stage6 := by decide +kernel
private theorem other_w18_7045_stage6_0 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 220 0 0 = (217630, 4316920) := by decide +kernel
private theorem other_w18_7045_stage6_1 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 194 217630 4316920 = (1369969, 31253495) := by decide +kernel
private theorem other_w18_7045_stage6_2 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 168 1369969 31253495 = (2636164, 83812563) := by decide +kernel
private theorem other_w18_7045_stage6_3 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 142 2636164 83812563 = (3537350, 144536551) := by decide +kernel
private theorem other_w18_7045_stage6_4 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 116 3537350 144536551 = (4073496, 194445891) := by decide +kernel
private theorem other_w18_7045_stage6_5 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 90 4073496 194445891 = (4252747, 215556255) := by decide +kernel
private theorem other_w18_7045_stage6_6 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 64 4252747 215556255 = (4256702, 216116020) := by decide +kernel
private theorem other_w18_7045_stage6_7 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 38 4256702 216116020 = (4256702, 216116020) := by decide +kernel
private theorem other_w18_7045_stage6_8 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 26 12 4256702 216116020 = (4256702, 216116020) := by decide +kernel
private theorem other_w18_7045_stage6_9 : pluckerChunk 154 46 46 17 200 17 23 cML_other_w18_7045_stage6 rIL_other_w18_7045_stage6 540 12 0 4256702 216116020 = (4256702, 216116020) := by decide +kernel
private theorem other_w18_7045_stage6 : pluckerUGFast 154 46 46 17 200 17 = (4256702, 216116020) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage6 root_other_w18_7045_stage6 cm_other_w18_7045_stage6 rl_other_w18_7045_stage6
  rw [show 46 + 200 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage6_8]
  exact other_w18_7045_stage6_9
theorem w18_7045_stage6 : skewCheck 2901 3000 25000 17 ⟨113,154,46,46,17,15,142⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage6 rank_w18_7045_stage6 other_w18_7045_stage6 ug_w18_7045_stage6 (by decide +kernel)

private theorem stats_w18_7045_stage7 : triStatsFast 140 42 42 16 = (55080, 4414509, 1460538) := by decide +kernel
private theorem rank_w18_7045_stage7_0 : triRankChunk 102 42 42 16 70 71 0 = 320149 := by decide +kernel
private theorem rank_w18_7045_stage7_1 : triRankChunk 102 42 42 16 70 1 320149 = 1636478 := by decide +kernel
private theorem rank_w18_7045_stage7_2 : triRankChunk 102 42 42 16 1 0 1636478 = 1636580 := by decide +kernel
private theorem rank_w18_7045_stage7 : triRankFastB 102 140 42 42 16 = 1636580 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage7_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage7_1]
  exact rank_w18_7045_stage7_2
private def cML_ug_w18_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_ug_w18_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem cMF_ug_w18_7045_stage7 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem root_ug_w18_7045_stage7 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem cm_ug_w18_7045_stage7 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_ug_w18_7045_stage7 := by decide +kernel
private theorem rl_ug_w18_7045_stage7 : buildRInf 13 459 200 1 = rIL_ug_w18_7045_stage7 := by decide +kernel
private theorem ug_w18_7045_stage7_0 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 198 0 0 = (200340, 3172980) := by decide +kernel
private theorem ug_w18_7045_stage7_1 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 172 200340 3172980 = (1180771, 23071542) := by decide +kernel
private theorem ug_w18_7045_stage7_2 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 146 1180771 23071542 = (2125456, 61234433) := by decide +kernel
private theorem ug_w18_7045_stage7_3 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 120 2125456 61234433 = (2759869, 103219246) := by decide +kernel
private theorem ug_w18_7045_stage7_4 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 94 2759869 103219246 = (3084003, 132892349) := by decide +kernel
private theorem ug_w18_7045_stage7_5 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 68 3084003 132892349 = (3139644, 139259198) := by decide +kernel
private theorem ug_w18_7045_stage7_6 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 42 3139644 139259198 = (3139644, 139259198) := by decide +kernel
private theorem ug_w18_7045_stage7_7 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 26 16 3139644 139259198 = (3139644, 139259198) := by decide +kernel
private theorem ug_w18_7045_stage7_8 : pluckerChunk 140 42 42 16 182 13 21 cML_ug_w18_7045_stage7 rIL_ug_w18_7045_stage7 459 16 0 3139644 139259198 = (3139644, 139259198) := by decide +kernel
private theorem ug_w18_7045_stage7 : pluckerUGFast 140 42 42 16 182 13 = (3139644, 139259198) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage7 root_ug_w18_7045_stage7 cm_ug_w18_7045_stage7 rl_ug_w18_7045_stage7
  rw [show 42 + 182 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage7_7]
  exact ug_w18_7045_stage7_8
private def cML_other_w18_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_other_w18_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem cMF_other_w18_7045_stage7 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem root_other_w18_7045_stage7 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem cm_other_w18_7045_stage7 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_other_w18_7045_stage7 := by decide +kernel
private theorem rl_other_w18_7045_stage7 : buildRInf 16 459 200 1 = rIL_other_w18_7045_stage7 := by decide +kernel
private theorem other_w18_7045_stage7_0 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 198 0 0 = (195153, 3676413) := by decide +kernel
private theorem other_w18_7045_stage7_1 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 172 195153 3676413 = (1145568, 25918497) := by decide +kernel
private theorem other_w18_7045_stage7_2 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 146 1145568 25918497 = (2049289, 65539832) := by decide +kernel
private theorem other_w18_7045_stage7_3 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 120 2049289 65539832 = (2642726, 106853195) := by decide +kernel
private theorem other_w18_7045_stage7_4 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 94 2642726 106853195 = (2925960, 133731243) := by decide +kernel
private theorem other_w18_7045_stage7_5 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 68 2925960 133731243 = (2960780, 137822348) := by decide +kernel
private theorem other_w18_7045_stage7_6 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 42 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem other_w18_7045_stage7_7 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 26 16 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem other_w18_7045_stage7_8 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w18_7045_stage7 rIL_other_w18_7045_stage7 459 16 0 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem other_w18_7045_stage7 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage7 root_other_w18_7045_stage7 cm_other_w18_7045_stage7 rl_other_w18_7045_stage7
  rw [show 42 + 182 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage7_7]
  exact other_w18_7045_stage7_8
theorem w18_7045_stage7 : skewCheck 2901 3000 25000 16 ⟨102,140,42,42,16,13,139⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage7 rank_w18_7045_stage7 other_w18_7045_stage7 ug_w18_7045_stage7 (by decide +kernel)

private theorem stats_w18_7045_stage8 : triStatsFast 131 39 39 15 = (45000, 3371600, 1109200) := by decide +kernel
private theorem rank_w18_7045_stage8_0 : triRankChunk 96 39 39 15 70 62 0 = 308129 := by decide +kernel
private theorem rank_w18_7045_stage8_1 : triRankChunk 96 39 39 15 62 0 308129 = 1270550 := by decide +kernel
private theorem rank_w18_7045_stage8 : triRankFastB 96 131 39 39 15 = 1270550 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage8_0]
  exact rank_w18_7045_stage8_1
private def cML_ug_w18_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_ug_w18_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem cMF_ug_w18_7045_stage8 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem root_ug_w18_7045_stage8 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_ug_w18_7045_stage8 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_ug_w18_7045_stage8 := by decide +kernel
private theorem rl_ug_w18_7045_stage8 : buildRInf 11 400 200 1 = rIL_ug_w18_7045_stage8 := by decide +kernel
private theorem ug_w18_7045_stage8_0 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 183 0 0 = (188237, 2605112) := by decide +kernel
private theorem ug_w18_7045_stage8_1 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 157 188237 2605112 = (1034379, 18858576) := by decide +kernel
private theorem ug_w18_7045_stage8_2 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 131 1034379 18858576 = (1775587, 49009190) := by decide +kernel
private theorem ug_w18_7045_stage8_3 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 105 1775587 49009190 = (2246395, 80252220) := by decide +kernel
private theorem ug_w18_7045_stage8_4 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 79 2246395 80252220 = (2447428, 98588384) := by decide +kernel
private theorem ug_w18_7045_stage8_5 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 53 2447428 98588384 = (2462472, 100291013) := by decide +kernel
private theorem ug_w18_7045_stage8_6 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 27 2462472 100291013 = (2462472, 100291013) := by decide +kernel
private theorem ug_w18_7045_stage8_7 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 26 1 2462472 100291013 = (2462472, 100291013) := by decide +kernel
private theorem ug_w18_7045_stage8_8 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w18_7045_stage8 rIL_ug_w18_7045_stage8 400 1 0 2462472 100291013 = (2462472, 100291013) := by decide +kernel
private theorem ug_w18_7045_stage8 : pluckerUGFast 131 39 39 15 170 11 = (2462472, 100291013) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage8 root_ug_w18_7045_stage8 cm_ug_w18_7045_stage8 rl_ug_w18_7045_stage8
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage8_7]
  exact ug_w18_7045_stage8_8
private def cML_other_w18_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_other_w18_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_other_w18_7045_stage8 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem root_other_w18_7045_stage8 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_other_w18_7045_stage8 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_other_w18_7045_stage8 := by decide +kernel
private theorem rl_other_w18_7045_stage8 : buildRInf 15 400 200 1 = rIL_other_w18_7045_stage8 := by decide +kernel
private theorem other_w18_7045_stage8_0 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 183 0 0 = (181321, 3234860) := by decide +kernel
private theorem other_w18_7045_stage8_1 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 157 181321 3234860 = (989441, 22175234) := by decide +kernel
private theorem other_w18_7045_stage8_2 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 131 989441 22175234 = (1682133, 53592490) := by decide +kernel
private theorem other_w18_7045_stage8_3 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 105 1682133 53592490 = (2104425, 83579330) := by decide +kernel
private theorem other_w18_7045_stage8_4 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 79 2104425 83579330 = (2258718, 98320016) := by decide +kernel
private theorem other_w18_7045_stage8_5 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 53 2258718 98320016 = (2263263, 98856883) := by decide +kernel
private theorem other_w18_7045_stage8_6 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 27 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem other_w18_7045_stage8_7 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 26 1 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem other_w18_7045_stage8_8 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w18_7045_stage8 rIL_other_w18_7045_stage8 400 1 0 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem other_w18_7045_stage8 : pluckerUGFast 131 39 39 15 170 15 = (2263263, 98856883) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage8 root_other_w18_7045_stage8 cm_other_w18_7045_stage8 rl_other_w18_7045_stage8
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage8_7]
  exact other_w18_7045_stage8_8
theorem w18_7045_stage8 : skewCheck 2901 3000 25000 15 ⟨96,131,39,39,15,11,131⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage8 rank_w18_7045_stage8 other_w18_7045_stage8 ug_w18_7045_stage8 (by decide +kernel)

private theorem stats_w18_7045_stage9 : triStatsFast 125 36 36 13 = (36288, 2583812, 818356) := by decide +kernel
private theorem rank_w18_7045_stage9_0 : triRankChunk 91 36 36 13 70 56 0 = 262534 := by decide +kernel
private theorem rank_w18_7045_stage9_1 : triRankChunk 91 36 36 13 56 0 262534 = 969170 := by decide +kernel
private theorem rank_w18_7045_stage9 : triRankFastB 91 125 36 36 13 = 969170 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage9_0]
  exact rank_w18_7045_stage9_1
private def cML_ug_w18_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_ug_w18_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331]
private theorem cMF_ug_w18_7045_stage9 : cFastB 36 36 13 161 36 36 = 336 := by decide +kernel
private theorem root_ug_w18_7045_stage9 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_ug_w18_7045_stage9 : buildCMid 36 36 13 161 (nmin (125 + 1) 36) 0 = cML_ug_w18_7045_stage9 := by decide +kernel
private theorem rl_ug_w18_7045_stage9 : buildRInf 11 336 200 1 = rIL_ug_w18_7045_stage9 := by decide +kernel
private theorem ug_w18_7045_stage9_0 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 26 171 0 0 = (177863, 2461808) := by decide +kernel
private theorem ug_w18_7045_stage9_1 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 26 145 177863 2461808 = (878887, 16924554) := by decide +kernel
private theorem ug_w18_7045_stage9_2 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 26 119 878887 16924554 = (1435287, 41230940) := by decide +kernel
private theorem ug_w18_7045_stage9_3 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 26 93 1435287 41230940 = (1764551, 64033902) := by decide +kernel
private theorem ug_w18_7045_stage9_4 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 26 67 1764551 64033902 = (1870760, 73938175) := by decide +kernel
private theorem ug_w18_7045_stage9_5 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 26 41 1870760 73938175 = (1872142, 74098317) := by decide +kernel
private theorem ug_w18_7045_stage9_6 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 26 15 1872142 74098317 = (1872142, 74098317) := by decide +kernel
private theorem ug_w18_7045_stage9_7 : pluckerChunk 125 36 36 13 161 11 18 cML_ug_w18_7045_stage9 rIL_ug_w18_7045_stage9 336 15 0 1872142 74098317 = (1872142, 74098317) := by decide +kernel
private theorem ug_w18_7045_stage9 : pluckerUGFast 125 36 36 13 161 11 = (1872142, 74098317) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage9 root_ug_w18_7045_stage9 cm_ug_w18_7045_stage9 rl_ug_w18_7045_stage9
  rw [show 36 + 161 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage9_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage9_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage9_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage9_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage9_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage9_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage9_6]
  exact ug_w18_7045_stage9_7
private def cML_other_w18_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_other_w18_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_other_w18_7045_stage9 : cFastB 36 36 13 161 36 36 = 336 := by decide +kernel
private theorem root_other_w18_7045_stage9 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_other_w18_7045_stage9 : buildCMid 36 36 13 161 (nmin (125 + 1) 36) 0 = cML_other_w18_7045_stage9 := by decide +kernel
private theorem rl_other_w18_7045_stage9 : buildRInf 13 336 200 1 = rIL_other_w18_7045_stage9 := by decide +kernel
private theorem other_w18_7045_stage9_0 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 26 171 0 0 = (174405, 2762850) := by decide +kernel
private theorem other_w18_7045_stage9_1 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 26 145 174405 2762850 = (858251, 18336313) := by decide +kernel
private theorem other_w18_7045_stage9_2 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 26 119 858251 18336313 = (1394449, 43000823) := by decide +kernel
private theorem other_w18_7045_stage9_3 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 26 93 1394449 43000823 = (1703511, 65111405) := by decide +kernel
private theorem other_w18_7045_stage9_4 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 26 67 1703511 65111405 = (1791983, 73535027) := by decide +kernel
private theorem other_w18_7045_stage9_5 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 26 41 1791983 73535027 = (1792312, 73574190) := by decide +kernel
private theorem other_w18_7045_stage9_6 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 26 15 1792312 73574190 = (1792312, 73574190) := by decide +kernel
private theorem other_w18_7045_stage9_7 : pluckerChunk 125 36 36 13 161 13 18 cML_other_w18_7045_stage9 rIL_other_w18_7045_stage9 336 15 0 1792312 73574190 = (1792312, 73574190) := by decide +kernel
private theorem other_w18_7045_stage9 : pluckerUGFast 125 36 36 13 161 13 = (1792312, 73574190) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage9 root_other_w18_7045_stage9 cm_other_w18_7045_stage9 rl_other_w18_7045_stage9
  rw [show 36 + 161 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage9_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage9_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage9_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage9_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage9_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage9_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage9_6]
  exact other_w18_7045_stage9_7
theorem w18_7045_stage9 : skewCheck 2901 3000 25000 13 ⟨91,125,36,36,13,11,142⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage9 rank_w18_7045_stage9 other_w18_7045_stage9 ug_w18_7045_stage9 (by decide +kernel)

private theorem stats_w18_7045_stage10 : triStatsFast 120 36 36 14 = (35535, 2441105, 809075) := by decide +kernel
private theorem rank_w18_7045_stage10_0 : triRankChunk 88 36 36 14 70 51 0 = 294445 := by decide +kernel
private theorem rank_w18_7045_stage10_1 : triRankChunk 88 36 36 14 51 0 294445 = 920045 := by decide +kernel
private theorem rank_w18_7045_stage10 : triRankFastB 88 120 36 36 14 = 920045 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage10_0]
  exact rank_w18_7045_stage10_1
private def cML_ug_w18_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_ug_w18_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333]
private theorem cMF_ug_w18_7045_stage10 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_ug_w18_7045_stage10 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_ug_w18_7045_stage10 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_ug_w18_7045_stage10 := by decide +kernel
private theorem rl_ug_w18_7045_stage10 : buildRInf 8 345 200 1 = rIL_ug_w18_7045_stage10 := by decide +kernel
private theorem ug_w18_7045_stage10_0 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 26 166 0 0 = (174405, 1890825) := by decide +kernel
private theorem ug_w18_7045_stage10_1 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 26 140 174405 1890825 = (879417, 13943378) := by decide +kernel
private theorem ug_w18_7045_stage10_2 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 26 114 879417 13943378 = (1443136, 36174626) := by decide +kernel
private theorem ug_w18_7045_stage10_3 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 26 88 1443136 36174626 = (1773635, 57633882) := by decide +kernel
private theorem ug_w18_7045_stage10_4 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 26 62 1773635 57633882 = (1877145, 66813432) := by decide +kernel
private theorem ug_w18_7045_stage10_5 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 26 36 1877145 66813432 = (1878611, 66975797) := by decide +kernel
private theorem ug_w18_7045_stage10_6 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 26 10 1878611 66975797 = (1878611, 66975797) := by decide +kernel
private theorem ug_w18_7045_stage10_7 : pluckerChunk 120 36 36 14 156 8 18 cML_ug_w18_7045_stage10 rIL_ug_w18_7045_stage10 345 10 0 1878611 66975797 = (1878611, 66975797) := by decide +kernel
private theorem ug_w18_7045_stage10 : pluckerUGFast 120 36 36 14 156 8 = (1878611, 66975797) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage10 root_ug_w18_7045_stage10 cm_ug_w18_7045_stage10 rl_ug_w18_7045_stage10
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage10_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage10_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage10_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage10_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage10_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage10_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage10_6]
  exact ug_w18_7045_stage10_7
private def cML_other_w18_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_other_w18_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_other_w18_7045_stage10 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_other_w18_7045_stage10 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_other_w18_7045_stage10 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_other_w18_7045_stage10 := by decide +kernel
private theorem rl_other_w18_7045_stage10 : buildRInf 14 345 200 1 = rIL_other_w18_7045_stage10 := by decide +kernel
private theorem other_w18_7045_stage10_0 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 26 166 0 0 = (164031, 2762829) := by decide +kernel
private theorem other_w18_7045_stage10_1 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 26 140 164031 2762829 = (815178, 18162553) := by decide +kernel
private theorem other_w18_7045_stage10_2 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 26 114 815178 18162553 = (1312883, 41461933) := by decide +kernel
private theorem other_w18_7045_stage10_3 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 26 88 1312883 41461933 = (1577368, 60556592) := by decide +kernel
private theorem other_w18_7045_stage10_4 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 26 62 1577368 60556592 = (1629023, 65452399) := by decide +kernel
private theorem other_w18_7045_stage10_5 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 26 36 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w18_7045_stage10_6 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 26 10 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w18_7045_stage10_7 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w18_7045_stage10 rIL_other_w18_7045_stage10 345 10 0 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w18_7045_stage10 : pluckerUGFast 120 36 36 14 156 14 = (1629023, 65452399) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage10 root_other_w18_7045_stage10 cm_other_w18_7045_stage10 rl_other_w18_7045_stage10
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage10_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage10_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage10_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage10_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage10_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage10_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage10_6]
  exact other_w18_7045_stage10_7
theorem w18_7045_stage10 : skewCheck 2901 3000 25000 14 ⟨88,120,36,36,14,8,114⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage10 rank_w18_7045_stage10 other_w18_7045_stage10 ug_w18_7045_stage10 (by decide +kernel)

private theorem stats_w18_7045_stage11 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w18_7045_stage11_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem rank_w18_7045_stage11_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
private theorem rank_w18_7045_stage11 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage11_0]
  exact rank_w18_7045_stage11_1
private def cML_ug_w18_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_ug_w18_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333]
private theorem cMF_ug_w18_7045_stage11 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_ug_w18_7045_stage11 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_ug_w18_7045_stage11 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_ug_w18_7045_stage11 := by decide +kernel
private theorem rl_ug_w18_7045_stage11 : buildRInf 8 336 200 1 = rIL_ug_w18_7045_stage11 := by decide +kernel
private theorem ug_w18_7045_stage11_0 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 26 160 0 0 = (167489, 1816037) := by decide +kernel
private theorem ug_w18_7045_stage11_1 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 26 134 167489 1816037 = (829825, 13327982) := by decide +kernel
private theorem ug_w18_7045_stage11_2 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 26 108 829825 13327982 = (1341635, 33859324) := by decide +kernel
private theorem ug_w18_7045_stage11_3 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 26 82 1341635 33859324 = (1626309, 52499218) := by decide +kernel
private theorem ug_w18_7045_stage11_4 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 26 56 1626309 52499218 = (1697123, 58762472) := by decide +kernel
private theorem ug_w18_7045_stage11_5 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 26 30 1697123 58762472 = (1697224, 58773780) := by decide +kernel
private theorem ug_w18_7045_stage11_6 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 26 4 1697224 58773780 = (1697224, 58773780) := by decide +kernel
private theorem ug_w18_7045_stage11_7 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage11 rIL_ug_w18_7045_stage11 336 4 0 1697224 58773780 = (1697224, 58773780) := by decide +kernel
private theorem ug_w18_7045_stage11 : pluckerUGFast 116 35 35 15 151 8 = (1697224, 58773780) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage11 root_ug_w18_7045_stage11 cm_ug_w18_7045_stage11 rl_ug_w18_7045_stage11
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage11_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage11_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage11_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage11_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage11_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage11_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage11_6]
  exact ug_w18_7045_stage11_7
private def cML_other_w18_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_other_w18_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w18_7045_stage11 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_other_w18_7045_stage11 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_other_w18_7045_stage11 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_other_w18_7045_stage11 := by decide +kernel
private theorem rl_other_w18_7045_stage11 : buildRInf 15 336 200 1 = rIL_other_w18_7045_stage11 := by decide +kernel
private theorem other_w18_7045_stage11_0 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 26 160 0 0 = (155386, 2772860) := by decide +kernel
private theorem other_w18_7045_stage11_1 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 26 134 155386 2772860 = (755992, 17790913) := by decide +kernel
private theorem other_w18_7045_stage11_2 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 26 108 755992 17790913 = (1194586, 39057561) := by decide +kernel
private theorem other_w18_7045_stage11_3 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 26 82 1194586 39057561 = (1406049, 54625843) := by decide +kernel
private theorem other_w18_7045_stage11_4 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 26 56 1406049 54625843 = (1431502, 57053578) := by decide +kernel
private theorem other_w18_7045_stage11_5 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 26 30 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w18_7045_stage11_6 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 26 4 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w18_7045_stage11_7 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w18_7045_stage11 rIL_other_w18_7045_stage11 336 4 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w18_7045_stage11 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage11 root_other_w18_7045_stage11 cm_other_w18_7045_stage11 rl_other_w18_7045_stage11
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage11_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage11_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage11_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage11_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage11_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage11_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage11_6]
  exact other_w18_7045_stage11_7
theorem w18_7045_stage11 : skewCheck 2901 3000 25000 15 ⟨85,116,35,35,15,8,123⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage11 rank_w18_7045_stage11 other_w18_7045_stage11 ug_w18_7045_stage11 (by decide +kernel)

private theorem stats_w18_7045_stage12 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w18_7045_stage12_0 : triRankChunk 82 34 34 15 70 43 0 = 292630 := by decide +kernel
private theorem rank_w18_7045_stage12_1 : triRankChunk 82 34 34 15 43 0 292630 = 738150 := by decide +kernel
private theorem rank_w18_7045_stage12 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage12_0]
  exact rank_w18_7045_stage12_1
private def cML_ug_w18_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_ug_w18_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312]
private theorem cMF_ug_w18_7045_stage12 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_ug_w18_7045_stage12 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_ug_w18_7045_stage12 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_ug_w18_7045_stage12 := by decide +kernel
private theorem rl_ug_w18_7045_stage12 : buildRInf 8 320 200 1 = rIL_ug_w18_7045_stage12 := by decide +kernel
private theorem ug_w18_7045_stage12_0 : pluckerChunk 112 34 34 15 146 8 17 cML_ug_w18_7045_stage12 rIL_ug_w18_7045_stage12 320 26 154 0 0 = (160573, 1741249) := by decide +kernel
private theorem ug_w18_7045_stage12_1 : pluckerChunk 112 34 34 15 146 8 17 cML_ug_w18_7045_stage12 rIL_ug_w18_7045_stage12 320 26 128 160573 1741249 = (768424, 12576705) := by decide +kernel
private theorem ug_w18_7045_stage12_2 : pluckerChunk 112 34 34 15 146 8 17 cML_ug_w18_7045_stage12 rIL_ug_w18_7045_stage12 320 26 102 768424 12576705 = (1218796, 31039877) := by decide +kernel
private theorem ug_w18_7045_stage12_3 : pluckerChunk 112 34 34 15 146 8 17 cML_ug_w18_7045_stage12 rIL_ug_w18_7045_stage12 320 26 76 1218796 31039877 = (1452848, 46531352) := by decide +kernel
private theorem ug_w18_7045_stage12_4 : pluckerChunk 112 34 34 15 146 8 17 cML_ug_w18_7045_stage12 rIL_ug_w18_7045_stage12 320 26 50 1452848 46531352 = (1495252, 50273984) := by decide +kernel
private theorem ug_w18_7045_stage12_5 : pluckerChunk 112 34 34 15 146 8 17 cML_ug_w18_7045_stage12 rIL_ug_w18_7045_stage12 320 26 24 1495252 50273984 = (1495252, 50273984) := by decide +kernel
private theorem ug_w18_7045_stage12_6 : pluckerChunk 112 34 34 15 146 8 17 cML_ug_w18_7045_stage12 rIL_ug_w18_7045_stage12 320 24 0 1495252 50273984 = (1495252, 50273984) := by decide +kernel
private theorem ug_w18_7045_stage12 : pluckerUGFast 112 34 34 15 146 8 = (1495252, 50273984) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage12 root_ug_w18_7045_stage12 cm_ug_w18_7045_stage12 rl_ug_w18_7045_stage12
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage12_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage12_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage12_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage12_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage12_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage12_5]
  exact ug_w18_7045_stage12_6
private def cML_other_w18_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_other_w18_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w18_7045_stage12 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_other_w18_7045_stage12 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_other_w18_7045_stage12 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_other_w18_7045_stage12 := by decide +kernel
private theorem rl_other_w18_7045_stage12 : buildRInf 15 320 200 1 = rIL_other_w18_7045_stage12 := by decide +kernel
private theorem other_w18_7045_stage12_0 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w18_7045_stage12 rIL_other_w18_7045_stage12 320 26 154 0 0 = (148470, 2649660) := by decide +kernel
private theorem other_w18_7045_stage12_1 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w18_7045_stage12 rIL_other_w18_7045_stage12 320 26 128 148470 2649660 = (696600, 16601437) := by decide +kernel
private theorem other_w18_7045_stage12_2 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w18_7045_stage12 rIL_other_w18_7045_stage12 320 26 102 696600 16601437 = (1077994, 35386775) := by decide +kernel
private theorem other_w18_7045_stage12_3 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w18_7045_stage12 rIL_other_w18_7045_stage12 320 26 76 1077994 35386775 = (1243218, 47625568) := by decide +kernel
private theorem other_w18_7045_stage12_4 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w18_7045_stage12 rIL_other_w18_7045_stage12 320 26 50 1243218 47625568 = (1254474, 48700820) := by decide +kernel
private theorem other_w18_7045_stage12_5 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w18_7045_stage12 rIL_other_w18_7045_stage12 320 26 24 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w18_7045_stage12_6 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w18_7045_stage12 rIL_other_w18_7045_stage12 320 24 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w18_7045_stage12 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage12 root_other_w18_7045_stage12 cm_other_w18_7045_stage12 rl_other_w18_7045_stage12
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage12_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage12_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage12_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage12_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage12_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage12_5]
  exact other_w18_7045_stage12_6
theorem w18_7045_stage12 : skewCheck 2901 3000 25000 15 ⟨82,112,34,34,15,8,133⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage12 rank_w18_7045_stage12 other_w18_7045_stage12 ug_w18_7045_stage12 (by decide +kernel)

private theorem stats_w18_7045_stage13 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w18_7045_stage13_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem rank_w18_7045_stage13_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
private theorem rank_w18_7045_stage13 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage13_0]
  exact rank_w18_7045_stage13_1
private def cML_ug_w18_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_ug_w18_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333]
private theorem cMF_ug_w18_7045_stage13 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_ug_w18_7045_stage13 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_ug_w18_7045_stage13 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_ug_w18_7045_stage13 := by decide +kernel
private theorem rl_ug_w18_7045_stage13 : buildRInf 8 336 200 1 = rIL_ug_w18_7045_stage13 := by decide +kernel
private theorem ug_w18_7045_stage13_0 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 26 160 0 0 = (167489, 1816037) := by decide +kernel
private theorem ug_w18_7045_stage13_1 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 26 134 167489 1816037 = (829825, 13327982) := by decide +kernel
private theorem ug_w18_7045_stage13_2 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 26 108 829825 13327982 = (1341635, 33859324) := by decide +kernel
private theorem ug_w18_7045_stage13_3 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 26 82 1341635 33859324 = (1626309, 52499218) := by decide +kernel
private theorem ug_w18_7045_stage13_4 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 26 56 1626309 52499218 = (1697123, 58762472) := by decide +kernel
private theorem ug_w18_7045_stage13_5 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 26 30 1697123 58762472 = (1697224, 58773780) := by decide +kernel
private theorem ug_w18_7045_stage13_6 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 26 4 1697224 58773780 = (1697224, 58773780) := by decide +kernel
private theorem ug_w18_7045_stage13_7 : pluckerChunk 116 35 35 15 151 8 18 cML_ug_w18_7045_stage13 rIL_ug_w18_7045_stage13 336 4 0 1697224 58773780 = (1697224, 58773780) := by decide +kernel
private theorem ug_w18_7045_stage13 : pluckerUGFast 116 35 35 15 151 8 = (1697224, 58773780) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage13 root_ug_w18_7045_stage13 cm_ug_w18_7045_stage13 rl_ug_w18_7045_stage13
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage13_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage13_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage13_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage13_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage13_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage13_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage13_6]
  exact ug_w18_7045_stage13_7
private def cML_other_w18_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_other_w18_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325]
private theorem cMF_other_w18_7045_stage13 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_other_w18_7045_stage13 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_other_w18_7045_stage13 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_other_w18_7045_stage13 := by decide +kernel
private theorem rl_other_w18_7045_stage13 : buildRInf 17 336 200 1 = rIL_other_w18_7045_stage13 := by decide +kernel
private theorem other_w18_7045_stage13_0 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 26 160 0 0 = (151928, 3015116) := by decide +kernel
private theorem other_w18_7045_stage13_1 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 26 134 151928 3015116 = (736113, 18812759) := by decide +kernel
private theorem other_w18_7045_stage13_2 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 26 108 736113 18812759 = (1156585, 40062195) := by decide +kernel
private theorem other_w18_7045_stage13_3 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 26 82 1156585 40062195 = (1349960, 54673565) := by decide +kernel
private theorem other_w18_7045_stage13_4 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 26 56 1349960 54673565 = (1368151, 56441540) := by decide +kernel
private theorem other_w18_7045_stage13_5 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 26 30 1368151 56441540 = (1368151, 56441540) := by decide +kernel
private theorem other_w18_7045_stage13_6 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 26 4 1368151 56441540 = (1368151, 56441540) := by decide +kernel
private theorem other_w18_7045_stage13_7 : pluckerChunk 116 35 35 15 151 17 18 cML_other_w18_7045_stage13 rIL_other_w18_7045_stage13 336 4 0 1368151 56441540 = (1368151, 56441540) := by decide +kernel
private theorem other_w18_7045_stage13 : pluckerUGFast 116 35 35 15 151 17 = (1368151, 56441540) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage13 root_other_w18_7045_stage13 cm_other_w18_7045_stage13 rl_other_w18_7045_stage13
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage13_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage13_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage13_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage13_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage13_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage13_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage13_6]
  exact other_w18_7045_stage13_7
theorem w18_7045_stage13 : skewCheck 2901 3000 25000 17 ⟨85,116,35,35,15,8,142⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage13 rank_w18_7045_stage13 other_w18_7045_stage13 ug_w18_7045_stage13 (by decide +kernel)

private theorem stats_w18_7045_stage14 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w18_7045_stage14_0 : triRankChunk 77 32 32 14 70 36 0 = 279555 := by decide +kernel
private theorem rank_w18_7045_stage14_1 : triRankChunk 77 32 32 14 36 0 279555 = 580040 := by decide +kernel
private theorem rank_w18_7045_stage14 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage14_0]
  exact rank_w18_7045_stage14_1
private def cML_ug_w18_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_ug_w18_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279]
private theorem cMF_ug_w18_7045_stage14 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_ug_w18_7045_stage14 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_ug_w18_7045_stage14 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_ug_w18_7045_stage14 := by decide +kernel
private theorem rl_ug_w18_7045_stage14 : buildRInf 6 285 200 1 = rIL_ug_w18_7045_stage14 := by decide +kernel
private theorem ug_w18_7045_stage14_0 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w18_7045_stage14 rIL_ug_w18_7045_stage14 285 26 143 0 0 = (151928, 1343908) := by decide +kernel
private theorem ug_w18_7045_stage14_1 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w18_7045_stage14 rIL_ug_w18_7045_stage14 285 26 117 151928 1343908 = (673477, 9924801) := by decide +kernel
private theorem ug_w18_7045_stage14_2 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w18_7045_stage14 rIL_ug_w18_7045_stage14 285 26 91 673477 9924801 = (1036528, 24435544) := by decide +kernel
private theorem ug_w18_7045_stage14_3 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w18_7045_stage14 rIL_ug_w18_7045_stage14 285 26 65 1036528 24435544 = (1206958, 35479373) := by decide +kernel
private theorem ug_w18_7045_stage14_4 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w18_7045_stage14 rIL_ug_w18_7045_stage14 285 26 39 1206958 35479373 = (1226458, 37154749) := by decide +kernel
private theorem ug_w18_7045_stage14_5 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w18_7045_stage14 rIL_ug_w18_7045_stage14 285 26 13 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w18_7045_stage14_6 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w18_7045_stage14 rIL_ug_w18_7045_stage14 285 13 0 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w18_7045_stage14 : pluckerUGFast 105 32 32 14 137 6 = (1226458, 37154749) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage14 root_ug_w18_7045_stage14 cm_ug_w18_7045_stage14 rl_ug_w18_7045_stage14
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage14_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage14_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage14_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage14_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage14_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage14_5]
  exact ug_w18_7045_stage14_6
private def cML_other_w18_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_other_w18_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_other_w18_7045_stage14 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_other_w18_7045_stage14 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_other_w18_7045_stage14 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_other_w18_7045_stage14 := by decide +kernel
private theorem rl_other_w18_7045_stage14 : buildRInf 14 285 200 1 = rIL_other_w18_7045_stage14 := by decide +kernel
private theorem other_w18_7045_stage14_0 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w18_7045_stage14 rIL_other_w18_7045_stage14 285 26 143 0 0 = (138096, 2326764) := by decide +kernel
private theorem other_w18_7045_stage14_1 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w18_7045_stage14 rIL_other_w18_7045_stage14 285 26 117 138096 2326764 = (594782, 13954105) := by decide +kernel
private theorem other_w18_7045_stage14_2 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w18_7045_stage14 rIL_other_w18_7045_stage14 285 26 91 594782 13954105 = (884227, 28378970) := by decide +kernel
private theorem other_w18_7045_stage14_3 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w18_7045_stage14 rIL_other_w18_7045_stage14 285 26 65 884227 28378970 = (982797, 35654841) := by decide +kernel
private theorem other_w18_7045_stage14_4 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w18_7045_stage14 rIL_other_w18_7045_stage14 285 26 39 982797 35654841 = (984117, 35781496) := by decide +kernel
private theorem other_w18_7045_stage14_5 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w18_7045_stage14 rIL_other_w18_7045_stage14 285 26 13 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w18_7045_stage14_6 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w18_7045_stage14 rIL_other_w18_7045_stage14 285 13 0 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w18_7045_stage14 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage14 root_other_w18_7045_stage14 cm_other_w18_7045_stage14 rl_other_w18_7045_stage14
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage14_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage14_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage14_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage14_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage14_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage14_5]
  exact other_w18_7045_stage14_6
theorem w18_7045_stage14 : skewCheck 2901 3000 25000 14 ⟨77,105,32,32,14,6,117⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage14 rank_w18_7045_stage14 other_w18_7045_stage14 ug_w18_7045_stage14 (by decide +kernel)

private theorem stats_w18_7045_stage15 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w18_7045_stage15_0 : triRankChunk 74 30 30 13 70 32 0 = 254313 := by decide +kernel
private theorem rank_w18_7045_stage15_1 : triRankChunk 74 30 30 13 32 0 254313 = 478236 := by decide +kernel
private theorem rank_w18_7045_stage15 : triRankFastB 74 101 30 30 13 = 478236 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage15_0]
  exact rank_w18_7045_stage15_1
private def cML_ug_w18_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_ug_w18_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem cMF_ug_w18_7045_stage15 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_ug_w18_7045_stage15 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage15 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_ug_w18_7045_stage15 := by decide +kernel
private theorem rl_ug_w18_7045_stage15 : buildRInf 6 252 200 1 = rIL_ug_w18_7045_stage15 := by decide +kernel
private theorem ug_w18_7045_stage15_0 : pluckerChunk 101 30 30 13 131 6 15 cML_ug_w18_7045_stage15 rIL_ug_w18_7045_stage15 252 26 135 0 0 = (145012, 1282952) := by decide +kernel
private theorem ug_w18_7045_stage15_1 : pluckerChunk 101 30 30 13 131 6 15 cML_ug_w18_7045_stage15 rIL_ug_w18_7045_stage15 252 26 109 145012 1282952 = (587505, 9090047) := by decide +kernel
private theorem ug_w18_7045_stage15_2 : pluckerChunk 101 30 30 13 131 6 15 cML_ug_w18_7045_stage15 rIL_ug_w18_7045_stage15 252 26 83 587505 9090047 = (875091, 21154853) := by decide +kernel
private theorem ug_w18_7045_stage15_3 : pluckerChunk 101 30 30 13 131 6 15 cML_ug_w18_7045_stage15 rIL_ug_w18_7045_stage15 252 26 57 875091 21154853 = (992734, 28956606) := by decide +kernel
private theorem ug_w18_7045_stage15_4 : pluckerChunk 101 30 30 13 131 6 15 cML_ug_w18_7045_stage15 rIL_ug_w18_7045_stage15 252 26 31 992734 28956606 = (999321, 29529196) := by decide +kernel
private theorem ug_w18_7045_stage15_5 : pluckerChunk 101 30 30 13 131 6 15 cML_ug_w18_7045_stage15 rIL_ug_w18_7045_stage15 252 26 5 999321 29529196 = (999321, 29529196) := by decide +kernel
private theorem ug_w18_7045_stage15_6 : pluckerChunk 101 30 30 13 131 6 15 cML_ug_w18_7045_stage15 rIL_ug_w18_7045_stage15 252 5 0 999321 29529196 = (999321, 29529196) := by decide +kernel
private theorem ug_w18_7045_stage15 : pluckerUGFast 101 30 30 13 131 6 = (999321, 29529196) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage15 root_ug_w18_7045_stage15 cm_ug_w18_7045_stage15 rl_ug_w18_7045_stage15
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage15_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage15_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage15_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage15_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage15_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage15_5]
  exact ug_w18_7045_stage15_6
private def cML_other_w18_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_other_w18_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_other_w18_7045_stage15 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_other_w18_7045_stage15 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage15 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_other_w18_7045_stage15 := by decide +kernel
private theorem rl_other_w18_7045_stage15 : buildRInf 13 252 200 1 = rIL_other_w18_7045_stage15 := by decide +kernel
private theorem other_w18_7045_stage15_0 : pluckerChunk 101 30 30 13 131 13 15 cML_other_w18_7045_stage15 rIL_other_w18_7045_stage15 252 26 135 0 0 = (132909, 2106642) := by decide +kernel
private theorem other_w18_7045_stage15_1 : pluckerChunk 101 30 30 13 131 13 15 cML_other_w18_7045_stage15 rIL_other_w18_7045_stage15 252 26 109 132909 2106642 = (523600, 12106257) := by decide +kernel
private theorem other_w18_7045_stage15_2 : pluckerChunk 101 30 30 13 131 13 15 cML_other_w18_7045_stage15 rIL_other_w18_7045_stage15 252 26 83 523600 12106257 = (754844, 23771027) := by decide +kernel
private theorem other_w18_7045_stage15_3 : pluckerChunk 101 30 30 13 131 13 15 cML_other_w18_7045_stage15 rIL_other_w18_7045_stage15 252 26 57 754844 23771027 = (819831, 28555971) := by decide +kernel
private theorem other_w18_7045_stage15_4 : pluckerChunk 101 30 30 13 131 13 15 cML_other_w18_7045_stage15 rIL_other_w18_7045_stage15 252 26 31 819831 28555971 = (819910, 28563655) := by decide +kernel
private theorem other_w18_7045_stage15_5 : pluckerChunk 101 30 30 13 131 13 15 cML_other_w18_7045_stage15 rIL_other_w18_7045_stage15 252 26 5 819910 28563655 = (819910, 28563655) := by decide +kernel
private theorem other_w18_7045_stage15_6 : pluckerChunk 101 30 30 13 131 13 15 cML_other_w18_7045_stage15 rIL_other_w18_7045_stage15 252 5 0 819910 28563655 = (819910, 28563655) := by decide +kernel
private theorem other_w18_7045_stage15 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage15 root_other_w18_7045_stage15 cm_other_w18_7045_stage15 rl_other_w18_7045_stage15
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage15_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage15_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage15_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage15_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage15_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage15_5]
  exact other_w18_7045_stage15_6
theorem w18_7045_stage15 : skewCheck 2901 3000 25000 13 ⟨74,101,30,30,13,6,124⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage15 rank_w18_7045_stage15 other_w18_7045_stage15 ug_w18_7045_stage15 (by decide +kernel)

private theorem stats_w18_7045_stage16 : triStatsFast 104 30 30 13 = (22680, 1344021, 435792) := by decide +kernel
private theorem rank_w18_7045_stage16_0 : triRankChunk 76 30 30 13 70 35 0 = 243732 := by decide +kernel
private theorem rank_w18_7045_stage16_1 : triRankChunk 76 30 30 13 35 0 243732 = 508731 := by decide +kernel
private theorem rank_w18_7045_stage16 : triRankFastB 76 104 30 30 13 = 508731 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage16_0]
  exact rank_w18_7045_stage16_1
private def cML_ug_w18_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_ug_w18_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem cMF_ug_w18_7045_stage16 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_ug_w18_7045_stage16 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage16 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_ug_w18_7045_stage16 := by decide +kernel
private theorem rl_ug_w18_7045_stage16 : buildRInf 6 252 200 1 = rIL_ug_w18_7045_stage16 := by decide +kernel
private theorem ug_w18_7045_stage16_0 : pluckerChunk 104 30 30 13 134 6 15 cML_ug_w18_7045_stage16 rIL_ug_w18_7045_stage16 252 26 138 0 0 = (150199, 1328669) := by decide +kernel
private theorem ug_w18_7045_stage16_1 : pluckerChunk 104 30 30 13 134 6 15 cML_ug_w18_7045_stage16 rIL_ug_w18_7045_stage16 252 26 112 150199 1328669 = (611928, 9484967) := by decide +kernel
private theorem ug_w18_7045_stage16_2 : pluckerChunk 104 30 30 13 134 6 15 cML_ug_w18_7045_stage16 rIL_ug_w18_7045_stage16 252 26 86 611928 9484967 = (919170, 22397087) := by decide +kernel
private theorem ug_w18_7045_stage16_3 : pluckerChunk 104 30 30 13 134 6 15 cML_ug_w18_7045_stage16 rIL_ug_w18_7045_stage16 252 26 60 919170 22397087 = (1056141, 31531349) := by decide +kernel
private theorem ug_w18_7045_stage16_4 : pluckerChunk 104 30 30 13 134 6 15 cML_ug_w18_7045_stage16 rIL_ug_w18_7045_stage16 252 26 34 1056141 31531349 = (1067889, 32558551) := by decide +kernel
private theorem ug_w18_7045_stage16_5 : pluckerChunk 104 30 30 13 134 6 15 cML_ug_w18_7045_stage16 rIL_ug_w18_7045_stage16 252 26 8 1067889 32558551 = (1067889, 32558551) := by decide +kernel
private theorem ug_w18_7045_stage16_6 : pluckerChunk 104 30 30 13 134 6 15 cML_ug_w18_7045_stage16 rIL_ug_w18_7045_stage16 252 8 0 1067889 32558551 = (1067889, 32558551) := by decide +kernel
private theorem ug_w18_7045_stage16 : pluckerUGFast 104 30 30 13 134 6 = (1067889, 32558551) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage16 root_ug_w18_7045_stage16 cm_ug_w18_7045_stage16 rl_ug_w18_7045_stage16
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage16_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage16_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage16_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage16_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage16_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage16_5]
  exact ug_w18_7045_stage16_6
private def cML_other_w18_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_other_w18_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_other_w18_7045_stage16 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_other_w18_7045_stage16 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage16 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_other_w18_7045_stage16 := by decide +kernel
private theorem rl_other_w18_7045_stage16 : buildRInf 14 252 200 1 = rIL_other_w18_7045_stage16 := by decide +kernel
private theorem other_w18_7045_stage16_0 : pluckerChunk 104 30 30 13 134 14 15 cML_other_w18_7045_stage16 rIL_other_w18_7045_stage16 252 26 138 0 0 = (136367, 2297693) := by decide +kernel
private theorem other_w18_7045_stage16_1 : pluckerChunk 104 30 30 13 134 14 15 cML_other_w18_7045_stage16 rIL_other_w18_7045_stage16 252 26 112 136367 2297693 = (539679, 13044404) := by decide +kernel
private theorem other_w18_7045_stage16_2 : pluckerChunk 104 30 30 13 134 14 15 cML_other_w18_7045_stage16 rIL_other_w18_7045_stage16 252 26 86 539679 13044404 = (783767, 25628222) := by decide +kernel
private theorem other_w18_7045_stage16_3 : pluckerChunk 104 30 30 13 134 14 15 cML_other_w18_7045_stage16 rIL_other_w18_7045_stage16 252 26 60 783767 25628222 = (859904, 31348544) := by decide +kernel
private theorem other_w18_7045_stage16_4 : pluckerChunk 104 30 30 13 134 14 15 cML_other_w18_7045_stage16 rIL_other_w18_7045_stage16 252 26 34 859904 31348544 = (860283, 31385604) := by decide +kernel
private theorem other_w18_7045_stage16_5 : pluckerChunk 104 30 30 13 134 14 15 cML_other_w18_7045_stage16 rIL_other_w18_7045_stage16 252 26 8 860283 31385604 = (860283, 31385604) := by decide +kernel
private theorem other_w18_7045_stage16_6 : pluckerChunk 104 30 30 13 134 14 15 cML_other_w18_7045_stage16 rIL_other_w18_7045_stage16 252 8 0 860283 31385604 = (860283, 31385604) := by decide +kernel
private theorem other_w18_7045_stage16 : pluckerUGFast 104 30 30 13 134 14 = (860283, 31385604) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage16 root_other_w18_7045_stage16 cm_other_w18_7045_stage16 rl_other_w18_7045_stage16
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage16_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage16_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage16_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage16_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage16_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage16_5]
  exact other_w18_7045_stage16_6
theorem w18_7045_stage16 : skewCheck 2901 3000 25000 14 ⟨76,104,30,30,13,6,132⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage16 rank_w18_7045_stage16 other_w18_7045_stage16 ug_w18_7045_stage16 (by decide +kernel)

private theorem stats_w18_7045_stage17 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w18_7045_stage17_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem rank_w18_7045_stage17_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
private theorem rank_w18_7045_stage17 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage17_0]
  exact rank_w18_7045_stage17_1
private def cML_ug_w18_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_ug_w18_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w18_7045_stage17 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_ug_w18_7045_stage17 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage17 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_ug_w18_7045_stage17 := by decide +kernel
private theorem rl_ug_w18_7045_stage17 : buildRInf 5 238 200 1 = rIL_ug_w18_7045_stage17 := by decide +kernel
private theorem ug_w18_7045_stage17_0 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage17 rIL_ug_w18_7045_stage17 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem ug_w18_7045_stage17_1 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage17 rIL_ug_w18_7045_stage17 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem ug_w18_7045_stage17_2 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage17 rIL_ug_w18_7045_stage17 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem ug_w18_7045_stage17_3 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage17 rIL_ug_w18_7045_stage17 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem ug_w18_7045_stage17_4 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage17 rIL_ug_w18_7045_stage17 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem ug_w18_7045_stage17_5 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage17 rIL_ug_w18_7045_stage17 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
private theorem ug_w18_7045_stage17 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage17 root_ug_w18_7045_stage17 cm_ug_w18_7045_stage17 rl_ug_w18_7045_stage17
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage17_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage17_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage17_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage17_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage17_4]
  exact ug_w18_7045_stage17_5
private def cML_other_w18_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_other_w18_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_other_w18_7045_stage17 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_other_w18_7045_stage17 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage17 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_other_w18_7045_stage17 := by decide +kernel
private theorem rl_other_w18_7045_stage17 : buildRInf 13 238 200 1 = rIL_other_w18_7045_stage17 := by decide +kernel
private theorem other_w18_7045_stage17_0 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w18_7045_stage17 rIL_other_w18_7045_stage17 238 26 130 0 0 = (127722, 2024616) := by decide +kernel
private theorem other_w18_7045_stage17_1 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w18_7045_stage17 rIL_other_w18_7045_stage17 238 26 104 127722 2024616 = (479932, 11244060) := by decide +kernel
private theorem other_w18_7045_stage17_2 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w18_7045_stage17 rIL_other_w18_7045_stage17 238 26 78 479932 11244060 = (677506, 21350143) := by decide +kernel
private theorem other_w18_7045_stage17_3 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w18_7045_stage17 rIL_other_w18_7045_stage17 238 26 52 677506 21350143 = (722302, 24643746) := by decide +kernel
private theorem other_w18_7045_stage17_4 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w18_7045_stage17 rIL_other_w18_7045_stage17 238 26 26 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem other_w18_7045_stage17_5 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w18_7045_stage17 rIL_other_w18_7045_stage17 238 26 0 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem other_w18_7045_stage17 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage17 root_other_w18_7045_stage17 cm_other_w18_7045_stage17 rl_other_w18_7045_stage17
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage17_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage17_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage17_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage17_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage17_4]
  exact other_w18_7045_stage17_5
theorem w18_7045_stage17 : skewCheck 2901 3000 25000 13 ⟨72,98,29,29,13,5,119⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage17 rank_w18_7045_stage17 other_w18_7045_stage17 ug_w18_7045_stage17 (by decide +kernel)

private theorem stats_w18_7045_stage18 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w18_7045_stage18_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem rank_w18_7045_stage18_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
private theorem rank_w18_7045_stage18 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage18_0]
  exact rank_w18_7045_stage18_1
private def cML_ug_w18_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w18_7045_stage18 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage18 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage18 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_ug_w18_7045_stage18 := by decide +kernel
private theorem rl_ug_w18_7045_stage18 : buildRInf 5 221 200 1 = rIL_ug_w18_7045_stage18 := by decide +kernel
private theorem ug_w18_7045_stage18_0 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w18_7045_stage18 rIL_ug_w18_7045_stage18 221 26 123 0 0 = (132909, 1043370) := by decide +kernel
private theorem ug_w18_7045_stage18_1 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w18_7045_stage18 rIL_ug_w18_7045_stage18 221 26 97 132909 1043370 = (485261, 7263508) := by decide +kernel
private theorem ug_w18_7045_stage18_2 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w18_7045_stage18 rIL_ug_w18_7045_stage18 221 26 71 485261 7263508 = (694002, 16079419) := by decide +kernel
private theorem ug_w18_7045_stage18_3 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w18_7045_stage18 rIL_ug_w18_7045_stage18 221 26 45 694002 16079419 = (756948, 20197286) := by decide +kernel
private theorem ug_w18_7045_stage18_4 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w18_7045_stage18 rIL_ug_w18_7045_stage18 221 26 19 756948 20197286 = (757407, 20237011) := by decide +kernel
private theorem ug_w18_7045_stage18_5 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w18_7045_stage18 rIL_ug_w18_7045_stage18 221 19 0 757407 20237011 = (757407, 20237011) := by decide +kernel
private theorem ug_w18_7045_stage18 : pluckerUGFast 93 28 28 12 121 5 = (757407, 20237011) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage18 root_ug_w18_7045_stage18 cm_ug_w18_7045_stage18 rl_ug_w18_7045_stage18
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage18_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage18_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage18_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage18_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage18_4]
  exact ug_w18_7045_stage18_5
private def cML_other_w18_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w18_7045_stage18 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage18 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage18 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_other_w18_7045_stage18 := by decide +kernel
private theorem rl_other_w18_7045_stage18 : buildRInf 12 221 200 1 = rIL_other_w18_7045_stage18 := by decide +kernel
private theorem other_w18_7045_stage18_0 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w18_7045_stage18 rIL_other_w18_7045_stage18 221 26 123 0 0 = (120806, 1794442) := by decide +kernel
private theorem other_w18_7045_stage18_1 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w18_7045_stage18 rIL_other_w18_7045_stage18 221 26 97 120806 1794442 = (425582, 9665473) := by decide +kernel
private theorem other_w18_7045_stage18_2 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w18_7045_stage18 rIL_other_w18_7045_stage18 221 26 71 425582 9665473 = (583727, 17700552) := by decide +kernel
private theorem other_w18_7045_stage18_3 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w18_7045_stage18 rIL_other_w18_7045_stage18 221 26 45 583727 17700552 = (608922, 19521246) := by decide +kernel
private theorem other_w18_7045_stage18_4 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w18_7045_stage18 rIL_other_w18_7045_stage18 221 26 19 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem other_w18_7045_stage18_5 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w18_7045_stage18 rIL_other_w18_7045_stage18 221 19 0 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem other_w18_7045_stage18 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage18 root_other_w18_7045_stage18 cm_other_w18_7045_stage18 rl_other_w18_7045_stage18
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage18_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage18_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage18_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage18_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage18_4]
  exact other_w18_7045_stage18_5
theorem w18_7045_stage18 : skewCheck 2901 3000 25000 12 ⟨68,93,28,28,12,5,124⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage18 rank_w18_7045_stage18 other_w18_7045_stage18 ug_w18_7045_stage18 (by decide +kernel)

private theorem stats_w18_7045_stage19 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w18_7045_stage19_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem rank_w18_7045_stage19_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
private theorem rank_w18_7045_stage19 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage19_0]
  exact rank_w18_7045_stage19_1
private def cML_ug_w18_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_ug_w18_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w18_7045_stage19 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_ug_w18_7045_stage19 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage19 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_ug_w18_7045_stage19 := by decide +kernel
private theorem rl_ug_w18_7045_stage19 : buildRInf 5 238 200 1 = rIL_ug_w18_7045_stage19 := by decide +kernel
private theorem ug_w18_7045_stage19_0 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage19 rIL_ug_w18_7045_stage19 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem ug_w18_7045_stage19_1 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage19 rIL_ug_w18_7045_stage19 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem ug_w18_7045_stage19_2 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage19 rIL_ug_w18_7045_stage19 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem ug_w18_7045_stage19_3 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage19 rIL_ug_w18_7045_stage19 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem ug_w18_7045_stage19_4 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage19 rIL_ug_w18_7045_stage19 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem ug_w18_7045_stage19_5 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage19 rIL_ug_w18_7045_stage19 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
private theorem ug_w18_7045_stage19 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage19 root_ug_w18_7045_stage19 cm_ug_w18_7045_stage19 rl_ug_w18_7045_stage19
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage19_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage19_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage19_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage19_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage19_4]
  exact ug_w18_7045_stage19_5
private def cML_other_w18_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_other_w18_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_other_w18_7045_stage19 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_other_w18_7045_stage19 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage19 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_other_w18_7045_stage19 := by decide +kernel
private theorem rl_other_w18_7045_stage19 : buildRInf 14 238 200 1 = rIL_other_w18_7045_stage19 := by decide +kernel
private theorem other_w18_7045_stage19_0 : pluckerChunk 98 29 29 13 127 14 15 cML_other_w18_7045_stage19 rIL_other_w18_7045_stage19 238 26 130 0 0 = (125993, 2123267) := by decide +kernel
private theorem other_w18_7045_stage19_1 : pluckerChunk 98 29 29 13 127 14 15 cML_other_w18_7045_stage19 rIL_other_w18_7045_stage19 238 26 104 125993 2123267 = (471889, 11530718) := by decide +kernel
private theorem other_w18_7045_stage19_2 : pluckerChunk 98 29 29 13 127 14 15 cML_other_w18_7045_stage19 rIL_other_w18_7045_stage19 238 26 78 471889 11530718 = (663015, 21498195) := by decide +kernel
private theorem other_w18_7045_stage19_3 : pluckerChunk 98 29 29 13 127 14 15 cML_other_w18_7045_stage19 rIL_other_w18_7045_stage19 238 26 52 663015 21498195 = (703195, 24483808) := by decide +kernel
private theorem other_w18_7045_stage19_4 : pluckerChunk 98 29 29 13 127 14 15 cML_other_w18_7045_stage19 rIL_other_w18_7045_stage19 238 26 26 703195 24483808 = (703195, 24483808) := by decide +kernel
private theorem other_w18_7045_stage19_5 : pluckerChunk 98 29 29 13 127 14 15 cML_other_w18_7045_stage19 rIL_other_w18_7045_stage19 238 26 0 703195 24483808 = (703195, 24483808) := by decide +kernel
private theorem other_w18_7045_stage19 : pluckerUGFast 98 29 29 13 127 14 = (703195, 24483808) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage19 root_other_w18_7045_stage19 cm_other_w18_7045_stage19 rl_other_w18_7045_stage19
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage19_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage19_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage19_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage19_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage19_4]
  exact other_w18_7045_stage19_5
theorem w18_7045_stage19 : skewCheck 2901 3000 25000 14 ⟨72,98,29,29,13,5,130⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage19 rank_w18_7045_stage19 other_w18_7045_stage19 ug_w18_7045_stage19 (by decide +kernel)

private theorem stats_w18_7045_stage20 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w18_7045_stage20_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem rank_w18_7045_stage20_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
private theorem rank_w18_7045_stage20 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage20_0]
  exact rank_w18_7045_stage20_1
private def cML_ug_w18_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w18_7045_stage20 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage20 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage20 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_ug_w18_7045_stage20 := by decide +kernel
private theorem rl_ug_w18_7045_stage20 : buildRInf 5 221 200 1 = rIL_ug_w18_7045_stage20 := by decide +kernel
private theorem ug_w18_7045_stage20_0 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage20 rIL_ug_w18_7045_stage20 221 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem ug_w18_7045_stage20_1 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage20 rIL_ug_w18_7045_stage20 221 26 98 134638 1056880 = (492697, 7381525) := by decide +kernel
private theorem ug_w18_7045_stage20_2 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage20 rIL_ug_w18_7045_stage20 221 26 72 492697 7381525 = (707184, 16448375) := by decide +kernel
private theorem ug_w18_7045_stage20_3 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage20 rIL_ug_w18_7045_stage20 221 26 46 707184 16448375 = (775109, 20906777) := by decide +kernel
private theorem ug_w18_7045_stage20_4 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage20 rIL_ug_w18_7045_stage20 221 26 20 775109 20906777 = (775855, 20971324) := by decide +kernel
private theorem ug_w18_7045_stage20_5 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage20 rIL_ug_w18_7045_stage20 221 20 0 775855 20971324 = (775855, 20971324) := by decide +kernel
private theorem ug_w18_7045_stage20 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage20 root_ug_w18_7045_stage20 cm_ug_w18_7045_stage20 rl_ug_w18_7045_stage20
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage20_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage20_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage20_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage20_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage20_4]
  exact ug_w18_7045_stage20_5
private def cML_other_w18_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_other_w18_7045_stage20 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage20 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage20 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_other_w18_7045_stage20 := by decide +kernel
private theorem rl_other_w18_7045_stage20 : buildRInf 13 221 200 1 = rIL_other_w18_7045_stage20 := by decide +kernel
private theorem other_w18_7045_stage20_0 : pluckerChunk 94 28 28 12 122 13 14 cML_other_w18_7045_stage20 rIL_other_w18_7045_stage20 221 26 124 0 0 = (120806, 1915248) := by decide +kernel
private theorem other_w18_7045_stage20_1 : pluckerChunk 94 28 28 12 122 13 14 cML_other_w18_7045_stage20 rIL_other_w18_7045_stage20 221 26 98 120806 1915248 = (425361, 10096945) := by decide +kernel
private theorem other_w18_7045_stage20_2 : pluckerChunk 94 28 28 12 122 13 14 cML_other_w18_7045_stage20 rIL_other_w18_7045_stage20 221 26 72 425361 10096945 = (583246, 18284579) := by decide +kernel
private theorem other_w18_7045_stage20_3 : pluckerChunk 94 28 28 12 122 13 14 cML_other_w18_7045_stage20 rIL_other_w18_7045_stage20 221 26 46 583246 18284579 = (608251, 20117603) := by decide +kernel
private theorem other_w18_7045_stage20_4 : pluckerChunk 94 28 28 12 122 13 14 cML_other_w18_7045_stage20 rIL_other_w18_7045_stage20 221 26 20 608251 20117603 = (608251, 20117603) := by decide +kernel
private theorem other_w18_7045_stage20_5 : pluckerChunk 94 28 28 12 122 13 14 cML_other_w18_7045_stage20 rIL_other_w18_7045_stage20 221 20 0 608251 20117603 = (608251, 20117603) := by decide +kernel
private theorem other_w18_7045_stage20 : pluckerUGFast 94 28 28 12 122 13 = (608251, 20117603) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage20 root_other_w18_7045_stage20 cm_other_w18_7045_stage20 rl_other_w18_7045_stage20
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage20_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage20_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage20_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage20_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage20_4]
  exact other_w18_7045_stage20_5
theorem w18_7045_stage20 : skewCheck 2901 3000 25000 13 ⟨69,94,28,28,12,5,136⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage20 rank_w18_7045_stage20 other_w18_7045_stage20 ug_w18_7045_stage20 (by decide +kernel)

private theorem stats_w18_7045_stage21 : triStatsFast 100 29 29 12 = (20241, 1154010, 373880) := by decide +kernel
private theorem rank_w18_7045_stage21_0 : triRankChunk 73 29 29 12 70 31 0 = 234636 := by decide +kernel
private theorem rank_w18_7045_stage21_1 : triRankChunk 73 29 29 12 31 0 234636 = 435369 := by decide +kernel
private theorem rank_w18_7045_stage21 : triRankFastB 73 100 29 29 12 = 435369 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage21_0]
  exact rank_w18_7045_stage21_1
private def cML_ug_w18_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_ug_w18_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w18_7045_stage21 : cFastB 29 29 12 129 29 29 = 234 := by decide +kernel
private theorem root_ug_w18_7045_stage21 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage21 : buildCMid 29 29 12 129 (nmin (100 + 1) 29) 0 = cML_ug_w18_7045_stage21 := by decide +kernel
private theorem rl_ug_w18_7045_stage21 : buildRInf 5 234 200 1 = rIL_ug_w18_7045_stage21 := by decide +kernel
private theorem ug_w18_7045_stage21_0 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage21 rIL_ug_w18_7045_stage21 234 26 132 0 0 = (145012, 1137940) := by decide +kernel
private theorem ug_w18_7045_stage21_1 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage21 rIL_ug_w18_7045_stage21 234 26 106 145012 1137940 = (559397, 8211892) := by decide +kernel
private theorem ug_w18_7045_stage21_2 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage21 rIL_ug_w18_7045_stage21 234 26 80 559397 8211892 = (825949, 19274333) := by decide +kernel
private theorem ug_w18_7045_stage21_3 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage21 rIL_ug_w18_7045_stage21 234 26 54 825949 19274333 = (934722, 26433701) := by decide +kernel
private theorem ug_w18_7045_stage21_4 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage21 rIL_ug_w18_7045_stage21 234 26 28 934722 26433701 = (940763, 26954820) := by decide +kernel
private theorem ug_w18_7045_stage21_5 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage21 rIL_ug_w18_7045_stage21 234 26 2 940763 26954820 = (940763, 26954820) := by decide +kernel
private theorem ug_w18_7045_stage21_6 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage21 rIL_ug_w18_7045_stage21 234 2 0 940763 26954820 = (940763, 26954820) := by decide +kernel
private theorem ug_w18_7045_stage21 : pluckerUGFast 100 29 29 12 129 5 = (940763, 26954820) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage21 root_ug_w18_7045_stage21 cm_ug_w18_7045_stage21 rl_ug_w18_7045_stage21
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage21_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage21_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage21_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage21_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage21_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage21_5]
  exact ug_w18_7045_stage21_6
private def cML_other_w18_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_other_w18_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_other_w18_7045_stage21 : cFastB 29 29 12 129 29 29 = 234 := by decide +kernel
private theorem root_other_w18_7045_stage21 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage21 : buildCMid 29 29 12 129 (nmin (100 + 1) 29) 0 = cML_other_w18_7045_stage21 := by decide +kernel
private theorem rl_other_w18_7045_stage21 : buildRInf 15 234 200 1 = rIL_other_w18_7045_stage21 := by decide +kernel
private theorem other_w18_7045_stage21_0 : pluckerChunk 100 29 29 12 129 15 15 cML_other_w18_7045_stage21 rIL_other_w18_7045_stage21 234 26 132 0 0 = (127722, 2280060) := by decide +kernel
private theorem other_w18_7045_stage21_1 : pluckerChunk 100 29 29 12 129 15 15 cML_other_w18_7045_stage21 rIL_other_w18_7045_stage21 234 26 106 127722 2280060 = (473455, 12070911) := by decide +kernel
private theorem other_w18_7045_stage21_2 : pluckerChunk 100 29 29 12 129 15 15 cML_other_w18_7045_stage21 rIL_other_w18_7045_stage21 234 26 80 473455 12070911 = (666765, 22378416) := by decide +kernel
private theorem other_w18_7045_stage21_3 : pluckerChunk 100 29 29 12 129 15 15 cML_other_w18_7045_stage21 rIL_other_w18_7045_stage21 234 26 54 666765 22378416 = (710025, 25652348) := by decide +kernel
private theorem other_w18_7045_stage21_4 : pluckerChunk 100 29 29 12 129 15 15 cML_other_w18_7045_stage21 rIL_other_w18_7045_stage21 234 26 28 710025 25652348 = (710025, 25652348) := by decide +kernel
private theorem other_w18_7045_stage21_5 : pluckerChunk 100 29 29 12 129 15 15 cML_other_w18_7045_stage21 rIL_other_w18_7045_stage21 234 26 2 710025 25652348 = (710025, 25652348) := by decide +kernel
private theorem other_w18_7045_stage21_6 : pluckerChunk 100 29 29 12 129 15 15 cML_other_w18_7045_stage21 rIL_other_w18_7045_stage21 234 2 0 710025 25652348 = (710025, 25652348) := by decide +kernel
private theorem other_w18_7045_stage21 : pluckerUGFast 100 29 29 12 129 15 = (710025, 25652348) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage21 root_other_w18_7045_stage21 cm_other_w18_7045_stage21 rl_other_w18_7045_stage21
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage21_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage21_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage21_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage21_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage21_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage21_5]
  exact other_w18_7045_stage21_6
theorem w18_7045_stage21 : skewCheck 2901 3000 25000 15 ⟨73,100,29,29,12,5,143⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage21 rank_w18_7045_stage21 other_w18_7045_stage21 ug_w18_7045_stage21 (by decide +kernel)

private theorem stats_w18_7045_stage22 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w18_7045_stage22_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem rank_w18_7045_stage22_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
private theorem rank_w18_7045_stage22 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage22_0]
  exact rank_w18_7045_stage22_1
private def cML_ug_w18_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_ug_w18_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w18_7045_stage22 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_ug_w18_7045_stage22 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage22 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_ug_w18_7045_stage22 := by decide +kernel
private theorem rl_ug_w18_7045_stage22 : buildRInf 5 234 200 1 = rIL_ug_w18_7045_stage22 := by decide +kernel
private theorem ug_w18_7045_stage22_0 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w18_7045_stage22 rIL_ug_w18_7045_stage22 234 26 131 0 0 = (143283, 1124430) := by decide +kernel
private theorem ug_w18_7045_stage22_1 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w18_7045_stage22 rIL_ug_w18_7045_stage22 234 26 105 143283 1124430 = (551662, 8092637) := by decide +kernel
private theorem ug_w18_7045_stage22_2 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w18_7045_stage22 rIL_ug_w18_7045_stage22 234 26 79 551662 8092637 = (812130, 18895364) := by decide +kernel
private theorem ug_w18_7045_stage22_3 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w18_7045_stage22 rIL_ug_w18_7045_stage22 234 26 53 812130 18895364 = (915024, 25652929) := by decide +kernel
private theorem ug_w18_7045_stage22_4 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w18_7045_stage22 rIL_ug_w18_7045_stage22 234 26 27 915024 25652929 = (919851, 26068585) := by decide +kernel
private theorem ug_w18_7045_stage22_5 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w18_7045_stage22 rIL_ug_w18_7045_stage22 234 26 1 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem ug_w18_7045_stage22_6 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w18_7045_stage22 rIL_ug_w18_7045_stage22 234 1 0 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem ug_w18_7045_stage22 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage22 root_ug_w18_7045_stage22 cm_ug_w18_7045_stage22 rl_ug_w18_7045_stage22
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage22_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage22_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage22_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage22_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage22_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage22_5]
  exact ug_w18_7045_stage22_6
private def cML_other_w18_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_other_w18_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_other_w18_7045_stage22 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_other_w18_7045_stage22 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage22 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_other_w18_7045_stage22 := by decide +kernel
private theorem rl_other_w18_7045_stage22 : buildRInf 15 234 200 1 = rIL_other_w18_7045_stage22 := by decide +kernel
private theorem other_w18_7045_stage22_0 : pluckerChunk 99 29 29 12 128 15 15 cML_other_w18_7045_stage22 rIL_other_w18_7045_stage22 234 26 131 0 0 = (125993, 2249260) := by decide +kernel
private theorem other_w18_7045_stage22_1 : pluckerChunk 99 29 29 12 128 15 15 cML_other_w18_7045_stage22 rIL_other_w18_7045_stage22 234 26 105 125993 2249260 = (465720, 11865714) := by decide +kernel
private theorem other_w18_7045_stage22_2 : pluckerChunk 99 29 29 12 128 15 15 cML_other_w18_7045_stage22 rIL_other_w18_7045_stage22 234 26 79 465720 11865714 = (652946, 21840263) := by decide +kernel
private theorem other_w18_7045_stage22_3 : pluckerChunk 99 29 29 12 128 15 15 cML_other_w18_7045_stage22 rIL_other_w18_7045_stage22 234 26 53 652946 21840263 = (691930, 24780761) := by decide +kernel
private theorem other_w18_7045_stage22_4 : pluckerChunk 99 29 29 12 128 15 15 cML_other_w18_7045_stage22 rIL_other_w18_7045_stage22 234 26 27 691930 24780761 = (691930, 24780761) := by decide +kernel
private theorem other_w18_7045_stage22_5 : pluckerChunk 99 29 29 12 128 15 15 cML_other_w18_7045_stage22 rIL_other_w18_7045_stage22 234 26 1 691930 24780761 = (691930, 24780761) := by decide +kernel
private theorem other_w18_7045_stage22_6 : pluckerChunk 99 29 29 12 128 15 15 cML_other_w18_7045_stage22 rIL_other_w18_7045_stage22 234 1 0 691930 24780761 = (691930, 24780761) := by decide +kernel
private theorem other_w18_7045_stage22 : pluckerUGFast 99 29 29 12 128 15 = (691930, 24780761) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage22 root_other_w18_7045_stage22 cm_other_w18_7045_stage22 rl_other_w18_7045_stage22
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage22_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage22_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage22_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage22_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage22_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage22_5]
  exact other_w18_7045_stage22_6
theorem w18_7045_stage22 : skewCheck 2901 3000 25000 15 ⟨72,99,29,29,12,5,146⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage22 rank_w18_7045_stage22 other_w18_7045_stage22 ug_w18_7045_stage22 (by decide +kernel)

private theorem stats_w18_7045_stage23 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w18_7045_stage23_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem rank_w18_7045_stage23_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
private theorem rank_w18_7045_stage23 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage23_0]
  exact rank_w18_7045_stage23_1
private def cML_ug_w18_7045_stage23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage23 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w18_7045_stage23 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage23 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage23 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_ug_w18_7045_stage23 := by decide +kernel
private theorem rl_ug_w18_7045_stage23 : buildRInf 5 221 200 1 = rIL_ug_w18_7045_stage23 := by decide +kernel
private theorem ug_w18_7045_stage23_0 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage23 rIL_ug_w18_7045_stage23 221 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem ug_w18_7045_stage23_1 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage23 rIL_ug_w18_7045_stage23 221 26 98 134638 1056880 = (492697, 7381525) := by decide +kernel
private theorem ug_w18_7045_stage23_2 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage23 rIL_ug_w18_7045_stage23 221 26 72 492697 7381525 = (707184, 16448375) := by decide +kernel
private theorem ug_w18_7045_stage23_3 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage23 rIL_ug_w18_7045_stage23 221 26 46 707184 16448375 = (775109, 20906777) := by decide +kernel
private theorem ug_w18_7045_stage23_4 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage23 rIL_ug_w18_7045_stage23 221 26 20 775109 20906777 = (775855, 20971324) := by decide +kernel
private theorem ug_w18_7045_stage23_5 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage23 rIL_ug_w18_7045_stage23 221 20 0 775855 20971324 = (775855, 20971324) := by decide +kernel
private theorem ug_w18_7045_stage23 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage23 root_ug_w18_7045_stage23 cm_ug_w18_7045_stage23 rl_ug_w18_7045_stage23
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage23_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage23_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage23_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage23_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage23_4]
  exact ug_w18_7045_stage23_5
private def cML_other_w18_7045_stage23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_other_w18_7045_stage23 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage23 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage23 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_other_w18_7045_stage23 := by decide +kernel
private theorem rl_other_w18_7045_stage23 : buildRInf 14 221 200 1 = rIL_other_w18_7045_stage23 := by decide +kernel
private theorem other_w18_7045_stage23_0 : pluckerChunk 94 28 28 12 122 14 14 cML_other_w18_7045_stage23 rIL_other_w18_7045_stage23 221 26 124 0 0 = (119077, 2006983) := by decide +kernel
private theorem other_w18_7045_stage23_1 : pluckerChunk 94 28 28 12 122 14 14 cML_other_w18_7045_stage23 rIL_other_w18_7045_stage23 221 26 98 119077 2006983 = (417790, 10332873) := by decide +kernel
private theorem other_w18_7045_stage23_2 : pluckerChunk 94 28 28 12 122 14 14 cML_other_w18_7045_stage23 rIL_other_w18_7045_stage23 221 26 72 417790 10332873 = (569773, 18361413) := by decide +kernel
private theorem other_w18_7045_stage23_3 : pluckerChunk 94 28 28 12 122 14 14 cML_other_w18_7045_stage23 rIL_other_w18_7045_stage23 221 26 46 569773 18361413 = (591579, 19977500) := by decide +kernel
private theorem other_w18_7045_stage23_4 : pluckerChunk 94 28 28 12 122 14 14 cML_other_w18_7045_stage23 rIL_other_w18_7045_stage23 221 26 20 591579 19977500 = (591579, 19977500) := by decide +kernel
private theorem other_w18_7045_stage23_5 : pluckerChunk 94 28 28 12 122 14 14 cML_other_w18_7045_stage23 rIL_other_w18_7045_stage23 221 20 0 591579 19977500 = (591579, 19977500) := by decide +kernel
private theorem other_w18_7045_stage23 : pluckerUGFast 94 28 28 12 122 14 = (591579, 19977500) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage23 root_other_w18_7045_stage23 cm_other_w18_7045_stage23 rl_other_w18_7045_stage23
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage23_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage23_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage23_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage23_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage23_4]
  exact other_w18_7045_stage23_5
theorem w18_7045_stage23 : skewCheck 2901 3000 25000 14 ⟨69,94,28,28,12,5,152⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage23 rank_w18_7045_stage23 other_w18_7045_stage23 ug_w18_7045_stage23 (by decide +kernel)

private theorem stats_w18_7045_stage24 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w18_7045_stage24_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem rank_w18_7045_stage24_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
private theorem rank_w18_7045_stage24 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage24_0]
  exact rank_w18_7045_stage24_1
private def cML_ug_w18_7045_stage24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_ug_w18_7045_stage24 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w18_7045_stage24 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_ug_w18_7045_stage24 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage24 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_ug_w18_7045_stage24 := by decide +kernel
private theorem rl_ug_w18_7045_stage24 : buildRInf 5 238 200 1 = rIL_ug_w18_7045_stage24 := by decide +kernel
private theorem ug_w18_7045_stage24_0 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage24 rIL_ug_w18_7045_stage24 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem ug_w18_7045_stage24_1 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage24 rIL_ug_w18_7045_stage24 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem ug_w18_7045_stage24_2 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage24 rIL_ug_w18_7045_stage24 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem ug_w18_7045_stage24_3 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage24 rIL_ug_w18_7045_stage24 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem ug_w18_7045_stage24_4 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage24 rIL_ug_w18_7045_stage24 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem ug_w18_7045_stage24_5 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w18_7045_stage24 rIL_ug_w18_7045_stage24 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
private theorem ug_w18_7045_stage24 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage24 root_ug_w18_7045_stage24 cm_ug_w18_7045_stage24 rl_ug_w18_7045_stage24
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage24_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage24_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage24_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage24_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage24_4]
  exact ug_w18_7045_stage24_5
private def cML_other_w18_7045_stage24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_other_w18_7045_stage24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_other_w18_7045_stage24 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_other_w18_7045_stage24 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage24 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_other_w18_7045_stage24 := by decide +kernel
private theorem rl_other_w18_7045_stage24 : buildRInf 16 238 200 1 = rIL_other_w18_7045_stage24 := by decide +kernel
private theorem other_w18_7045_stage24_0 : pluckerChunk 98 29 29 13 127 16 15 cML_other_w18_7045_stage24 rIL_other_w18_7045_stage24 238 26 130 0 0 = (122535, 2310195) := by decide +kernel
private theorem other_w18_7045_stage24_1 : pluckerChunk 98 29 29 13 127 16 15 cML_other_w18_7045_stage24 rIL_other_w18_7045_stage24 238 26 104 122535 2310195 = (456106, 12047179) := by decide +kernel
private theorem other_w18_7045_stage24_2 : pluckerChunk 98 29 29 13 127 16 15 cML_other_w18_7045_stage24 rIL_other_w18_7045_stage24 238 26 78 456106 12047179 = (634726, 21705776) := by decide +kernel
private theorem other_w18_7045_stage24_3 : pluckerChunk 98 29 29 13 127 16 15 cML_other_w18_7045_stage24 rIL_other_w18_7045_stage24 238 26 52 634726 21705776 = (666763, 24135405) := by decide +kernel
private theorem other_w18_7045_stage24_4 : pluckerChunk 98 29 29 13 127 16 15 cML_other_w18_7045_stage24 rIL_other_w18_7045_stage24 238 26 26 666763 24135405 = (666763, 24135405) := by decide +kernel
private theorem other_w18_7045_stage24_5 : pluckerChunk 98 29 29 13 127 16 15 cML_other_w18_7045_stage24 rIL_other_w18_7045_stage24 238 26 0 666763 24135405 = (666763, 24135405) := by decide +kernel
private theorem other_w18_7045_stage24 : pluckerUGFast 98 29 29 13 127 16 = (666763, 24135405) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage24 root_other_w18_7045_stage24 cm_other_w18_7045_stage24 rl_other_w18_7045_stage24
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage24_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage24_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage24_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage24_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage24_4]
  exact other_w18_7045_stage24_5
theorem w18_7045_stage24 : skewCheck 2901 3000 25000 16 ⟨72,98,29,29,13,5,160⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage24 rank_w18_7045_stage24 other_w18_7045_stage24 ug_w18_7045_stage24 (by decide +kernel)

private theorem stats_w18_7045_stage25 : triStatsFast 104 30 30 13 = (22680, 1344021, 435792) := by decide +kernel
private theorem rank_w18_7045_stage25_0 : triRankChunk 76 30 30 13 70 35 0 = 243732 := by decide +kernel
private theorem rank_w18_7045_stage25_1 : triRankChunk 76 30 30 13 35 0 243732 = 508731 := by decide +kernel
private theorem rank_w18_7045_stage25 : triRankFastB 76 104 30 30 13 = 508731 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage25_0]
  exact rank_w18_7045_stage25_1
private def cML_ug_w18_7045_stage25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_ug_w18_7045_stage25 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem cMF_ug_w18_7045_stage25 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_ug_w18_7045_stage25 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage25 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_ug_w18_7045_stage25 := by decide +kernel
private theorem rl_ug_w18_7045_stage25 : buildRInf 5 252 200 1 = rIL_ug_w18_7045_stage25 := by decide +kernel
private theorem ug_w18_7045_stage25_0 : pluckerChunk 104 30 30 13 134 5 15 cML_ug_w18_7045_stage25 rIL_ug_w18_7045_stage25 252 26 138 0 0 = (151928, 1191980) := by decide +kernel
private theorem ug_w18_7045_stage25_1 : pluckerChunk 104 30 30 13 134 5 15 cML_ug_w18_7045_stage25 rIL_ug_w18_7045_stage25 252 26 112 151928 1191980 = (622248, 8885790) := by decide +kernel
private theorem ug_w18_7045_stage25_2 : pluckerChunk 104 30 30 13 134 5 15 cML_ug_w18_7045_stage25 rIL_ug_w18_7045_stage25 252 26 86 622248 8885790 = (939786, 21731610) := by decide +kernel
private theorem ug_w18_7045_stage25_3 : pluckerChunk 104 30 30 13 134 5 15 cML_ug_w18_7045_stage25 rIL_ug_w18_7045_stage25 252 26 60 939786 21731610 = (1087011, 31331607) := by decide +kernel
private theorem ug_w18_7045_stage25_4 : pluckerChunk 104 30 30 13 134 5 15 cML_ug_w18_7045_stage25 rIL_ug_w18_7045_stage25 252 26 34 1087011 31331607 = (1102692, 32680687) := by decide +kernel
private theorem ug_w18_7045_stage25_5 : pluckerChunk 104 30 30 13 134 5 15 cML_ug_w18_7045_stage25 rIL_ug_w18_7045_stage25 252 26 8 1102692 32680687 = (1102692, 32680687) := by decide +kernel
private theorem ug_w18_7045_stage25_6 : pluckerChunk 104 30 30 13 134 5 15 cML_ug_w18_7045_stage25 rIL_ug_w18_7045_stage25 252 8 0 1102692 32680687 = (1102692, 32680687) := by decide +kernel
private theorem ug_w18_7045_stage25 : pluckerUGFast 104 30 30 13 134 5 = (1102692, 32680687) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage25 root_ug_w18_7045_stage25 cm_ug_w18_7045_stage25 rl_ug_w18_7045_stage25
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage25_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage25_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage25_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage25_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage25_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage25_5]
  exact ug_w18_7045_stage25_6
private def cML_other_w18_7045_stage25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_other_w18_7045_stage25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_other_w18_7045_stage25 : cFastB 30 30 13 134 30 30 = 252 := by decide +kernel
private theorem root_other_w18_7045_stage25 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage25 : buildCMid 30 30 13 134 (nmin (104 + 1) 30) 0 = cML_other_w18_7045_stage25 := by decide +kernel
private theorem rl_other_w18_7045_stage25 : buildRInf 18 252 200 1 = rIL_other_w18_7045_stage25 := by decide +kernel
private theorem other_w18_7045_stage25_0 : pluckerChunk 104 30 30 13 134 18 15 cML_other_w18_7045_stage25 rIL_other_w18_7045_stage25 252 26 138 0 0 = (129451, 2699213) := by decide +kernel
private theorem other_w18_7045_stage25_1 : pluckerChunk 104 30 30 13 134 18 15 cML_other_w18_7045_stage25 rIL_other_w18_7045_stage25 252 26 112 129451 2699213 = (506906, 14263251) := by decide +kernel
private theorem other_w18_7045_stage25_2 : pluckerChunk 104 30 30 13 134 18 15 cML_other_w18_7045_stage25 rIL_other_w18_7045_stage25 252 26 86 506906 14263251 = (724526, 26331411) := by decide +kernel
private theorem other_w18_7045_stage25_3 : pluckerChunk 104 30 30 13 134 18 15 cML_other_w18_7045_stage25 rIL_other_w18_7045_stage25 252 26 60 724526 26331411 = (778355, 30540339) := by decide +kernel
private theorem other_w18_7045_stage25_4 : pluckerChunk 104 30 30 13 134 18 15 cML_other_w18_7045_stage25 rIL_other_w18_7045_stage25 252 26 34 778355 30540339 = (778355, 30540339) := by decide +kernel
private theorem other_w18_7045_stage25_5 : pluckerChunk 104 30 30 13 134 18 15 cML_other_w18_7045_stage25 rIL_other_w18_7045_stage25 252 26 8 778355 30540339 = (778355, 30540339) := by decide +kernel
private theorem other_w18_7045_stage25_6 : pluckerChunk 104 30 30 13 134 18 15 cML_other_w18_7045_stage25 rIL_other_w18_7045_stage25 252 8 0 778355 30540339 = (778355, 30540339) := by decide +kernel
private theorem other_w18_7045_stage25 : pluckerUGFast 104 30 30 13 134 18 = (778355, 30540339) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage25 root_other_w18_7045_stage25 cm_other_w18_7045_stage25 rl_other_w18_7045_stage25
  rw [show 30 + 134 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage25_0]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage25_1]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage25_2]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage25_3]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage25_4]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage25_5]
  exact other_w18_7045_stage25_6
theorem w18_7045_stage25 : skewCheck 2901 3000 25000 18 ⟨76,104,30,30,13,5,165⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage25 rank_w18_7045_stage25 other_w18_7045_stage25 ug_w18_7045_stage25 (by decide +kernel)

private theorem stats_w18_7045_stage26 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w18_7045_stage26_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem rank_w18_7045_stage26_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
private theorem rank_w18_7045_stage26 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage26_0]
  exact rank_w18_7045_stage26_1
private def cML_ug_w18_7045_stage26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage26 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w18_7045_stage26 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage26 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage26 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_ug_w18_7045_stage26 := by decide +kernel
private theorem rl_ug_w18_7045_stage26 : buildRInf 5 221 200 1 = rIL_ug_w18_7045_stage26 := by decide +kernel
private theorem ug_w18_7045_stage26_0 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage26 rIL_ug_w18_7045_stage26 221 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem ug_w18_7045_stage26_1 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage26 rIL_ug_w18_7045_stage26 221 26 98 134638 1056880 = (492697, 7381525) := by decide +kernel
private theorem ug_w18_7045_stage26_2 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage26 rIL_ug_w18_7045_stage26 221 26 72 492697 7381525 = (707184, 16448375) := by decide +kernel
private theorem ug_w18_7045_stage26_3 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage26 rIL_ug_w18_7045_stage26 221 26 46 707184 16448375 = (775109, 20906777) := by decide +kernel
private theorem ug_w18_7045_stage26_4 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage26 rIL_ug_w18_7045_stage26 221 26 20 775109 20906777 = (775855, 20971324) := by decide +kernel
private theorem ug_w18_7045_stage26_5 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w18_7045_stage26 rIL_ug_w18_7045_stage26 221 20 0 775855 20971324 = (775855, 20971324) := by decide +kernel
private theorem ug_w18_7045_stage26 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage26 root_ug_w18_7045_stage26 cm_ug_w18_7045_stage26 rl_ug_w18_7045_stage26
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage26_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage26_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage26_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage26_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage26_4]
  exact ug_w18_7045_stage26_5
private def cML_other_w18_7045_stage26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_other_w18_7045_stage26 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage26 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage26 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_other_w18_7045_stage26 := by decide +kernel
private theorem rl_other_w18_7045_stage26 : buildRInf 15 221 200 1 = rIL_other_w18_7045_stage26 := by decide +kernel
private theorem other_w18_7045_stage26_0 : pluckerChunk 94 28 28 12 122 15 14 cML_other_w18_7045_stage26 rIL_other_w18_7045_stage26 221 26 124 0 0 = (117348, 2095260) := by decide +kernel
private theorem other_w18_7045_stage26_1 : pluckerChunk 94 28 28 12 122 15 14 cML_other_w18_7045_stage26 rIL_other_w18_7045_stage26 221 26 98 117348 2095260 = (410286, 10551890) := by decide +kernel
private theorem other_w18_7045_stage26_2 : pluckerChunk 94 28 28 12 122 15 14 cML_other_w18_7045_stage26 rIL_other_w18_7045_stage26 221 26 72 410286 10551890 = (556445, 18411247) := by decide +kernel
private theorem other_w18_7045_stage26_3 : pluckerChunk 94 28 28 12 122 15 14 cML_other_w18_7045_stage26 rIL_other_w18_7045_stage26 221 26 46 556445 18411247 = (575336, 19826508) := by decide +kernel
private theorem other_w18_7045_stage26_4 : pluckerChunk 94 28 28 12 122 15 14 cML_other_w18_7045_stage26 rIL_other_w18_7045_stage26 221 26 20 575336 19826508 = (575336, 19826508) := by decide +kernel
private theorem other_w18_7045_stage26_5 : pluckerChunk 94 28 28 12 122 15 14 cML_other_w18_7045_stage26 rIL_other_w18_7045_stage26 221 20 0 575336 19826508 = (575336, 19826508) := by decide +kernel
private theorem other_w18_7045_stage26 : pluckerUGFast 94 28 28 12 122 15 = (575336, 19826508) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage26 root_other_w18_7045_stage26 cm_other_w18_7045_stage26 rl_other_w18_7045_stage26
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage26_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage26_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage26_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage26_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage26_4]
  exact other_w18_7045_stage26_5
theorem w18_7045_stage26 : skewCheck 2901 3000 25000 15 ⟨69,94,28,28,12,5,173⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage26 rank_w18_7045_stage26 other_w18_7045_stage26 ug_w18_7045_stage26 (by decide +kernel)

private theorem stats_w18_7045_stage27 : triStatsFast 100 29 29 12 = (20241, 1154010, 373880) := by decide +kernel
private theorem rank_w18_7045_stage27_0 : triRankChunk 73 29 29 12 70 31 0 = 234636 := by decide +kernel
private theorem rank_w18_7045_stage27_1 : triRankChunk 73 29 29 12 31 0 234636 = 435369 := by decide +kernel
private theorem rank_w18_7045_stage27 : triRankFastB 73 100 29 29 12 = 435369 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage27_0]
  exact rank_w18_7045_stage27_1
private def cML_ug_w18_7045_stage27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_ug_w18_7045_stage27 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w18_7045_stage27 : cFastB 29 29 12 129 29 29 = 234 := by decide +kernel
private theorem root_ug_w18_7045_stage27 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_ug_w18_7045_stage27 : buildCMid 29 29 12 129 (nmin (100 + 1) 29) 0 = cML_ug_w18_7045_stage27 := by decide +kernel
private theorem rl_ug_w18_7045_stage27 : buildRInf 5 234 200 1 = rIL_ug_w18_7045_stage27 := by decide +kernel
private theorem ug_w18_7045_stage27_0 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage27 rIL_ug_w18_7045_stage27 234 26 132 0 0 = (145012, 1137940) := by decide +kernel
private theorem ug_w18_7045_stage27_1 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage27 rIL_ug_w18_7045_stage27 234 26 106 145012 1137940 = (559397, 8211892) := by decide +kernel
private theorem ug_w18_7045_stage27_2 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage27 rIL_ug_w18_7045_stage27 234 26 80 559397 8211892 = (825949, 19274333) := by decide +kernel
private theorem ug_w18_7045_stage27_3 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage27 rIL_ug_w18_7045_stage27 234 26 54 825949 19274333 = (934722, 26433701) := by decide +kernel
private theorem ug_w18_7045_stage27_4 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage27 rIL_ug_w18_7045_stage27 234 26 28 934722 26433701 = (940763, 26954820) := by decide +kernel
private theorem ug_w18_7045_stage27_5 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage27 rIL_ug_w18_7045_stage27 234 26 2 940763 26954820 = (940763, 26954820) := by decide +kernel
private theorem ug_w18_7045_stage27_6 : pluckerChunk 100 29 29 12 129 5 15 cML_ug_w18_7045_stage27 rIL_ug_w18_7045_stage27 234 2 0 940763 26954820 = (940763, 26954820) := by decide +kernel
private theorem ug_w18_7045_stage27 : pluckerUGFast 100 29 29 12 129 5 = (940763, 26954820) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage27 root_ug_w18_7045_stage27 cm_ug_w18_7045_stage27 rl_ug_w18_7045_stage27
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage27_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage27_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage27_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage27_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage27_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage27_5]
  exact ug_w18_7045_stage27_6
private def cML_other_w18_7045_stage27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_other_w18_7045_stage27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_other_w18_7045_stage27 : cFastB 29 29 12 129 29 29 = 234 := by decide +kernel
private theorem root_other_w18_7045_stage27 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_other_w18_7045_stage27 : buildCMid 29 29 12 129 (nmin (100 + 1) 29) 0 = cML_other_w18_7045_stage27 := by decide +kernel
private theorem rl_other_w18_7045_stage27 : buildRInf 17 234 200 1 = rIL_other_w18_7045_stage27 := by decide +kernel
private theorem other_w18_7045_stage27_0 : pluckerChunk 100 29 29 12 129 17 15 cML_other_w18_7045_stage27 rIL_other_w18_7045_stage27 234 26 132 0 0 = (124264, 2466988) := by decide +kernel
private theorem other_w18_7045_stage27_1 : pluckerChunk 100 29 29 12 129 17 15 cML_other_w18_7045_stage27 rIL_other_w18_7045_stage27 234 26 106 124264 2466988 = (457960, 12577201) := by decide +kernel
private theorem other_w18_7045_stage27_2 : pluckerChunk 100 29 29 12 129 17 15 cML_other_w18_7045_stage27 rIL_other_w18_7045_stage27 234 26 80 457960 12577201 = (639076, 22580506) := by decide +kernel
private theorem other_w18_7045_stage27_3 : pluckerChunk 100 29 29 12 129 17 15 cML_other_w18_7045_stage27 rIL_other_w18_7045_stage27 234 26 54 639076 22580506 = (673996, 25275898) := by decide +kernel
private theorem other_w18_7045_stage27_4 : pluckerChunk 100 29 29 12 129 17 15 cML_other_w18_7045_stage27 rIL_other_w18_7045_stage27 234 26 28 673996 25275898 = (673996, 25275898) := by decide +kernel
private theorem other_w18_7045_stage27_5 : pluckerChunk 100 29 29 12 129 17 15 cML_other_w18_7045_stage27 rIL_other_w18_7045_stage27 234 26 2 673996 25275898 = (673996, 25275898) := by decide +kernel
private theorem other_w18_7045_stage27_6 : pluckerChunk 100 29 29 12 129 17 15 cML_other_w18_7045_stage27 rIL_other_w18_7045_stage27 234 2 0 673996 25275898 = (673996, 25275898) := by decide +kernel
private theorem other_w18_7045_stage27 : pluckerUGFast 100 29 29 12 129 17 = (673996, 25275898) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage27 root_other_w18_7045_stage27 cm_other_w18_7045_stage27 rl_other_w18_7045_stage27
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage27_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage27_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage27_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage27_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage27_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage27_5]
  exact other_w18_7045_stage27_6
theorem w18_7045_stage27 : skewCheck 2901 3000 25000 17 ⟨73,100,29,29,12,5,177⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage27 rank_w18_7045_stage27 other_w18_7045_stage27 ug_w18_7045_stage27 (by decide +kernel)

private theorem stats_w18_7045_stage28 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w18_7045_stage28_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem rank_w18_7045_stage28_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem rank_w18_7045_stage28 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage28_0]
  exact rank_w18_7045_stage28_1
private def cML_ug_w18_7045_stage28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w18_7045_stage28 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w18_7045_stage28 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_ug_w18_7045_stage28 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w18_7045_stage28 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_ug_w18_7045_stage28 := by decide +kernel
private theorem rl_ug_w18_7045_stage28 : buildRInf 4 192 200 1 = rIL_ug_w18_7045_stage28 := by decide +kernel
private theorem ug_w18_7045_stage28_0 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage28 rIL_ug_w18_7045_stage28 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem ug_w18_7045_stage28_1 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage28 rIL_ug_w18_7045_stage28 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem ug_w18_7045_stage28_2 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage28 rIL_ug_w18_7045_stage28 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem ug_w18_7045_stage28_3 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage28 rIL_ug_w18_7045_stage28 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem ug_w18_7045_stage28_4 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage28 rIL_ug_w18_7045_stage28 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem ug_w18_7045_stage28_5 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage28 rIL_ug_w18_7045_stage28 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
private theorem ug_w18_7045_stage28 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage28 root_ug_w18_7045_stage28 cm_ug_w18_7045_stage28 rl_ug_w18_7045_stage28
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage28_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage28_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage28_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage28_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage28_4]
  exact ug_w18_7045_stage28_5
private def cML_other_w18_7045_stage28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w18_7045_stage28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_other_w18_7045_stage28 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_other_w18_7045_stage28 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w18_7045_stage28 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_other_w18_7045_stage28 := by decide +kernel
private theorem rl_other_w18_7045_stage28 : buildRInf 13 192 200 1 = rIL_other_w18_7045_stage28 := by decide +kernel
private theorem other_w18_7045_stage28_0 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w18_7045_stage28 rIL_other_w18_7045_stage28 192 26 115 0 0 = (111957, 1776496) := by decide +kernel
private theorem other_w18_7045_stage28_1 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w18_7045_stage28 rIL_other_w18_7045_stage28 192 26 89 111957 1776496 = (349933, 8520819) := by decide +kernel
private theorem other_w18_7045_stage28_2 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w18_7045_stage28 rIL_other_w18_7045_stage28 192 26 63 349933 8520819 = (458094, 14271260) := by decide +kernel
private theorem other_w18_7045_stage28_3 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w18_7045_stage28 rIL_other_w18_7045_stage28 192 26 37 458094 14271260 = (466668, 14903505) := by decide +kernel
private theorem other_w18_7045_stage28_4 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w18_7045_stage28 rIL_other_w18_7045_stage28 192 26 11 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem other_w18_7045_stage28_5 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w18_7045_stage28 rIL_other_w18_7045_stage28 192 11 0 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem other_w18_7045_stage28 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage28 root_other_w18_7045_stage28 cm_other_w18_7045_stage28 rl_other_w18_7045_stage28
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage28_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage28_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage28_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage28_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage28_4]
  exact other_w18_7045_stage28_5
theorem w18_7045_stage28 : skewCheck 2901 3000 25000 13 ⟨65,89,26,26,11,4,147⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage28 rank_w18_7045_stage28 other_w18_7045_stage28 ug_w18_7045_stage28 (by decide +kernel)

private theorem stats_w18_7045_stage29 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w18_7045_stage29_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem rank_w18_7045_stage29_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
private theorem rank_w18_7045_stage29 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage29_0]
  exact rank_w18_7045_stage29_1
private def cML_ug_w18_7045_stage29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_ug_w18_7045_stage29 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_ug_w18_7045_stage29 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_ug_w18_7045_stage29 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_ug_w18_7045_stage29 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_ug_w18_7045_stage29 := by decide +kernel
private theorem rl_ug_w18_7045_stage29 : buildRInf 4 180 200 1 = rIL_ug_w18_7045_stage29 := by decide +kernel
private theorem ug_w18_7045_stage29_0 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage29 rIL_ug_w18_7045_stage29 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem ug_w18_7045_stage29_1 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage29 rIL_ug_w18_7045_stage29 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem ug_w18_7045_stage29_2 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage29 rIL_ug_w18_7045_stage29 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem ug_w18_7045_stage29_3 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage29 rIL_ug_w18_7045_stage29 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem ug_w18_7045_stage29_4 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage29 rIL_ug_w18_7045_stage29 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w18_7045_stage29_5 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage29 rIL_ug_w18_7045_stage29 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w18_7045_stage29 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage29 root_ug_w18_7045_stage29 cm_ug_w18_7045_stage29 rl_ug_w18_7045_stage29
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage29_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage29_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage29_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage29_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage29_4]
  exact ug_w18_7045_stage29_5
private def cML_other_w18_7045_stage29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_other_w18_7045_stage29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166]
private theorem cMF_other_w18_7045_stage29 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_other_w18_7045_stage29 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_other_w18_7045_stage29 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_other_w18_7045_stage29 := by decide +kernel
private theorem rl_other_w18_7045_stage29 : buildRInf 12 180 200 1 = rIL_other_w18_7045_stage29 := by decide +kernel
private theorem other_w18_7045_stage29_0 : pluckerChunk 86 25 25 11 111 12 13 cML_other_w18_7045_stage29 rIL_other_w18_7045_stage29 180 26 110 0 0 = (108505, 1613365) := by decide +kernel
private theorem other_w18_7045_stage29_1 : pluckerChunk 86 25 25 11 111 12 13 cML_other_w18_7045_stage29 rIL_other_w18_7045_stage29 180 26 84 108505 1613365 = (320723, 7575928) := by decide +kernel
private theorem other_w18_7045_stage29_2 : pluckerChunk 86 25 25 11 111 12 13 cML_other_w18_7045_stage29 rIL_other_w18_7045_stage29 180 26 58 320723 7575928 = (411271, 12345914) := by decide +kernel
private theorem other_w18_7045_stage29_3 : pluckerChunk 86 25 25 11 111 12 13 cML_other_w18_7045_stage29 rIL_other_w18_7045_stage29 180 26 32 411271 12345914 = (416090, 12697980) := by decide +kernel
private theorem other_w18_7045_stage29_4 : pluckerChunk 86 25 25 11 111 12 13 cML_other_w18_7045_stage29 rIL_other_w18_7045_stage29 180 26 6 416090 12697980 = (416090, 12697980) := by decide +kernel
private theorem other_w18_7045_stage29_5 : pluckerChunk 86 25 25 11 111 12 13 cML_other_w18_7045_stage29 rIL_other_w18_7045_stage29 180 6 0 416090 12697980 = (416090, 12697980) := by decide +kernel
private theorem other_w18_7045_stage29 : pluckerUGFast 86 25 25 11 111 12 = (416090, 12697980) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage29 root_other_w18_7045_stage29 cm_other_w18_7045_stage29 rl_other_w18_7045_stage29
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage29_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage29_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage29_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage29_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage29_4]
  exact other_w18_7045_stage29_5
theorem w18_7045_stage29 : skewCheck 2901 3000 25000 12 ⟨63,86,25,25,11,4,151⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage29 rank_w18_7045_stage29 other_w18_7045_stage29 ug_w18_7045_stage29 (by decide +kernel)

private theorem stats_w18_7045_stage30 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w18_7045_stage30_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem rank_w18_7045_stage30_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
private theorem rank_w18_7045_stage30 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage30_0]
  exact rank_w18_7045_stage30_1
private def cML_ug_w18_7045_stage30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage30 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem cMF_ug_w18_7045_stage30 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage30 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage30 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_ug_w18_7045_stage30 := by decide +kernel
private theorem rl_ug_w18_7045_stage30 : buildRInf 4 221 200 1 = rIL_ug_w18_7045_stage30 := by decide +kernel
private theorem ug_w18_7045_stage30_0 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage30 rIL_ug_w18_7045_stage30 221 26 124 0 0 = (136367, 934023) := by decide +kernel
private theorem ug_w18_7045_stage30_1 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage30 rIL_ug_w18_7045_stage30 221 26 98 136367 934023 = (502635, 6893368) := by decide +kernel
private theorem ug_w18_7045_stage30_2 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage30 rIL_ug_w18_7045_stage30 221 26 72 502635 6893368 = (726690, 15994018) := by decide +kernel
private theorem ug_w18_7045_stage30_3 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage30 rIL_ug_w18_7045_stage30 221 26 46 726690 15994018 = (803420, 20921719) := by decide +kernel
private theorem ug_w18_7045_stage30_4 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage30 rIL_ug_w18_7045_stage30 221 26 20 803420 20921719 = (805030, 21057947) := by decide +kernel
private theorem ug_w18_7045_stage30_5 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage30 rIL_ug_w18_7045_stage30 221 20 0 805030 21057947 = (805030, 21057947) := by decide +kernel
private theorem ug_w18_7045_stage30 : pluckerUGFast 94 28 28 12 122 4 = (805030, 21057947) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage30 root_ug_w18_7045_stage30 cm_ug_w18_7045_stage30 rl_ug_w18_7045_stage30
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage30_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage30_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage30_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage30_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage30_4]
  exact ug_w18_7045_stage30_5
private def cML_other_w18_7045_stage30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_other_w18_7045_stage30 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage30 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage30 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_other_w18_7045_stage30 := by decide +kernel
private theorem rl_other_w18_7045_stage30 : buildRInf 16 221 200 1 = rIL_other_w18_7045_stage30 := by decide +kernel
private theorem other_w18_7045_stage30_0 : pluckerChunk 94 28 28 12 122 16 14 cML_other_w18_7045_stage30 rIL_other_w18_7045_stage30 221 26 124 0 0 = (115619, 2180079) := by decide +kernel
private theorem other_w18_7045_stage30_1 : pluckerChunk 94 28 28 12 122 16 14 cML_other_w18_7045_stage30 rIL_other_w18_7045_stage30 221 26 98 115619 2180079 = (402827, 10754818) := by decide +kernel
private theorem other_w18_7045_stage30_2 : pluckerChunk 94 28 28 12 122 16 14 cML_other_w18_7045_stage30 rIL_other_w18_7045_stage30 221 26 72 402827 10754818 = (543214, 18434614) := by decide +kernel
private theorem other_w18_7045_stage30_3 : pluckerChunk 94 28 28 12 122 16 14 cML_other_w18_7045_stage30 rIL_other_w18_7045_stage30 221 26 46 543214 18434614 = (559450, 19664113) := by decide +kernel
private theorem other_w18_7045_stage30_4 : pluckerChunk 94 28 28 12 122 16 14 cML_other_w18_7045_stage30 rIL_other_w18_7045_stage30 221 26 20 559450 19664113 = (559450, 19664113) := by decide +kernel
private theorem other_w18_7045_stage30_5 : pluckerChunk 94 28 28 12 122 16 14 cML_other_w18_7045_stage30 rIL_other_w18_7045_stage30 221 20 0 559450 19664113 = (559450, 19664113) := by decide +kernel
private theorem other_w18_7045_stage30 : pluckerUGFast 94 28 28 12 122 16 = (559450, 19664113) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage30 root_other_w18_7045_stage30 cm_other_w18_7045_stage30 rl_other_w18_7045_stage30
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage30_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage30_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage30_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage30_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage30_4]
  exact other_w18_7045_stage30_5
theorem w18_7045_stage30 : skewCheck 2901 3000 25000 16 ⟨69,94,28,28,12,4,156⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage30 rank_w18_7045_stage30 other_w18_7045_stage30 ug_w18_7045_stage30 (by decide +kernel)

private theorem stats_w18_7045_stage31 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w18_7045_stage31_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem rank_w18_7045_stage31_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
private theorem rank_w18_7045_stage31 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage31_0]
  exact rank_w18_7045_stage31_1
private def cML_ug_w18_7045_stage31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage31 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem cMF_ug_w18_7045_stage31 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage31 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage31 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_ug_w18_7045_stage31 := by decide +kernel
private theorem rl_ug_w18_7045_stage31 : buildRInf 4 221 200 1 = rIL_ug_w18_7045_stage31 := by decide +kernel
private theorem ug_w18_7045_stage31_0 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage31 rIL_ug_w18_7045_stage31 221 26 123 0 0 = (134638, 922242) := by decide +kernel
private theorem ug_w18_7045_stage31_1 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage31 rIL_ug_w18_7045_stage31 221 26 97 134638 922242 = (495199, 6785289) := by decide +kernel
private theorem ug_w18_7045_stage31_2 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage31 rIL_ug_w18_7045_stage31 221 26 71 495199 6785289 = (713508, 15644568) := by decide +kernel
private theorem ug_w18_7045_stage31_3 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage31 rIL_ug_w18_7045_stage31 221 26 45 713508 15644568 = (785090, 20227561) := by decide +kernel
private theorem ug_w18_7045_stage31_4 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage31 rIL_ug_w18_7045_stage31 221 26 19 785090 20227561 = (786214, 20322603) := by decide +kernel
private theorem ug_w18_7045_stage31_5 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage31 rIL_ug_w18_7045_stage31 221 19 0 786214 20322603 = (786214, 20322603) := by decide +kernel
private theorem ug_w18_7045_stage31 : pluckerUGFast 93 28 28 12 121 4 = (786214, 20322603) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage31 root_ug_w18_7045_stage31 cm_ug_w18_7045_stage31 rl_ug_w18_7045_stage31
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage31_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage31_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage31_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage31_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage31_4]
  exact ug_w18_7045_stage31_5
private def cML_other_w18_7045_stage31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_other_w18_7045_stage31 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage31 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage31 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_other_w18_7045_stage31 := by decide +kernel
private theorem rl_other_w18_7045_stage31 : buildRInf 16 221 200 1 = rIL_other_w18_7045_stage31 := by decide +kernel
private theorem other_w18_7045_stage31_0 : pluckerChunk 93 28 28 12 121 16 14 cML_other_w18_7045_stage31 rIL_other_w18_7045_stage31 221 26 123 0 0 = (113890, 2147550) := by decide +kernel
private theorem other_w18_7045_stage31_1 : pluckerChunk 93 28 28 12 121 16 14 cML_other_w18_7045_stage31 rIL_other_w18_7045_stage31 221 26 97 113890 2147550 = (395391, 10546931) := by decide +kernel
private theorem other_w18_7045_stage31_2 : pluckerChunk 93 28 28 12 121 16 14 cML_other_w18_7045_stage31 rIL_other_w18_7045_stage31 221 26 71 395391 10546931 = (530032, 17901673) := by decide +kernel
private theorem other_w18_7045_stage31_3 : pluckerChunk 93 28 28 12 121 16 14 cML_other_w18_7045_stage31 rIL_other_w18_7045_stage31 221 26 45 530032 17901673 = (543852, 18945713) := by decide +kernel
private theorem other_w18_7045_stage31_4 : pluckerChunk 93 28 28 12 121 16 14 cML_other_w18_7045_stage31 rIL_other_w18_7045_stage31 221 26 19 543852 18945713 = (543852, 18945713) := by decide +kernel
private theorem other_w18_7045_stage31_5 : pluckerChunk 93 28 28 12 121 16 14 cML_other_w18_7045_stage31 rIL_other_w18_7045_stage31 221 19 0 543852 18945713 = (543852, 18945713) := by decide +kernel
private theorem other_w18_7045_stage31 : pluckerUGFast 93 28 28 12 121 16 = (543852, 18945713) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage31 root_other_w18_7045_stage31 cm_other_w18_7045_stage31 rl_other_w18_7045_stage31
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage31_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage31_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage31_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage31_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage31_4]
  exact other_w18_7045_stage31_5
theorem w18_7045_stage31 : skewCheck 2901 3000 25000 16 ⟨68,93,28,28,12,4,161⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage31 rank_w18_7045_stage31 other_w18_7045_stage31 ug_w18_7045_stage31 (by decide +kernel)

private theorem stats_w18_7045_stage32 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w18_7045_stage32_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem rank_w18_7045_stage32_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
private theorem rank_w18_7045_stage32 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage32_0]
  exact rank_w18_7045_stage32_1
private def cML_ug_w18_7045_stage32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w18_7045_stage32 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w18_7045_stage32 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_ug_w18_7045_stage32 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w18_7045_stage32 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_ug_w18_7045_stage32 := by decide +kernel
private theorem rl_ug_w18_7045_stage32 : buildRInf 4 192 200 1 = rIL_ug_w18_7045_stage32 := by decide +kernel
private theorem ug_w18_7045_stage32_0 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage32 rIL_ug_w18_7045_stage32 192 26 116 0 0 = (129217, 886673) := by decide +kernel
private theorem ug_w18_7045_stage32_1 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage32 rIL_ug_w18_7045_stage32 192 26 90 129217 886673 = (425857, 6172002) := by decide +kernel
private theorem ug_w18_7045_stage32_2 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage32 rIL_ug_w18_7045_stage32 192 26 64 425857 6172002 = (594675, 13362224) := by decide +kernel
private theorem ug_w18_7045_stage32_3 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage32 rIL_ug_w18_7045_stage32 192 26 38 594675 13362224 = (638897, 16243544) := by decide +kernel
private theorem ug_w18_7045_stage32_4 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage32 rIL_ug_w18_7045_stage32 192 26 12 638897 16243544 = (638947, 16247891) := by decide +kernel
private theorem ug_w18_7045_stage32_5 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage32 rIL_ug_w18_7045_stage32 192 12 0 638947 16247891 = (638947, 16247891) := by decide +kernel
private theorem ug_w18_7045_stage32 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage32 root_ug_w18_7045_stage32 cm_ug_w18_7045_stage32 rl_ug_w18_7045_stage32
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage32_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage32_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage32_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage32_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage32_4]
  exact ug_w18_7045_stage32_5
private def cML_other_w18_7045_stage32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w18_7045_stage32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191]
private theorem cMF_other_w18_7045_stage32 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_other_w18_7045_stage32 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w18_7045_stage32 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_other_w18_7045_stage32 := by decide +kernel
private theorem rl_other_w18_7045_stage32 : buildRInf 14 192 200 1 = rIL_other_w18_7045_stage32 := by decide +kernel
private theorem other_w18_7045_stage32_0 : pluckerChunk 90 26 26 11 116 14 13 cML_other_w18_7045_stage32 rIL_other_w18_7045_stage32 192 26 116 0 0 = (111957, 1888453) := by decide +kernel
private theorem other_w18_7045_stage32_1 : pluckerChunk 90 26 26 11 116 14 13 cML_other_w18_7045_stage32 rIL_other_w18_7045_stage32 192 26 90 111957 1888453 = (349859, 8872331) := by decide +kernel
private theorem other_w18_7045_stage32_2 : pluckerChunk 90 26 26 11 116 14 13 cML_other_w18_7045_stage32 rIL_other_w18_7045_stage32 192 26 64 349859 8872331 = (457942, 14728645) := by decide +kernel
private theorem other_w18_7045_stage32_3 : pluckerChunk 90 26 26 11 116 14 13 cML_other_w18_7045_stage32 rIL_other_w18_7045_stage32 192 26 38 457942 14728645 = (466475, 15366545) := by decide +kernel
private theorem other_w18_7045_stage32_4 : pluckerChunk 90 26 26 11 116 14 13 cML_other_w18_7045_stage32 rIL_other_w18_7045_stage32 192 26 12 466475 15366545 = (466475, 15366545) := by decide +kernel
private theorem other_w18_7045_stage32_5 : pluckerChunk 90 26 26 11 116 14 13 cML_other_w18_7045_stage32 rIL_other_w18_7045_stage32 192 12 0 466475 15366545 = (466475, 15366545) := by decide +kernel
private theorem other_w18_7045_stage32 : pluckerUGFast 90 26 26 11 116 14 = (466475, 15366545) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage32 root_other_w18_7045_stage32 cm_other_w18_7045_stage32 rl_other_w18_7045_stage32
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage32_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage32_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage32_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage32_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage32_4]
  exact other_w18_7045_stage32_5
theorem w18_7045_stage32 : skewCheck 2901 3000 25000 14 ⟨66,90,26,26,11,4,165⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage32 rank_w18_7045_stage32 other_w18_7045_stage32 ug_w18_7045_stage32 (by decide +kernel)

private theorem stats_w18_7045_stage33 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w18_7045_stage33_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem rank_w18_7045_stage33_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem rank_w18_7045_stage33 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage33_0]
  exact rank_w18_7045_stage33_1
private def cML_ug_w18_7045_stage33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w18_7045_stage33 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w18_7045_stage33 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_ug_w18_7045_stage33 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w18_7045_stage33 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_ug_w18_7045_stage33 := by decide +kernel
private theorem rl_ug_w18_7045_stage33 : buildRInf 4 192 200 1 = rIL_ug_w18_7045_stage33 := by decide +kernel
private theorem ug_w18_7045_stage33_0 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage33 rIL_ug_w18_7045_stage33 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem ug_w18_7045_stage33_1 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage33 rIL_ug_w18_7045_stage33 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem ug_w18_7045_stage33_2 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage33 rIL_ug_w18_7045_stage33 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem ug_w18_7045_stage33_3 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage33 rIL_ug_w18_7045_stage33 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem ug_w18_7045_stage33_4 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage33 rIL_ug_w18_7045_stage33 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem ug_w18_7045_stage33_5 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage33 rIL_ug_w18_7045_stage33 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
private theorem ug_w18_7045_stage33 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage33 root_ug_w18_7045_stage33 cm_ug_w18_7045_stage33 rl_ug_w18_7045_stage33
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage33_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage33_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage33_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage33_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage33_4]
  exact ug_w18_7045_stage33_5
private def cML_other_w18_7045_stage33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w18_7045_stage33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191]
private theorem cMF_other_w18_7045_stage33 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_other_w18_7045_stage33 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w18_7045_stage33 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_other_w18_7045_stage33 := by decide +kernel
private theorem rl_other_w18_7045_stage33 : buildRInf 14 192 200 1 = rIL_other_w18_7045_stage33 := by decide +kernel
private theorem other_w18_7045_stage33_0 : pluckerChunk 89 26 26 11 115 14 13 cML_other_w18_7045_stage33 rIL_other_w18_7045_stage33 192 26 115 0 0 = (110231, 1859414) := by decide +kernel
private theorem other_w18_7045_stage33_1 : pluckerChunk 89 26 26 11 115 14 13 cML_other_w18_7045_stage33 rIL_other_w18_7045_stage33 192 26 89 110231 1859414 = (343141, 8691818) := by decide +kernel
private theorem other_w18_7045_stage33_2 : pluckerChunk 89 26 26 11 115 14 13 cML_other_w18_7045_stage33 rIL_other_w18_7045_stage33 192 26 63 343141 8691818 = (446236, 14267077) := by decide +kernel
private theorem other_w18_7045_stage33_3 : pluckerChunk 89 26 26 11 115 14 13 cML_other_w18_7045_stage33 rIL_other_w18_7045_stage33 192 26 37 446236 14267077 = (453200, 14786657) := by decide +kernel
private theorem other_w18_7045_stage33_4 : pluckerChunk 89 26 26 11 115 14 13 cML_other_w18_7045_stage33 rIL_other_w18_7045_stage33 192 26 11 453200 14786657 = (453200, 14786657) := by decide +kernel
private theorem other_w18_7045_stage33_5 : pluckerChunk 89 26 26 11 115 14 13 cML_other_w18_7045_stage33 rIL_other_w18_7045_stage33 192 11 0 453200 14786657 = (453200, 14786657) := by decide +kernel
private theorem other_w18_7045_stage33 : pluckerUGFast 89 26 26 11 115 14 = (453200, 14786657) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage33 root_other_w18_7045_stage33 cm_other_w18_7045_stage33 rl_other_w18_7045_stage33
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage33_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage33_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage33_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage33_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage33_4]
  exact other_w18_7045_stage33_5
theorem w18_7045_stage33 : skewCheck 2901 3000 25000 14 ⟨65,89,26,26,11,4,168⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage33 rank_w18_7045_stage33 other_w18_7045_stage33 ug_w18_7045_stage33 (by decide +kernel)

private theorem stats_w18_7045_stage34 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w18_7045_stage34_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem rank_w18_7045_stage34_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
private theorem rank_w18_7045_stage34 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage34_0]
  exact rank_w18_7045_stage34_1
private def cML_ug_w18_7045_stage34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_ug_w18_7045_stage34 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_ug_w18_7045_stage34 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_ug_w18_7045_stage34 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_ug_w18_7045_stage34 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_ug_w18_7045_stage34 := by decide +kernel
private theorem rl_ug_w18_7045_stage34 : buildRInf 4 180 200 1 = rIL_ug_w18_7045_stage34 := by decide +kernel
private theorem ug_w18_7045_stage34_0 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage34 rIL_ug_w18_7045_stage34 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem ug_w18_7045_stage34_1 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage34 rIL_ug_w18_7045_stage34 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem ug_w18_7045_stage34_2 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage34 rIL_ug_w18_7045_stage34 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem ug_w18_7045_stage34_3 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage34 rIL_ug_w18_7045_stage34 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem ug_w18_7045_stage34_4 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage34 rIL_ug_w18_7045_stage34 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w18_7045_stage34_5 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w18_7045_stage34 rIL_ug_w18_7045_stage34 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w18_7045_stage34 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage34 root_ug_w18_7045_stage34 cm_ug_w18_7045_stage34 rl_ug_w18_7045_stage34
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage34_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage34_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage34_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage34_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage34_4]
  exact ug_w18_7045_stage34_5
private def cML_other_w18_7045_stage34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_other_w18_7045_stage34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168]
private theorem cMF_other_w18_7045_stage34 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_other_w18_7045_stage34 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_other_w18_7045_stage34 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_other_w18_7045_stage34 := by decide +kernel
private theorem rl_other_w18_7045_stage34 : buildRInf 13 180 200 1 = rIL_other_w18_7045_stage34 := by decide +kernel
private theorem other_w18_7045_stage34_0 : pluckerChunk 86 25 25 11 111 13 13 cML_other_w18_7045_stage34 rIL_other_w18_7045_stage34 180 26 110 0 0 = (106779, 1694557) := by decide +kernel
private theorem other_w18_7045_stage34_1 : pluckerChunk 86 25 25 11 111 13 13 cML_other_w18_7045_stage34 rIL_other_w18_7045_stage34 180 26 84 106779 1694557 = (314239, 7729673) := by decide +kernel
private theorem other_w18_7045_stage34_2 : pluckerChunk 86 25 25 11 111 13 13 cML_other_w18_7045_stage34 rIL_other_w18_7045_stage34 180 26 58 314239 7729673 = (400052, 12326258) := by decide +kernel
private theorem other_w18_7045_stage34_3 : pluckerChunk 86 25 25 11 111 13 13 cML_other_w18_7045_stage34 rIL_other_w18_7045_stage34 180 26 32 400052 12326258 = (403767, 12601065) := by decide +kernel
private theorem other_w18_7045_stage34_4 : pluckerChunk 86 25 25 11 111 13 13 cML_other_w18_7045_stage34 rIL_other_w18_7045_stage34 180 26 6 403767 12601065 = (403767, 12601065) := by decide +kernel
private theorem other_w18_7045_stage34_5 : pluckerChunk 86 25 25 11 111 13 13 cML_other_w18_7045_stage34 rIL_other_w18_7045_stage34 180 6 0 403767 12601065 = (403767, 12601065) := by decide +kernel
private theorem other_w18_7045_stage34 : pluckerUGFast 86 25 25 11 111 13 = (403767, 12601065) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage34 root_other_w18_7045_stage34 cm_other_w18_7045_stage34 rl_other_w18_7045_stage34
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage34_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage34_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage34_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage34_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage34_4]
  exact other_w18_7045_stage34_5
theorem w18_7045_stage34 : skewCheck 2901 3000 25000 13 ⟨63,86,25,25,11,4,176⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage34 rank_w18_7045_stage34 other_w18_7045_stage34 ug_w18_7045_stage34 (by decide +kernel)

private theorem stats_w18_7045_stage35 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w18_7045_stage35_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem rank_w18_7045_stage35_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
private theorem rank_w18_7045_stage35 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage35_0]
  exact rank_w18_7045_stage35_1
private def cML_ug_w18_7045_stage35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage35 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem cMF_ug_w18_7045_stage35 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage35 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage35 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_ug_w18_7045_stage35 := by decide +kernel
private theorem rl_ug_w18_7045_stage35 : buildRInf 4 221 200 1 = rIL_ug_w18_7045_stage35 := by decide +kernel
private theorem ug_w18_7045_stage35_0 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage35 rIL_ug_w18_7045_stage35 221 26 124 0 0 = (136367, 934023) := by decide +kernel
private theorem ug_w18_7045_stage35_1 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage35 rIL_ug_w18_7045_stage35 221 26 98 136367 934023 = (502635, 6893368) := by decide +kernel
private theorem ug_w18_7045_stage35_2 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage35 rIL_ug_w18_7045_stage35 221 26 72 502635 6893368 = (726690, 15994018) := by decide +kernel
private theorem ug_w18_7045_stage35_3 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage35 rIL_ug_w18_7045_stage35 221 26 46 726690 15994018 = (803420, 20921719) := by decide +kernel
private theorem ug_w18_7045_stage35_4 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage35 rIL_ug_w18_7045_stage35 221 26 20 803420 20921719 = (805030, 21057947) := by decide +kernel
private theorem ug_w18_7045_stage35_5 : pluckerChunk 94 28 28 12 122 4 14 cML_ug_w18_7045_stage35 rIL_ug_w18_7045_stage35 221 20 0 805030 21057947 = (805030, 21057947) := by decide +kernel
private theorem ug_w18_7045_stage35 : pluckerUGFast 94 28 28 12 122 4 = (805030, 21057947) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage35 root_ug_w18_7045_stage35 cm_ug_w18_7045_stage35 rl_ug_w18_7045_stage35
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage35_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage35_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage35_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage35_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage35_4]
  exact ug_w18_7045_stage35_5
private def cML_other_w18_7045_stage35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_other_w18_7045_stage35 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage35 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage35 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_other_w18_7045_stage35 := by decide +kernel
private theorem rl_other_w18_7045_stage35 : buildRInf 17 221 200 1 = rIL_other_w18_7045_stage35 := by decide +kernel
private theorem other_w18_7045_stage35_0 : pluckerChunk 94 28 28 12 122 17 14 cML_other_w18_7045_stage35 rIL_other_w18_7045_stage35 221 26 124 0 0 = (113890, 2261440) := by decide +kernel
private theorem other_w18_7045_stage35_1 : pluckerChunk 94 28 28 12 122 17 14 cML_other_w18_7045_stage35 rIL_other_w18_7045_stage35 221 26 98 113890 2261440 = (395391, 10942322) := by decide +kernel
private theorem other_w18_7045_stage35_2 : pluckerChunk 94 28 28 12 122 17 14 cML_other_w18_7045_stage35 rIL_other_w18_7045_stage35 221 26 72 395391 10942322 = (530032, 18431705) := by decide +kernel
private theorem other_w18_7045_stage35_3 : pluckerChunk 94 28 28 12 122 17 14 cML_other_w18_7045_stage35 rIL_other_w18_7045_stage35 221 26 46 530032 18431705 = (543852, 19489565) := by decide +kernel
private theorem other_w18_7045_stage35_4 : pluckerChunk 94 28 28 12 122 17 14 cML_other_w18_7045_stage35 rIL_other_w18_7045_stage35 221 26 20 543852 19489565 = (543852, 19489565) := by decide +kernel
private theorem other_w18_7045_stage35_5 : pluckerChunk 94 28 28 12 122 17 14 cML_other_w18_7045_stage35 rIL_other_w18_7045_stage35 221 20 0 543852 19489565 = (543852, 19489565) := by decide +kernel
private theorem other_w18_7045_stage35 : pluckerUGFast 94 28 28 12 122 17 = (543852, 19489565) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage35 root_other_w18_7045_stage35 cm_other_w18_7045_stage35 rl_other_w18_7045_stage35
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage35_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage35_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage35_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage35_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage35_4]
  exact other_w18_7045_stage35_5
theorem w18_7045_stage35 : skewCheck 2901 3000 25000 17 ⟨69,94,28,28,12,4,177⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage35 rank_w18_7045_stage35 other_w18_7045_stage35 ug_w18_7045_stage35 (by decide +kernel)

private theorem stats_w18_7045_stage36 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w18_7045_stage36_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem rank_w18_7045_stage36_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
private theorem rank_w18_7045_stage36 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage36_0]
  exact rank_w18_7045_stage36_1
private def cML_ug_w18_7045_stage36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w18_7045_stage36 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem cMF_ug_w18_7045_stage36 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_ug_w18_7045_stage36 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w18_7045_stage36 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_ug_w18_7045_stage36 := by decide +kernel
private theorem rl_ug_w18_7045_stage36 : buildRInf 4 221 200 1 = rIL_ug_w18_7045_stage36 := by decide +kernel
private theorem ug_w18_7045_stage36_0 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage36 rIL_ug_w18_7045_stage36 221 26 123 0 0 = (134638, 922242) := by decide +kernel
private theorem ug_w18_7045_stage36_1 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage36 rIL_ug_w18_7045_stage36 221 26 97 134638 922242 = (495199, 6785289) := by decide +kernel
private theorem ug_w18_7045_stage36_2 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage36 rIL_ug_w18_7045_stage36 221 26 71 495199 6785289 = (713508, 15644568) := by decide +kernel
private theorem ug_w18_7045_stage36_3 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage36 rIL_ug_w18_7045_stage36 221 26 45 713508 15644568 = (785090, 20227561) := by decide +kernel
private theorem ug_w18_7045_stage36_4 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage36 rIL_ug_w18_7045_stage36 221 26 19 785090 20227561 = (786214, 20322603) := by decide +kernel
private theorem ug_w18_7045_stage36_5 : pluckerChunk 93 28 28 12 121 4 14 cML_ug_w18_7045_stage36 rIL_ug_w18_7045_stage36 221 19 0 786214 20322603 = (786214, 20322603) := by decide +kernel
private theorem ug_w18_7045_stage36 : pluckerUGFast 93 28 28 12 121 4 = (786214, 20322603) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage36 root_ug_w18_7045_stage36 cm_ug_w18_7045_stage36 rl_ug_w18_7045_stage36
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage36_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage36_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage36_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage36_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage36_4]
  exact ug_w18_7045_stage36_5
private def cML_other_w18_7045_stage36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w18_7045_stage36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem cMF_other_w18_7045_stage36 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_other_w18_7045_stage36 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w18_7045_stage36 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_other_w18_7045_stage36 := by decide +kernel
private theorem rl_other_w18_7045_stage36 : buildRInf 17 221 200 1 = rIL_other_w18_7045_stage36 := by decide +kernel
private theorem other_w18_7045_stage36_0 : pluckerChunk 93 28 28 12 121 17 14 cML_other_w18_7045_stage36 rIL_other_w18_7045_stage36 221 26 123 0 0 = (112161, 2227182) := by decide +kernel
private theorem other_w18_7045_stage36_1 : pluckerChunk 93 28 28 12 121 17 14 cML_other_w18_7045_stage36 rIL_other_w18_7045_stage36 221 26 97 112161 2227182 = (387955, 10726999) := by decide +kernel
private theorem other_w18_7045_stage36_2 : pluckerChunk 93 28 28 12 121 17 14 cML_other_w18_7045_stage36 rIL_other_w18_7045_stage36 221 26 71 387955 10726999 = (516851, 17885633) := by decide +kernel
private theorem other_w18_7045_stage36_3 : pluckerChunk 93 28 28 12 121 17 14 cML_other_w18_7045_stage36 rIL_other_w18_7045_stage36 221 26 45 516851 17885633 = (528475, 18773468) := by decide +kernel
private theorem other_w18_7045_stage36_4 : pluckerChunk 93 28 28 12 121 17 14 cML_other_w18_7045_stage36 rIL_other_w18_7045_stage36 221 26 19 528475 18773468 = (528475, 18773468) := by decide +kernel
private theorem other_w18_7045_stage36_5 : pluckerChunk 93 28 28 12 121 17 14 cML_other_w18_7045_stage36 rIL_other_w18_7045_stage36 221 19 0 528475 18773468 = (528475, 18773468) := by decide +kernel
private theorem other_w18_7045_stage36 : pluckerUGFast 93 28 28 12 121 17 = (528475, 18773468) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage36 root_other_w18_7045_stage36 cm_other_w18_7045_stage36 rl_other_w18_7045_stage36
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage36_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage36_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage36_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage36_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage36_4]
  exact other_w18_7045_stage36_5
theorem w18_7045_stage36 : skewCheck 2901 3000 25000 17 ⟨68,93,28,28,12,4,184⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage36 rank_w18_7045_stage36 other_w18_7045_stage36 ug_w18_7045_stage36 (by decide +kernel)

private theorem stats_w18_7045_stage37 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w18_7045_stage37_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem rank_w18_7045_stage37_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
private theorem rank_w18_7045_stage37 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage37_0]
  exact rank_w18_7045_stage37_1
private def cML_ug_w18_7045_stage37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w18_7045_stage37 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w18_7045_stage37 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_ug_w18_7045_stage37 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w18_7045_stage37 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_ug_w18_7045_stage37 := by decide +kernel
private theorem rl_ug_w18_7045_stage37 : buildRInf 4 192 200 1 = rIL_ug_w18_7045_stage37 := by decide +kernel
private theorem ug_w18_7045_stage37_0 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage37 rIL_ug_w18_7045_stage37 192 26 116 0 0 = (129217, 886673) := by decide +kernel
private theorem ug_w18_7045_stage37_1 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage37 rIL_ug_w18_7045_stage37 192 26 90 129217 886673 = (425857, 6172002) := by decide +kernel
private theorem ug_w18_7045_stage37_2 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage37 rIL_ug_w18_7045_stage37 192 26 64 425857 6172002 = (594675, 13362224) := by decide +kernel
private theorem ug_w18_7045_stage37_3 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage37 rIL_ug_w18_7045_stage37 192 26 38 594675 13362224 = (638897, 16243544) := by decide +kernel
private theorem ug_w18_7045_stage37_4 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage37 rIL_ug_w18_7045_stage37 192 26 12 638897 16243544 = (638947, 16247891) := by decide +kernel
private theorem ug_w18_7045_stage37_5 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w18_7045_stage37 rIL_ug_w18_7045_stage37 192 12 0 638947 16247891 = (638947, 16247891) := by decide +kernel
private theorem ug_w18_7045_stage37 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage37 root_ug_w18_7045_stage37 cm_ug_w18_7045_stage37 rl_ug_w18_7045_stage37
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage37_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage37_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage37_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage37_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage37_4]
  exact ug_w18_7045_stage37_5
private def cML_other_w18_7045_stage37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w18_7045_stage37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_other_w18_7045_stage37 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_other_w18_7045_stage37 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w18_7045_stage37 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_other_w18_7045_stage37 := by decide +kernel
private theorem rl_other_w18_7045_stage37 : buildRInf 15 192 200 1 = rIL_other_w18_7045_stage37 := by decide +kernel
private theorem other_w18_7045_stage37_0 : pluckerChunk 90 26 26 11 116 15 13 cML_other_w18_7045_stage37 rIL_other_w18_7045_stage37 192 26 116 0 0 = (110231, 1969645) := by decide +kernel
private theorem other_w18_7045_stage37_1 : pluckerChunk 90 26 26 11 116 15 13 cML_other_w18_7045_stage37 rIL_other_w18_7045_stage37 192 26 90 110231 1969645 = (343116, 9035459) := by decide +kernel
private theorem other_w18_7045_stage37_2 : pluckerChunk 90 26 26 11 116 15 13 cML_other_w18_7045_stage37 rIL_other_w18_7045_stage37 192 26 64 343116 9035459 = (446185, 14713006) := by decide +kernel
private theorem other_w18_7045_stage37_3 : pluckerChunk 90 26 26 11 116 15 13 cML_other_w18_7045_stage37 rIL_other_w18_7045_stage37 192 26 38 446185 14713006 = (453136, 15238607) := by decide +kernel
private theorem other_w18_7045_stage37_4 : pluckerChunk 90 26 26 11 116 15 13 cML_other_w18_7045_stage37 rIL_other_w18_7045_stage37 192 26 12 453136 15238607 = (453136, 15238607) := by decide +kernel
private theorem other_w18_7045_stage37_5 : pluckerChunk 90 26 26 11 116 15 13 cML_other_w18_7045_stage37 rIL_other_w18_7045_stage37 192 12 0 453136 15238607 = (453136, 15238607) := by decide +kernel
private theorem other_w18_7045_stage37 : pluckerUGFast 90 26 26 11 116 15 = (453136, 15238607) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage37 root_other_w18_7045_stage37 cm_other_w18_7045_stage37 rl_other_w18_7045_stage37
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage37_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage37_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage37_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage37_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage37_4]
  exact other_w18_7045_stage37_5
theorem w18_7045_stage37 : skewCheck 2901 3000 25000 15 ⟨66,90,26,26,11,4,191⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage37 rank_w18_7045_stage37 other_w18_7045_stage37 ug_w18_7045_stage37 (by decide +kernel)

private theorem stats_w18_7045_stage38 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w18_7045_stage38_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem rank_w18_7045_stage38_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem rank_w18_7045_stage38 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage38_0]
  exact rank_w18_7045_stage38_1
private def cML_ug_w18_7045_stage38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w18_7045_stage38 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w18_7045_stage38 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_ug_w18_7045_stage38 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w18_7045_stage38 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_ug_w18_7045_stage38 := by decide +kernel
private theorem rl_ug_w18_7045_stage38 : buildRInf 4 192 200 1 = rIL_ug_w18_7045_stage38 := by decide +kernel
private theorem ug_w18_7045_stage38_0 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage38 rIL_ug_w18_7045_stage38 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem ug_w18_7045_stage38_1 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage38 rIL_ug_w18_7045_stage38 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem ug_w18_7045_stage38_2 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage38 rIL_ug_w18_7045_stage38 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem ug_w18_7045_stage38_3 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage38 rIL_ug_w18_7045_stage38 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem ug_w18_7045_stage38_4 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage38 rIL_ug_w18_7045_stage38 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem ug_w18_7045_stage38_5 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w18_7045_stage38 rIL_ug_w18_7045_stage38 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
private theorem ug_w18_7045_stage38 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage38 root_ug_w18_7045_stage38 cm_ug_w18_7045_stage38 rl_ug_w18_7045_stage38
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage38_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage38_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage38_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage38_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage38_4]
  exact ug_w18_7045_stage38_5
private def cML_other_w18_7045_stage38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w18_7045_stage38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_other_w18_7045_stage38 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_other_w18_7045_stage38 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w18_7045_stage38 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_other_w18_7045_stage38 := by decide +kernel
private theorem rl_other_w18_7045_stage38 : buildRInf 15 192 200 1 = rIL_other_w18_7045_stage38 := by decide +kernel
private theorem other_w18_7045_stage38_0 : pluckerChunk 89 26 26 11 115 15 13 cML_other_w18_7045_stage38 rIL_other_w18_7045_stage38 192 26 115 0 0 = (108505, 1938880) := by decide +kernel
private theorem other_w18_7045_stage38_1 : pluckerChunk 89 26 26 11 115 15 13 cML_other_w18_7045_stage38 rIL_other_w18_7045_stage38 192 26 89 108505 1938880 = (336398, 8848203) := by decide +kernel
private theorem other_w18_7045_stage38_2 : pluckerChunk 89 26 26 11 115 15 13 cML_other_w18_7045_stage38 rIL_other_w18_7045_stage38 192 26 63 336398 8848203 = (434486, 14240121) := by decide +kernel
private theorem other_w18_7045_stage38_3 : pluckerChunk 89 26 26 11 115 15 13 cML_other_w18_7045_stage38 rIL_other_w18_7045_stage38 192 26 37 434486 14240121 = (440054, 14660439) := by decide +kernel
private theorem other_w18_7045_stage38_4 : pluckerChunk 89 26 26 11 115 15 13 cML_other_w18_7045_stage38 rIL_other_w18_7045_stage38 192 26 11 440054 14660439 = (440054, 14660439) := by decide +kernel
private theorem other_w18_7045_stage38_5 : pluckerChunk 89 26 26 11 115 15 13 cML_other_w18_7045_stage38 rIL_other_w18_7045_stage38 192 11 0 440054 14660439 = (440054, 14660439) := by decide +kernel
private theorem other_w18_7045_stage38 : pluckerUGFast 89 26 26 11 115 15 = (440054, 14660439) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage38 root_other_w18_7045_stage38 cm_other_w18_7045_stage38 rl_other_w18_7045_stage38
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage38_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage38_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage38_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage38_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage38_4]
  exact other_w18_7045_stage38_5
theorem w18_7045_stage38 : skewCheck 2901 3000 25000 15 ⟨65,89,26,26,11,4,196⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage38 rank_w18_7045_stage38 other_w18_7045_stage38 ug_w18_7045_stage38 (by decide +kernel)

private theorem stats_w18_7045_stage82 : triStatsFast 168 52 52 26 = (104247, 10067733, 3508713) := by decide +kernel
private theorem rank_w18_7045_stage82_0 : triRankChunk 123 52 52 26 70 99 0 = 429324 := by decide +kernel
private theorem rank_w18_7045_stage82_1 : triRankChunk 123 52 52 26 70 29 429324 = 3272499 := by decide +kernel
private theorem rank_w18_7045_stage82_2 : triRankChunk 123 52 52 26 29 0 3272499 = 3730227 := by decide +kernel
private theorem rank_w18_7045_stage82 : triRankFastB 123 168 52 52 26 = 3730227 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage82_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w18_7045_stage82_1]
  exact rank_w18_7045_stage82_2
private def cML_ug_w18_7045_stage82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 404, 429, 453, 476, 498, 519, 539, 558, 576, 593, 609, 624, 638, 651, 663, 674, 684, 693, 701, 708, 714, 719, 723, 726, 728]
private def rIL_ug_w18_7045_stage82 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_ug_w18_7045_stage82 : cFastB 52 52 26 220 52 52 = 729 := by decide +kernel
private theorem root_ug_w18_7045_stage82 : Nat.sqrt 729 = 27 := by decide +kernel
private theorem cm_ug_w18_7045_stage82 : buildCMid 52 52 26 220 (nmin (168 + 1) 52) 0 = cML_ug_w18_7045_stage82 := by decide +kernel
private theorem rl_ug_w18_7045_stage82 : buildRInf 22 729 200 1 = rIL_ug_w18_7045_stage82 := by decide +kernel
private theorem ug_w18_7045_stage82_0 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 246 0 0 = (233191, 5791197) := by decide +kernel
private theorem ug_w18_7045_stage82_1 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 220 233191 5791197 = (1568187, 42434979) := by decide +kernel
private theorem ug_w18_7045_stage82_2 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 194 1568187 42434979 = (3500667, 121288130) := by decide +kernel
private theorem ug_w18_7045_stage82_3 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 168 3500667 121288130 = (4940248, 217350694) := by decide +kernel
private theorem ug_w18_7045_stage82_4 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 142 4940248 217350694 = (5887025, 304987594) := by decide +kernel
private theorem ug_w18_7045_stage82_5 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 116 5887025 304987594 = (6341623, 358646721) := by decide +kernel
private theorem ug_w18_7045_stage82_6 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 90 6341623 358646721 = (6405423, 367678838) := by decide +kernel
private theorem ug_w18_7045_stage82_7 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 64 6405423 367678838 = (6405423, 367678838) := by decide +kernel
private theorem ug_w18_7045_stage82_8 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 38 6405423 367678838 = (6405423, 367678838) := by decide +kernel
private theorem ug_w18_7045_stage82_9 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 26 12 6405423 367678838 = (6405423, 367678838) := by decide +kernel
private theorem ug_w18_7045_stage82_10 : pluckerChunk 168 52 52 26 220 22 27 cML_ug_w18_7045_stage82 rIL_ug_w18_7045_stage82 729 12 0 6405423 367678838 = (6405423, 367678838) := by decide +kernel
private theorem ug_w18_7045_stage82 : pluckerUGFast 168 52 52 26 220 22 = (6405423, 367678838) := by
  apply pluckerUGFast_of_chunk cMF_ug_w18_7045_stage82 root_ug_w18_7045_stage82 cm_ug_w18_7045_stage82 rl_ug_w18_7045_stage82
  rw [show 52 + 220 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_0]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_1]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_2]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_3]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_4]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_5]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_6]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_7]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_8]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w18_7045_stage82_9]
  exact ug_w18_7045_stage82_10
private def cML_other_w18_7045_stage82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 404, 429, 453, 476, 498, 519, 539, 558, 576, 593, 609, 624, 638, 651, 663, 674, 684, 693, 701, 708, 714, 719, 723, 726, 728]
private def rIL_other_w18_7045_stage82 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726]
private theorem cMF_other_w18_7045_stage82 : cFastB 52 52 26 220 52 52 = 729 := by decide +kernel
private theorem root_other_w18_7045_stage82 : Nat.sqrt 729 = 27 := by decide +kernel
private theorem cm_other_w18_7045_stage82 : buildCMid 52 52 26 220 (nmin (168 + 1) 52) 0 = cML_other_w18_7045_stage82 := by decide +kernel
private theorem rl_other_w18_7045_stage82 : buildRInf 19 729 200 1 = rIL_other_w18_7045_stage82 := by decide +kernel
private theorem other_w18_7045_stage82_0 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 246 0 0 = (238378, 5204772) := by decide +kernel
private theorem other_w18_7045_stage82_1 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 220 238378 5204772 = (1606446, 38647473) := by decide +kernel
private theorem other_w18_7045_stage82_2 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 194 1606446 38647473 = (3600168, 113557136) := by decide +kernel
private theorem other_w18_7045_stage82_3 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 168 3600168 113557136 = (5101863, 208823710) := by decide +kernel
private theorem other_w18_7045_stage82_4 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 142 5101863 208823710 = (6110754, 298894548) := by decide +kernel
private theorem other_w18_7045_stage82_5 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 116 6110754 298894548 = (6626991, 358160189) := by decide +kernel
private theorem other_w18_7045_stage82_6 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 90 6626991 358160189 = (6722879, 371450014) := by decide +kernel
private theorem other_w18_7045_stage82_7 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 64 6722879 371450014 = (6722879, 371450014) := by decide +kernel
private theorem other_w18_7045_stage82_8 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 38 6722879 371450014 = (6722879, 371450014) := by decide +kernel
private theorem other_w18_7045_stage82_9 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 26 12 6722879 371450014 = (6722879, 371450014) := by decide +kernel
private theorem other_w18_7045_stage82_10 : pluckerChunk 168 52 52 26 220 19 27 cML_other_w18_7045_stage82 rIL_other_w18_7045_stage82 729 12 0 6722879 371450014 = (6722879, 371450014) := by decide +kernel
private theorem other_w18_7045_stage82 : pluckerUGFast 168 52 52 26 220 19 = (6722879, 371450014) := by
  apply pluckerUGFast_of_chunk cMF_other_w18_7045_stage82 root_other_w18_7045_stage82 cm_other_w18_7045_stage82 rl_other_w18_7045_stage82
  rw [show 52 + 220 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_0]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_1]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_2]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_3]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_4]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_5]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_6]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_7]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_8]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w18_7045_stage82_9]
  exact other_w18_7045_stage82_10
theorem w18_7045_stage82 : skewCheck 2901 3000 25000 19 ⟨123,168,52,52,26,22,160⟩ = true :=
  skewCheck_of_vals stats_w18_7045_stage82 rank_w18_7045_stage82 other_w18_7045_stage82 ug_w18_7045_stage82 (by decide +kernel)

theorem w18_7045_window_dimensions : windowCheck win704518 = true :=
  windowCheck_of_rows (W := win704518) (by decide) (by decide) (by decide) w18_7045_row0 w18_7045_row0 w18_7045_row0 w18_7045_row0 w18_7045_row0 w18_7045_row0 w18_7045_row6 w18_7045_row7 w18_7045_row8 w18_7045_row9 w18_7045_row10 w18_7045_row10

#print axioms w18_7045_window_dimensions

end Koala7000.MiddleBanks
