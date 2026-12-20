import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704592 : WindowCert :=
  { lo := 744, hi := 875
    ones := ![
    ⟨201,273,88,88,41,5,43417⟩,
    ⟨201,273,88,88,41,5,43417⟩,
    ⟨201,273,88,88,41,5,43417⟩,
    ⟨201,273,88,88,41,5,43417⟩,
    ⟨201,273,88,88,41,5,43417⟩,
    ⟨201,273,88,88,41,5,43417⟩,
    ⟨246,334,109,109,50,14,7230⟩,
    ⟨202,275,88,88,41,5,20485⟩,
    ⟨300,408,132,132,61,9,592⟩,
    ⟨285,387,127,127,59,2,407⟩]
    h0 := ⟨117,159,50,50,24,5,178⟩
    h1 := ⟨117,159,50,50,24,5,178⟩
    mI := 0
    skI := ⟨117,230,74,74,36,5,4⟩
    mT := 0
    skT := ⟨117,278,94,94,44,6,5⟩
    mU := 0
    skU := ⟨117,278,94,94,44,6,5⟩
  }

private theorem stats_w92_7045_row0 : triStatsFast 273 88 88 41 = (463680, 73151736, 26385842) := by decide +kernel
private theorem rank_w92_7045_row0_0 : triRankChunk 201 88 88 41 70 204 0 = 763312 := by decide +kernel
private theorem rank_w92_7045_row0_1 : triRankChunk 201 88 88 41 70 134 763312 = 6287042 := by decide +kernel
private theorem rank_w92_7045_row0_2 : triRankChunk 201 88 88 41 70 64 6287042 = 20414106 := by decide +kernel
private theorem rank_w92_7045_row0_3 : triRankChunk 201 88 88 41 64 0 20414106 = 27044100 := by decide +kernel
private theorem rank_w92_7045_row0 : triRankFastB 201 273 88 88 41 = 27044100 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 70 + 204 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row0_0]
  rw [show 204 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row0_1]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row0_2]
  exact rank_w92_7045_row0_3
private def cML_ug_w92_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w92_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980]
private theorem cMF_ug_w92_7045_row0 : cFastB 88 88 41 361 88 88 = 2016 := by decide +kernel
private theorem root_ug_w92_7045_row0 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w92_7045_row0 : buildCMid 88 88 41 361 (nmin (273 + 1) 88) 0 = cML_ug_w92_7045_row0 := by decide +kernel
private theorem rl_ug_w92_7045_row0 : buildRInf 5 2016 200 1 = rIL_ug_w92_7045_row0 := by decide +kernel
private theorem ug_w92_7045_row0_0 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 423 0 0 = (444129, 3475170) := by decide +kernel
private theorem ug_w92_7045_row0_1 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 397 444129 3475170 = (3124053, 31287246) := by decide +kernel
private theorem ug_w92_7045_row0_2 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 371 3124053 31287246 = (9755629, 119395414) := by decide +kernel
private theorem ug_w92_7045_row0_3 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 345 9755629 119395414 = (20438049, 312585667) := by decide +kernel
private theorem ug_w92_7045_row0_4 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 319 20438049 312585667 = (30774899, 651303391) := by decide +kernel
private theorem ug_w92_7045_row0_5 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 293 30774899 651303391 = (39954451, 1151178217) := by decide +kernel
private theorem ug_w92_7045_row0_6 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 267 39954451 1151178217 = (47800167, 1776580363) := by decide +kernel
private theorem ug_w92_7045_row0_7 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 241 47800167 1776580363 = (54283137, 2461074043) := by decide +kernel
private theorem ug_w92_7045_row0_8 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 215 54283137 2461074043 = (59403291, 3133801267) := by decide +kernel
private theorem ug_w92_7045_row0_9 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 189 59403291 3133801267 = (63160629, 3723895603) := by decide +kernel
private theorem ug_w92_7045_row0_10 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 163 63160629 3723895603 = (65560711, 4161583937) := by decide +kernel
private theorem ug_w92_7045_row0_11 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 137 65560711 4161583937 = (66729723, 4403905246) := by decide +kernel
private theorem ug_w92_7045_row0_12 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 111 66729723 4403905246 = (67035652, 4474993019) := by decide +kernel
private theorem ug_w92_7045_row0_13 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 85 67035652 4474993019 = (67042542, 4476772116) := by decide +kernel
private theorem ug_w92_7045_row0_14 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 59 67042542 4476772116 = (67042542, 4476772116) := by decide +kernel
private theorem ug_w92_7045_row0_15 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 33 67042542 4476772116 = (67042542, 4476772116) := by decide +kernel
private theorem ug_w92_7045_row0_16 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 26 7 67042542 4476772116 = (67042542, 4476772116) := by decide +kernel
private theorem ug_w92_7045_row0_17 : pluckerChunk 273 88 88 41 361 5 44 cML_ug_w92_7045_row0 rIL_ug_w92_7045_row0 2016 7 0 67042542 4476772116 = (67042542, 4476772116) := by decide +kernel
private theorem ug_w92_7045_row0 : pluckerUGFast 273 88 88 41 361 5 = (67042542, 4476772116) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_row0 root_ug_w92_7045_row0 cm_ug_w92_7045_row0 rl_ug_w92_7045_row0
  rw [show 88 + 361 = 26 + 423 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_0]
  rw [show 423 = 26 + 397 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_1]
  rw [show 397 = 26 + 371 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_2]
  rw [show 371 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_3]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_4]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_5]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_6]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_7]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_8]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_9]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_10]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_11]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_12]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_13]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_14]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_15]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row0_16]
  exact ug_w92_7045_row0_17
private theorem w92_7045_row0 : rowCheck 744 875 1 ⟨201,273,88,88,41,5,43417⟩ = true :=
  rowCheck_of_vals stats_w92_7045_row0 rank_w92_7045_row0 ug_w92_7045_row0 (by decide +kernel)

private theorem stats_w92_7045_row6 : triStatsFast 334 109 109 50 = (858330, 165940230, 60457440) := by decide +kernel
private theorem rank_w92_7045_row6_0 : triRankChunk 246 109 109 50 70 265 0 = 980671 := by decide +kernel
private theorem rank_w92_7045_row6_1 : triRankChunk 246 109 109 50 70 195 980671 = 7804281 := by decide +kernel
private theorem rank_w92_7045_row6_2 : triRankChunk 246 109 109 50 70 125 7804281 = 26506286 := by decide +kernel
private theorem rank_w92_7045_row6_3 : triRankChunk 246 109 109 50 70 55 26506286 = 55103261 := by decide +kernel
private theorem rank_w92_7045_row6_4 : triRankChunk 246 109 109 50 55 0 55103261 = 61112336 := by decide +kernel
private theorem rank_w92_7045_row6 : triRankFastB 246 334 109 109 50 = 61112336 := by
  apply triRankFastB_of_chunk
  rw [show 334 + 1 = 70 + 265 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row6_0]
  rw [show 265 = 70 + 195 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row6_1]
  rw [show 195 = 70 + 125 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row6_2]
  rw [show 125 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row6_3]
  exact rank_w92_7045_row6_4
private def cML_ug_w92_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1785, 1835, 1884, 1932, 1979, 2025, 2070, 2114, 2157, 2199, 2240, 2280, 2319, 2357, 2394, 2430, 2465, 2499, 2532, 2564, 2595, 2625, 2654, 2682, 2709, 2735, 2760, 2784, 2807, 2829, 2850, 2870, 2889, 2907, 2924, 2940, 2955, 2969, 2982, 2994, 3005, 3015, 3024, 3032, 3039, 3045, 3050, 3054, 3057, 3059]
private def rIL_ug_w92_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049]
private theorem cMF_ug_w92_7045_row6 : cFastB 109 109 50 443 109 109 = 3060 := by decide +kernel
private theorem root_ug_w92_7045_row6 : Nat.sqrt 3060 = 55 := by decide +kernel
private theorem cm_ug_w92_7045_row6 : buildCMid 109 109 50 443 (nmin (334 + 1) 109) 0 = cML_ug_w92_7045_row6 := by decide +kernel
private theorem rl_ug_w92_7045_row6 : buildRInf 14 3060 200 1 = rIL_ug_w92_7045_row6 := by decide +kernel
private theorem ug_w92_7045_row6_0 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 526 0 0 = (534037, 8984023) := by decide +kernel
private theorem ug_w92_7045_row6_1 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 500 534037 8984023 = (3787209, 71983563) := by decide +kernel
private theorem ug_w92_7045_row6_2 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 474 3787209 71983563 = (11932349, 253195847) := by decide +kernel
private theorem ug_w92_7045_row6_3 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 448 11932349 253195847 = (26722544, 626853638) := by decide +kernel
private theorem ug_w92_7045_row6_4 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 422 26722544 626853638 = (46302196, 1266266443) := by decide +kernel
private theorem ug_w92_7045_row6_5 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 396 46302196 1266266443 = (64496850, 2210005816) := by decide +kernel
private theorem ug_w92_7045_row6_6 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 370 64496850 2210005816 = (80787499, 3440838336) := by decide +kernel
private theorem ug_w92_7045_row6_7 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 344 80787499 3440838336 = (95024787, 4882964242) := by decide +kernel
private theorem ug_w92_7045_row6_8 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 318 95024787 4882964242 = (107193515, 6431415484) := by decide +kernel
private theorem ug_w92_7045_row6_9 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 292 107193515 6431415484 = (117293683, 7978626942) := by decide +kernel
private theorem ug_w92_7045_row6_10 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 266 117293683 7978626942 = (125325291, 9417033496) := by decide +kernel
private theorem ug_w92_7045_row6_11 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 240 125325291 9417033496 = (131288339, 10639070026) := by decide +kernel
private theorem ug_w92_7045_row6_12 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 214 131288339 10639070026 = (135189383, 11538751251) := by decide +kernel
private theorem ug_w92_7045_row6_13 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 188 135189383 11538751251 = (137211546, 12056996641) := by decide +kernel
private theorem ug_w92_7045_row6_14 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 162 137211546 12056996641 = (137871738, 12243567504) := by decide +kernel
private theorem ug_w92_7045_row6_15 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 136 137871738 12243567504 = (137919033, 12258189407) := by decide +kernel
private theorem ug_w92_7045_row6_16 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 110 137919033 12258189407 = (137919033, 12258189407) := by decide +kernel
private theorem ug_w92_7045_row6_17 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 84 137919033 12258189407 = (137919033, 12258189407) := by decide +kernel
private theorem ug_w92_7045_row6_18 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 58 137919033 12258189407 = (137919033, 12258189407) := by decide +kernel
private theorem ug_w92_7045_row6_19 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 32 137919033 12258189407 = (137919033, 12258189407) := by decide +kernel
private theorem ug_w92_7045_row6_20 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 26 6 137919033 12258189407 = (137919033, 12258189407) := by decide +kernel
private theorem ug_w92_7045_row6_21 : pluckerChunk 334 109 109 50 443 14 55 cML_ug_w92_7045_row6 rIL_ug_w92_7045_row6 3060 6 0 137919033 12258189407 = (137919033, 12258189407) := by decide +kernel
private theorem ug_w92_7045_row6 : pluckerUGFast 334 109 109 50 443 14 = (137919033, 12258189407) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_row6 root_ug_w92_7045_row6 cm_ug_w92_7045_row6 rl_ug_w92_7045_row6
  rw [show 109 + 443 = 26 + 526 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_0]
  rw [show 526 = 26 + 500 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_1]
  rw [show 500 = 26 + 474 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_2]
  rw [show 474 = 26 + 448 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_3]
  rw [show 448 = 26 + 422 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_4]
  rw [show 422 = 26 + 396 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_5]
  rw [show 396 = 26 + 370 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_6]
  rw [show 370 = 26 + 344 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_7]
  rw [show 344 = 26 + 318 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_8]
  rw [show 318 = 26 + 292 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_9]
  rw [show 292 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_10]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_11]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_12]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_13]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_14]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_15]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_16]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_17]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_18]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_19]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row6_20]
  exact ug_w92_7045_row6_21
private theorem w92_7045_row6 : rowCheck 744 875 1 ⟨246,334,109,109,50,14,7230⟩ = true :=
  rowCheck_of_vals stats_w92_7045_row6 rank_w92_7045_row6 ug_w92_7045_row6 (by decide +kernel)

private theorem stats_w92_7045_row7 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem rank_w92_7045_row7_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem rank_w92_7045_row7_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem rank_w92_7045_row7_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem rank_w92_7045_row7_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
private theorem rank_w92_7045_row7 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row7_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row7_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row7_2]
  exact rank_w92_7045_row7_3
private def cML_ug_w92_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w92_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980]
private theorem cMF_ug_w92_7045_row7 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_ug_w92_7045_row7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w92_7045_row7 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_ug_w92_7045_row7 := by decide +kernel
private theorem rl_ug_w92_7045_row7 : buildRInf 5 2016 200 1 = rIL_ug_w92_7045_row7 := by decide +kernel
private theorem ug_w92_7045_row7_0 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 425 0 0 = (447587, 3502190) := by decide +kernel
private theorem ug_w92_7045_row7_1 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 399 447587 3502190 = (3149559, 31541532) := by decide +kernel
private theorem ug_w92_7045_row7_2 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 373 3149559 31541532 = (9839349, 120411156) := by decide +kernel
private theorem ug_w92_7045_row7_3 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 347 9839349 120411156 = (20621995, 315383325) := by decide +kernel
private theorem ug_w92_7045_row7_4 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 321 20621995 315383325 = (31063677, 657538709) := by decide +kernel
private theorem ug_w92_7045_row7_5 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 295 31063677 657538709 = (40348061, 1163165791) := by decide +kernel
private theorem ug_w92_7045_row7_6 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 269 40348061 1163165791 = (48298609, 1796987865) := by decide +kernel
private theorem ug_w92_7045_row7_7 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 243 48298609 1796987865 = (54886411, 2492626965) := by decide +kernel
private theorem ug_w92_7045_row7_8 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 217 54886411 2492626965 = (60111397, 3179225241) := by decide +kernel
private theorem ug_w92_7045_row7_9 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 191 60111397 3179225241 = (63973567, 3785916261) := by decide +kernel
private theorem ug_w92_7045_row7_10 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 165 63973567 3785916261 = (66476522, 4242542198) := by decide +kernel
private theorem ug_w92_7045_row7_11 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 139 66476522 4242542198 = (67730125, 4502504343) := by decide +kernel
private theorem ug_w92_7045_row7_12 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 113 67730125 4502504343 = (68084141, 4584793806) := by decide +kernel
private theorem ug_w92_7045_row7_13 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 87 68084141 4584793806 = (68096122, 4587883244) := by decide +kernel
private theorem ug_w92_7045_row7_14 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 61 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem ug_w92_7045_row7_15 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 35 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem ug_w92_7045_row7_16 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 26 9 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem ug_w92_7045_row7_17 : pluckerChunk 275 88 88 41 363 5 44 cML_ug_w92_7045_row7 rIL_ug_w92_7045_row7 2016 9 0 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem ug_w92_7045_row7 : pluckerUGFast 275 88 88 41 363 5 = (68096122, 4587883244) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_row7 root_ug_w92_7045_row7 cm_ug_w92_7045_row7 rl_ug_w92_7045_row7
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row7_16]
  exact ug_w92_7045_row7_17
private theorem w92_7045_row7 : rowCheck 744 875 1 ⟨202,275,88,88,41,5,20485⟩ = true :=
  rowCheck_of_vals stats_w92_7045_row7 rank_w92_7045_row7 ug_w92_7045_row7 (by decide +kernel)

private theorem stats_w92_7045_row8 : triStatsFast 408 132 132 61 = (1531152, 361204188, 130777623) := by decide +kernel
private theorem rank_w92_7045_row8_0 : triRankChunk 300 132 132 61 70 339 0 = 1135461 := by decide +kernel
private theorem rank_w92_7045_row8_1 : triRankChunk 300 132 132 61 70 269 1135461 = 9048230 := by decide +kernel
private theorem rank_w92_7045_row8_2 : triRankChunk 300 132 132 61 70 199 9048230 = 31316345 := by decide +kernel
private theorem rank_w92_7045_row8_3 : triRankChunk 300 132 132 61 70 129 31316345 = 73983560 := by decide +kernel
private theorem rank_w92_7045_row8_4 : triRankChunk 300 132 132 61 70 59 73983560 = 123522762 := by decide +kernel
private theorem rank_w92_7045_row8_5 : triRankChunk 300 132 132 61 59 0 123522762 = 132754197 := by decide +kernel
private theorem rank_w92_7045_row8 : triRankFastB 300 408 132 132 61 = 132754197 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row8_4]
  exact rank_w92_7045_row8_5
private def cML_ug_w92_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2511, 2573, 2634, 2694, 2753, 2811, 2868, 2924, 2979, 3033, 3086, 3138, 3189, 3239, 3288, 3336, 3383, 3429, 3474, 3518, 3561, 3603, 3644, 3684, 3723, 3761, 3798, 3834, 3869, 3903, 3936, 3968, 3999, 4029, 4058, 4086, 4113, 4139, 4164, 4188, 4211, 4233, 4254, 4274, 4293, 4311, 4328, 4344, 4359, 4373, 4386, 4398, 4409, 4419, 4428, 4436, 4443, 4449, 4454, 4458, 4461, 4463]
private def rIL_ug_w92_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w92_7045_row8 : cFastB 132 132 61 540 132 132 = 4464 := by decide +kernel
private theorem root_ug_w92_7045_row8 : Nat.sqrt 4464 = 66 := by decide +kernel
private theorem cm_ug_w92_7045_row8 : buildCMid 132 132 61 540 (nmin (408 + 1) 132) 0 = cML_ug_w92_7045_row8 := by decide +kernel
private theorem rl_ug_w92_7045_row8 : buildRInf 9 4464 200 1 = rIL_ug_w92_7045_row8 := by decide +kernel
private theorem ug_w92_7045_row8_0 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w92_7045_row8_1 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w92_7045_row8_2 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w92_7045_row8_3 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w92_7045_row8_4 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 542 34452597 634662015 = (64452180, 1331972990) := by decide +kernel
private theorem ug_w92_7045_row8_5 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 516 64452180 1331972990 = (100715067, 2441677452) := by decide +kernel
private theorem ug_w92_7045_row8_6 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 490 100715067 2441677452 = (135128306, 4047618214) := by decide +kernel
private theorem ug_w92_7045_row8_7 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 464 135128306 4047618214 = (167113896, 6198132695) := by decide +kernel
private theorem ug_w92_7045_row8_8 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 438 167113896 6198132695 = (196294895, 8858052040) := by decide +kernel
private theorem ug_w92_7045_row8_9 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 412 196294895 8858052040 = (222488326, 11917177265) := by decide +kernel
private theorem ug_w92_7045_row8_10 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 386 222488326 11917177265 = (245664128, 15224838609) := by decide +kernel
private theorem ug_w92_7045_row8_11 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 360 245664128 15224838609 = (265822266, 18624123641) := by decide +kernel
private theorem ug_w92_7045_row8_12 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 334 265822266 18624123641 = (282962740, 21958113833) := by decide +kernel
private theorem ug_w92_7045_row8_13 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 308 282962740 21958113833 = (297085550, 25069890657) := by decide +kernel
private theorem ug_w92_7045_row8_14 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 282 297085550 25069890657 = (308190696, 27802535585) := by decide +kernel
private theorem ug_w92_7045_row8_15 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 256 308190696 27802535585 = (316283272, 30000586181) := by decide +kernel
private theorem ug_w92_7045_row8_16 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 230 316283272 30000586181 = (321509311, 31552568784) := by decide +kernel
private theorem ug_w92_7045_row8_17 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 204 321509311 31552568784 = (324294990, 32451173536) := by decide +kernel
private theorem ug_w92_7045_row8_18 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 178 324294990 32451173536 = (325299409, 32802134869) := by decide +kernel
private theorem ug_w92_7045_row8_19 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 152 325299409 32802134869 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w92_7045_row8_20 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 126 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w92_7045_row8_21 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 100 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w92_7045_row8_22 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 74 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w92_7045_row8_23 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 48 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w92_7045_row8_24 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 26 22 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w92_7045_row8_25 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w92_7045_row8 rIL_ug_w92_7045_row8 4464 22 0 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w92_7045_row8 : pluckerUGFast 408 132 132 61 540 9 = (325409222, 32843530170) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_row8 root_ug_w92_7045_row8 cm_ug_w92_7045_row8 rl_ug_w92_7045_row8
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row8_24]
  exact ug_w92_7045_row8_25
private theorem w92_7045_row8 : rowCheck 744 875 1 ⟨300,408,132,132,61,9,592⟩ = true :=
  rowCheck_of_vals stats_w92_7045_row8 rank_w92_7045_row8 ug_w92_7045_row8 (by decide +kernel)

private theorem stats_w92_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w92_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w92_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w92_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w92_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w92_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w92_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w92_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row9_4]
  exact rank_w92_7045_row9_5
private def cML_ug_w92_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w92_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w92_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w92_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w92_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w92_7045_row9 := by decide +kernel
private theorem rl_ug_w92_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w92_7045_row9 := by decide +kernel
private theorem ug_w92_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w92_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w92_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w92_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w92_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w92_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w92_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w92_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w92_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w92_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w92_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w92_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w92_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w92_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w92_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w92_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w92_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w92_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w92_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w92_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w92_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w92_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w92_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w92_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w92_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w92_7045_row9 rIL_ug_w92_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w92_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_row9 root_ug_w92_7045_row9 cm_ug_w92_7045_row9 rl_ug_w92_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row9_23]
  exact ug_w92_7045_row9_24
private theorem w92_7045_row9 : rowCheck 744 875 1 ⟨285,387,127,127,59,2,407⟩ = true :=
  rowCheck_of_vals stats_w92_7045_row9 rank_w92_7045_row9 ug_w92_7045_row9 (by decide +kernel)

private theorem stats_w92_7045_row10 : triStatsFast 159 50 50 24 = (91125, 8345475, 2944575) := by decide +kernel
private theorem rank_w92_7045_row10_0 : triRankChunk 117 50 50 24 70 90 0 = 439895 := by decide +kernel
private theorem rank_w92_7045_row10_1 : triRankChunk 117 50 50 24 70 20 439895 = 2957135 := by decide +kernel
private theorem rank_w92_7045_row10_2 : triRankChunk 117 50 50 24 20 0 2957135 = 3115370 := by decide +kernel
private theorem rank_w92_7045_row10 : triRankFastB 117 159 50 50 24 = 3115370 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row10_0]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_row10_1]
  exact rank_w92_7045_row10_2
private def cML_ug_w92_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 399, 422, 444, 465, 485, 504, 522, 539, 555, 570, 584, 597, 609, 620, 630, 639, 647, 654, 660, 665, 669, 672, 674]
private def rIL_ug_w92_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657]
private theorem cMF_ug_w92_7045_row10 : cFastB 50 50 24 209 50 50 = 675 := by decide +kernel
private theorem root_ug_w92_7045_row10 : Nat.sqrt 675 = 25 := by decide +kernel
private theorem cm_ug_w92_7045_row10 : buildCMid 50 50 24 209 (nmin (159 + 1) 50) 0 = cML_ug_w92_7045_row10 := by decide +kernel
private theorem rl_ug_w92_7045_row10 : buildRInf 5 675 200 1 = rIL_ug_w92_7045_row10 := by decide +kernel
private theorem ug_w92_7045_row10_0 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 233 0 0 = (247023, 1935030) := by decide +kernel
private theorem ug_w92_7045_row10_1 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 207 247023 1935030 = (1666782, 16791096) := by decide +kernel
private theorem ug_w92_7045_row10_2 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 181 1666782 16791096 = (3658309, 59239300) := by decide +kernel
private theorem ug_w92_7045_row10_3 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 155 3658309 59239300 = (5229832, 129635463) := by decide +kernel
private theorem ug_w92_7045_row10_4 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 129 5229832 129635463 = (6345349, 208278261) := by decide +kernel
private theorem ug_w92_7045_row10_5 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 103 6345349 208278261 = (7004567, 271463753) := by decide +kernel
private theorem ug_w92_7045_row10_6 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 77 7004567 271463753 = (7235273, 299124694) := by decide +kernel
private theorem ug_w92_7045_row10_7 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 51 7235273 299124694 = (7248412, 300987972) := by decide +kernel
private theorem ug_w92_7045_row10_8 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 26 25 7248412 300987972 = (7248412, 300987972) := by decide +kernel
private theorem ug_w92_7045_row10_9 : pluckerChunk 159 50 50 24 209 5 25 cML_ug_w92_7045_row10 rIL_ug_w92_7045_row10 675 25 0 7248412 300987972 = (7248412, 300987972) := by decide +kernel
private theorem ug_w92_7045_row10 : pluckerUGFast 159 50 50 24 209 5 = (7248412, 300987972) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_row10 root_ug_w92_7045_row10 cm_ug_w92_7045_row10 rl_ug_w92_7045_row10
  rw [show 50 + 209 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_row10_8]
  exact ug_w92_7045_row10_9
private theorem w92_7045_row10 : rowCheck 744 875 2 ⟨117,159,50,50,24,5,178⟩ = true :=
  rowCheck_of_vals stats_w92_7045_row10 rank_w92_7045_row10 ug_w92_7045_row10 (by decide +kernel)

private theorem stats_w92_7045_stage0 : triStatsFast 218 69 69 32 = (231363, 29077334, 10315294) := by decide +kernel
private theorem rank_w92_7045_stage0_0 : triRankChunk 160 69 69 32 70 149 0 = 571664 := by decide +kernel
private theorem rank_w92_7045_stage0_1 : triRankChunk 160 69 69 32 70 79 571664 = 4821844 := by decide +kernel
private theorem rank_w92_7045_stage0_2 : triRankChunk 160 69 69 32 70 9 4821844 = 10718240 := by decide +kernel
private theorem rank_w92_7045_stage0_3 : triRankChunk 160 69 69 32 9 0 10718240 = 10743650 := by decide +kernel
private theorem rank_w92_7045_stage0 : triRankFastB 160 218 69 69 32 = 10743650 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_stage0_0]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_stage0_1]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_stage0_2]
  exact rank_w92_7045_stage0_3
private def cML_ug_w92_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_ug_w92_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_ug_w92_7045_stage0 : cFastB 69 69 32 287 69 69 = 1254 := by decide +kernel
private theorem root_ug_w92_7045_stage0 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem cm_ug_w92_7045_stage0 : buildCMid 69 69 32 287 (nmin (218 + 1) 69) 0 = cML_ug_w92_7045_stage0 := by decide +kernel
private theorem rl_ug_w92_7045_stage0 : buildRInf 39 1254 200 1 = rIL_ug_w92_7045_stage0 := by decide +kernel
private theorem ug_w92_7045_stage0_0 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 330 0 0 = (290248, 12141212) := by decide +kernel
private theorem ug_w92_7045_stage0_1 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 304 290248 12141212 = (1989036, 87598743) := by decide +kernel
private theorem ug_w92_7045_stage0_2 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 278 1989036 87598743 = (5823382, 274858517) := by decide +kernel
private theorem ug_w92_7045_stage0_3 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 252 5823382 274858517 = (9581136, 535151992) := by decide +kernel
private theorem ug_w92_7045_stage0_4 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 226 9581136 535151992 = (12491186, 812406983) := by decide +kernel
private theorem ug_w92_7045_stage0_5 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 200 12491186 812406983 = (14553532, 1062542882) := by decide +kernel
private theorem ug_w92_7045_stage0_6 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 174 14553532 1062542882 = (15768179, 1241478594) := by decide +kernel
private theorem ug_w92_7045_stage0_7 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 148 15768179 1241478594 = (16179317, 1312731104) := by decide +kernel
private theorem ug_w92_7045_stage0_8 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 122 16179317 1312731104 = (16195166, 1315890273) := by decide +kernel
private theorem ug_w92_7045_stage0_9 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 96 16195166 1315890273 = (16195166, 1315890273) := by decide +kernel
private theorem ug_w92_7045_stage0_10 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 70 16195166 1315890273 = (16195166, 1315890273) := by decide +kernel
private theorem ug_w92_7045_stage0_11 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 44 16195166 1315890273 = (16195166, 1315890273) := by decide +kernel
private theorem ug_w92_7045_stage0_12 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 26 18 16195166 1315890273 = (16195166, 1315890273) := by decide +kernel
private theorem ug_w92_7045_stage0_13 : pluckerChunk 218 69 69 32 287 39 35 cML_ug_w92_7045_stage0 rIL_ug_w92_7045_stage0 1254 18 0 16195166 1315890273 = (16195166, 1315890273) := by decide +kernel
private theorem ug_w92_7045_stage0 : pluckerUGFast 218 69 69 32 287 39 = (16195166, 1315890273) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_stage0 root_ug_w92_7045_stage0 cm_ug_w92_7045_stage0 rl_ug_w92_7045_stage0
  rw [show 69 + 287 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_0]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_1]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_2]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_3]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_4]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_5]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_6]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_7]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_8]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_9]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_10]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_11]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage0_12]
  exact ug_w92_7045_stage0_13
private def cML_other_w92_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_other_w92_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232]
private theorem cMF_other_w92_7045_stage0 : cFastB 69 69 32 287 69 69 = 1254 := by decide +kernel
private theorem root_other_w92_7045_stage0 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem cm_other_w92_7045_stage0 : buildCMid 69 69 32 287 (nmin (218 + 1) 69) 0 = cML_other_w92_7045_stage0 := by decide +kernel
private theorem rl_other_w92_7045_stage0 : buildRInf 16 1254 200 1 = rIL_other_w92_7045_stage0 := by decide +kernel
private theorem other_w92_7045_stage0_0 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 330 0 0 = (330015, 6213675) := by decide +kernel
private theorem other_w92_7045_stage0_1 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 304 330015 6213675 = (2282355, 48001713) := by decide +kernel
private theorem other_w92_7045_stage0_2 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 278 2282355 48001713 = (6764563, 162008891) := by decide +kernel
private theorem other_w92_7045_stage0_3 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 252 6764563 162008891 = (11356019, 362057030) := by decide +kernel
private theorem other_w92_7045_stage0_4 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 226 11356019 362057030 = (15108885, 621746421) := by decide +kernel
private theorem other_w92_7045_stage0_5 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 200 15108885 621746421 = (18014047, 898143152) := by decide +kernel
private theorem other_w92_7045_stage0_6 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 174 18014047 898143152 = (20071505, 1147166615) := by decide +kernel
private theorem other_w92_7045_stage0_7 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 148 20071505 1147166615 = (21281340, 1324747817) := by decide +kernel
private theorem other_w92_7045_stage0_8 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 122 21281340 1324747817 = (21706465, 1397925684) := by decide +kernel
private theorem other_w92_7045_stage0_9 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 96 21706465 1397925684 = (21735621, 1403652866) := by decide +kernel
private theorem other_w92_7045_stage0_10 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 70 21735621 1403652866 = (21735621, 1403652866) := by decide +kernel
private theorem other_w92_7045_stage0_11 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 44 21735621 1403652866 = (21735621, 1403652866) := by decide +kernel
private theorem other_w92_7045_stage0_12 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 26 18 21735621 1403652866 = (21735621, 1403652866) := by decide +kernel
private theorem other_w92_7045_stage0_13 : pluckerChunk 218 69 69 32 287 16 35 cML_other_w92_7045_stage0 rIL_other_w92_7045_stage0 1254 18 0 21735621 1403652866 = (21735621, 1403652866) := by decide +kernel
private theorem other_w92_7045_stage0 : pluckerUGFast 218 69 69 32 287 16 = (21735621, 1403652866) := by
  apply pluckerUGFast_of_chunk cMF_other_w92_7045_stage0 root_other_w92_7045_stage0 cm_other_w92_7045_stage0 rl_other_w92_7045_stage0
  rw [show 69 + 287 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_0]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_1]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_2]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_3]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_4]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_5]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_6]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_7]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_8]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_9]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_10]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_11]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage0_12]
  exact other_w92_7045_stage0_13
theorem w92_7045_stage0 : skewCheck 744 875 25000 16 ⟨160,218,69,69,32,39,185⟩ = true :=
  skewCheck_of_vals stats_w92_7045_stage0 rank_w92_7045_stage0 other_w92_7045_stage0 ug_w92_7045_stage0 (by decide +kernel)

private theorem stats_w92_7045_stage1 : triStatsFast 230 74 74 36 = (279942, 37198616, 13412944) := by decide +kernel
private theorem rank_w92_7045_stage1_0 : triRankChunk 169 74 74 36 70 161 0 = 641591 := by decide +kernel
private theorem rank_w92_7045_stage1_1 : triRankChunk 169 74 74 36 70 91 641591 = 5312790 := by decide +kernel
private theorem rank_w92_7045_stage1_2 : triRankChunk 169 74 74 36 70 21 5312790 = 13434468 := by decide +kernel
private theorem rank_w92_7045_stage1_3 : triRankChunk 169 74 74 36 21 0 13434468 = 13707202 := by decide +kernel
private theorem rank_w92_7045_stage1 : triRankFastB 169 230 74 74 36 = 13707202 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_stage1_0]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_stage1_1]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w92_7045_stage1_2]
  exact rank_w92_7045_stage1_3
private def cML_ug_w92_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_ug_w92_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891, 936, 982, 1028, 1075, 1122, 1170, 1218, 1267, 1316, 1366, 1416]
private theorem cMF_ug_w92_7045_stage1 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem root_ug_w92_7045_stage1 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem cm_ug_w92_7045_stage1 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_ug_w92_7045_stage1 := by decide +kernel
private theorem rl_ug_w92_7045_stage1 : buildRInf 27 1443 200 1 = rIL_ug_w92_7045_stage1 := by decide +kernel
private theorem ug_w92_7045_stage1_0 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 352 0 0 = (331744, 9895388) := by decide +kernel
private theorem ug_w92_7045_stage1_1 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 326 331744 9895388 = (2295108, 73515327) := by decide +kernel
private theorem ug_w92_7045_stage1_2 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 300 2295108 73515327 = (6994773, 240836441) := by decide +kernel
private theorem ug_w92_7045_stage1_3 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 274 6994773 240836441 = (12316054, 518602410) := by decide +kernel
private theorem ug_w92_7045_stage1_4 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 248 12316054 518602410 = (16663215, 858378639) := by decide +kernel
private theorem ug_w92_7045_stage1_5 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 222 16663215 858378639 = (20034908, 1209604280) := by decide +kernel
private theorem ug_w92_7045_stage1_6 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 196 20034908 1209604280 = (22431133, 1521554997) := by decide +kernel
private theorem ug_w92_7045_stage1_7 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 170 22431133 1521554997 = (23851929, 1743510042) := by decide +kernel
private theorem ug_w92_7045_stage1_8 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 144 23851929 1743510042 = (24354894, 1835195297) := by decide +kernel
private theorem ug_w92_7045_stage1_9 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 118 24354894 1835195297 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w92_7045_stage1_10 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 92 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w92_7045_stage1_11 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 66 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w92_7045_stage1_12 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 40 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w92_7045_stage1_13 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 26 14 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w92_7045_stage1_14 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w92_7045_stage1 rIL_ug_w92_7045_stage1 1443 14 0 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w92_7045_stage1 : pluckerUGFast 230 74 74 36 304 27 = (24385350, 1841529602) := by
  apply pluckerUGFast_of_chunk cMF_ug_w92_7045_stage1 root_ug_w92_7045_stage1 cm_ug_w92_7045_stage1 rl_ug_w92_7045_stage1
  rw [show 74 + 304 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_0]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_1]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_2]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_3]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_4]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_5]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_6]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_7]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_8]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_9]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_10]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_11]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_12]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w92_7045_stage1_13]
  exact ug_w92_7045_stage1_14
private def cML_other_w92_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_other_w92_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366, 1424]
private theorem cMF_other_w92_7045_stage1 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem root_other_w92_7045_stage1 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem cm_other_w92_7045_stage1 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_other_w92_7045_stage1 := by decide +kernel
private theorem rl_other_w92_7045_stage1 : buildRInf 36 1443 200 1 = rIL_other_w92_7045_stage1 := by decide +kernel
private theorem other_w92_7045_stage1_0 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 352 0 0 = (316183, 12277103) := by decide +kernel
private theorem other_w92_7045_stage1_1 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 326 316183 12277103 = (2180331, 89468925) := by decide +kernel
private theorem other_w92_7045_stage1_2 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 300 2180331 89468925 = (6619389, 287651416) := by decide +kernel
private theorem other_w92_7045_stage1_3 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 274 6619389 287651416 = (11582900, 594274369) := by decide +kernel
private theorem other_w92_7045_stage1_4 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 248 11582900 594274369 = (15570663, 944412352) := by decide +kernel
private theorem other_w92_7045_stage1_5 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 222 15570663 944412352 = (18582958, 1287311051) := by decide +kernel
private theorem other_w92_7045_stage1_6 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 196 18582958 1287311051 = (20619785, 1572246130) := by decide +kernel
private theorem other_w92_7045_stage1_7 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 170 20619785 1572246130 = (21683545, 1748869470) := by decide +kernel
private theorem other_w92_7045_stage1_8 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 144 21683545 1748869470 = (21927030, 1795645521) := by decide +kernel
private theorem other_w92_7045_stage1_9 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 118 21927030 1795645521 = (21927799, 1795816101) := by decide +kernel
private theorem other_w92_7045_stage1_10 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 92 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w92_7045_stage1_11 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 66 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w92_7045_stage1_12 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 40 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w92_7045_stage1_13 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 26 14 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w92_7045_stage1_14 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w92_7045_stage1 rIL_other_w92_7045_stage1 1443 14 0 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w92_7045_stage1 : pluckerUGFast 230 74 74 36 304 36 = (21927799, 1795816101) := by
  apply pluckerUGFast_of_chunk cMF_other_w92_7045_stage1 root_other_w92_7045_stage1 cm_other_w92_7045_stage1 rl_other_w92_7045_stage1
  rw [show 74 + 304 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_0]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_1]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_2]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_3]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_4]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_5]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_6]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_7]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_8]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_9]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_10]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_11]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_12]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w92_7045_stage1_13]
  exact other_w92_7045_stage1_14
theorem w92_7045_stage1 : skewCheck 744 875 25000 36 ⟨169,230,74,74,36,27,212⟩ = true :=
  skewCheck_of_vals stats_w92_7045_stage1 rank_w92_7045_stage1 other_w92_7045_stage1 ug_w92_7045_stage1 (by decide +kernel)

theorem w92_7045_window_dimensions : windowCheck win704592 = true :=
  windowCheck_of_rows (W := win704592) (by decide) (by decide) (by decide) w92_7045_row0 w92_7045_row0 w92_7045_row0 w92_7045_row0 w92_7045_row0 w92_7045_row0 w92_7045_row6 w92_7045_row7 w92_7045_row8 w92_7045_row9 w92_7045_row10 w92_7045_row10

#print axioms w92_7045_window_dimensions

end Koala7000.MiddleBanks
