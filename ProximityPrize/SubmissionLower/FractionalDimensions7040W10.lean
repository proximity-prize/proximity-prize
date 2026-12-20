import ProximityPrize.SubmissionLower.FirstFractionalDimensions7040
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704010 : WindowCert :=
  { lo := 2601, hi := 2750
    ones := ![
    ⟨204,277,90,90,42,3,88717⟩,
    ⟨204,277,90,90,42,3,88717⟩,
    ⟨204,277,90,90,42,3,88717⟩,
    ⟨204,277,90,90,42,3,88717⟩,
    ⟨204,277,90,90,42,3,88717⟩,
    ⟨204,277,90,90,42,3,88717⟩,
    ⟨271,369,119,119,55,7,19755⟩,
    ⟨279,379,125,125,60,8,409989⟩,
    ⟨296,402,131,131,59,9,284887⟩,
    ⟨284,386,126,126,59,5,2386⟩]
    h0 := ⟨61,83,26,26,12,2,82⟩
    h1 := ⟨61,83,26,26,12,2,82⟩
    mI := 0
    skI := ⟨128,186,59,59,27,205,2⟩
    mT := 0
    skT := ⟨65,202,69,69,32,240,2⟩
    mU := 0
    skU := ⟨65,202,69,69,32,240,2⟩
  }

private theorem stats_r0 : triStatsFast 277 90 90 42 = (490931, 78666952, 28569716) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 204 90 90 42 70 208 0 = 800836 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 204 90 90 42 70 138 800836 = 6507133 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 204 90 90 42 70 68 6507133 = 21218544 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 204 90 90 42 68 0 21218544 = 29028349 := by decide +kernel
private theorem rank_r0 : triRankFastB 204 277 90 90 42 = 29028349 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 70 + 208 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 208 = 70 + 138 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 138 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1246, 1287, 1327, 1366, 1404, 1441, 1477, 1512, 1546, 1579, 1611, 1642, 1672, 1701, 1729, 1756, 1782, 1807, 1831, 1854, 1876, 1897, 1917, 1936, 1954, 1971, 1987, 2002, 2016, 2029, 2041, 2052, 2062, 2071, 2079, 2086, 2092, 2097, 2101, 2104, 2106]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098]
private theorem cMF_ug_r0 : cFastB 90 90 42 367 90 90 = 2107 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 2107 = 45 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 90 90 42 367 (nmin (277 + 1) 90) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 3 2107 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 431 0 0 = (454503, 2647224) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 405 454503 2647224 = (3200571, 25648962) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 379 3200571 25648962 = (10006789, 102429062) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 353 10006789 102429062 = (21283955, 276956309) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 327 21283955 276956309 = (32511105, 592724433) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 301 32511105 592724433 = (42628478, 1077770097) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 275 42628478 1077770097 = (51388582, 1712445479) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 249 51388582 1712445479 = (58726315, 2433587303) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 223 58726315 2433587303 = (64639716, 3167389255) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 197 64639716 3167389255 = (69128785, 3839786071) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 171 69128785 3839786071 = (72194608, 4376918826) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 145 72194608 4376918826 = (73905343, 4719342557) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 119 73905343 4719342557 = (74540731, 4862381263) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 93 74540731 4862381263 = (74609635, 4879599104) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 67 74609635 4879599104 = (74609635, 4879599104) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 41 74609635 4879599104 = (74609635, 4879599104) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 26 15 74609635 4879599104 = (74609635, 4879599104) := by decide +kernel
private theorem ug_r0_17 : pluckerChunk 277 90 90 42 367 3 45 cML_ug_r0 rIL_ug_r0 2107 15 0 74609635 4879599104 = (74609635, 4879599104) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 277 90 90 42 367 3 = (74609635, 4879599104) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 90 + 367 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_16]
  exact ug_r0_17
private theorem r0 : rowCheck 2601 2750 1 ⟨204,277,90,90,42,3,88717⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 369 119 119 55 = (1130220, 241033520, 87011680) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 271 119 119 55 70 300 0 = 993704 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 271 119 119 55 70 230 993704 = 8126525 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 271 119 119 55 70 160 8126525 = 28169701 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 271 119 119 55 70 90 28169701 = 64715876 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 271 119 119 55 70 20 64715876 = 88061911 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 271 119 119 55 20 0 88061911 = 88457306 := by decide +kernel
private theorem rank_r6 : triRankFastB 271 369 119 119 55 = 88457306 := by
  apply triRankFastB_of_chunk
  rw [show 369 + 1 = 70 + 300 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 300 = 70 + 230 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 230 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1652, 1708, 1764, 1820, 1876, 1932, 1988, 2044, 2100, 2155, 2209, 2262, 2314, 2365, 2415, 2464, 2512, 2559, 2605, 2650, 2694, 2737, 2779, 2820, 2860, 2899, 2937, 2974, 3010, 3045, 3079, 3112, 3144, 3175, 3205, 3234, 3262, 3289, 3315, 3340, 3364, 3387, 3409, 3430, 3450, 3469, 3487, 3504, 3520, 3535, 3549, 3562, 3574, 3585, 3595, 3604, 3612, 3619, 3625, 3630, 3634, 3637, 3639]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637]
private theorem cMF_ug_r6 : cFastB 119 119 55 488 119 119 = 3640 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 3640 = 60 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 119 119 55 488 (nmin (369 + 1) 119) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 7 3640 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 581 0 0 = (606655, 5958420) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 555 606655 5958420 = (4322835, 51884358) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 529 4322835 51884358 = (13690469, 194516226) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 503 13690469 194516226 = (30832591, 506760136) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 477 30832591 506760136 = (56418656, 1072642147) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 451 56418656 1072642147 = (82586847, 1969457694) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 425 82586847 1969457694 = (106968412, 3256166225) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 399 106968412 3256166225 = (129155051, 4934801534) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 373 129155051 4934801534 = (148930366, 6931915100) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 347 148930366 6931915100 = (166245560, 9129281024) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 321 166245560 9129281024 = (181100114, 11399031676) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 295 181100114 11399031676 = (193494028, 13613213776) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 269 193494028 13613213776 = (203427302, 15643874044) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 243 203427302 15643874044 = (210899937, 17363059445) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 217 210899937 17363059445 = (215943031, 18651190176) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 191 215943031 18651190176 = (218800145, 19453158537) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 165 218800145 19453158537 = (219963372, 19809838884) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 139 219963372 19809838884 = (220153328, 19873180561) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 113 220153328 19873180561 = (220153331, 19873181666) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 87 220153331 19873181666 = (220153331, 19873181666) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 61 220153331 19873181666 = (220153331, 19873181666) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 35 220153331 19873181666 = (220153331, 19873181666) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 26 9 220153331 19873181666 = (220153331, 19873181666) := by decide +kernel
private theorem ug_r6_23 : pluckerChunk 369 119 119 55 488 7 60 cML_ug_r6 rIL_ug_r6 3640 9 0 220153331 19873181666 = (220153331, 19873181666) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 369 119 119 55 488 7 = (220153331, 19873181666) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 119 + 488 = 26 + 581 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 581 = 26 + 555 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 555 = 26 + 529 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 529 = 26 + 503 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 503 = 26 + 477 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 477 = 26 + 451 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 451 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_22]
  exact ug_r6_23
private theorem r6 : rowCheck 2601 2750 1 ⟨271,369,119,119,55,7,19755⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 379 125 125 60 = (1278255, 280820210, 103521575) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 279 125 125 60 70 310 0 = 1178871 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 279 125 125 60 70 240 1178871 = 9086324 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 279 125 125 60 70 170 9086324 = 30888744 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 279 125 125 60 70 100 30888744 = 71106984 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 279 125 125 60 70 30 71106984 = 101622424 := by decide +kernel
private theorem rank_r7_5 : triRankChunk 279 125 125 60 30 0 101622424 = 102898384 := by decide +kernel
private theorem rank_r7 : triRankFastB 279 379 125 125 60 = 102898384 := by
  apply triRankFastB_of_chunk
  rw [show 379 + 1 = 70 + 310 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 310 = 70 + 240 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 240 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_r7_4]
  exact rank_r7_5
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2196, 2256, 2315, 2373, 2430, 2486, 2541, 2595, 2648, 2700, 2751, 2801, 2850, 2898, 2945, 2991, 3036, 3080, 3123, 3165, 3206, 3246, 3285, 3323, 3360, 3396, 3431, 3465, 3498, 3530, 3561, 3591, 3620, 3648, 3675, 3701, 3726, 3750, 3773, 3795, 3816, 3836, 3855, 3873, 3890, 3906, 3921, 3935, 3948, 3960, 3971, 3981, 3990, 3998, 4005, 4011, 4016, 4020, 4023, 4025]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988]
private theorem cMF_ug_r7 : cFastB 125 125 60 504 125 125 = 4026 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 4026 = 63 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 125 125 60 504 (nmin (379 + 1) 125) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 8 4026 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 603 0 0 = (622216, 6733348) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 577 622216 6733348 = (4437612, 57695811) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 551 4437612 57695811 = (14067209, 213907754) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 525 14067209 213907754 = (31713133, 552823814) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 499 31713133 552823814 = (58963836, 1164074077) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 473 58963836 1164074077 = (88844742, 2132785250) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 447 88844742 2132785250 = (116873693, 3527020644) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 421 116873693 3527020644 = (142578436, 5367611303) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 395 142578436 5367611303 = (165669476, 7592932215) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 369 165669476 7592932215 = (186044922, 10083377692) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 343 186044922 10083377692 = (203698792, 12698485005) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 317 203698792 12698485005 = (218631086, 15296732202) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 291 218631086 15296732202 = (230841804, 17736597331) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 265 230841804 17736597331 = (240330946, 19876558440) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 239 240330946 19876558440 = (247106162, 21577126475) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 213 247106162 21577126475 = (251326976, 22743244787) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 187 251326976 22743244787 = (253421770, 23375594081) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 161 253421770 23375594081 = (254049644, 23582031115) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 135 254049644 23582031115 = (254081970, 23593551472) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 109 254081970 23593551472 = (254081970, 23593551472) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 83 254081970 23593551472 = (254081970, 23593551472) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 57 254081970 23593551472 = (254081970, 23593551472) := by decide +kernel
private theorem ug_r7_22 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 31 254081970 23593551472 = (254081970, 23593551472) := by decide +kernel
private theorem ug_r7_23 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 26 5 254081970 23593551472 = (254081970, 23593551472) := by decide +kernel
private theorem ug_r7_24 : pluckerChunk 379 125 125 60 504 8 63 cML_ug_r7 rIL_ug_r7 4026 5 0 254081970 23593551472 = (254081970, 23593551472) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 379 125 125 60 504 8 = (254081970, 23593551472) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 125 + 504 = 26 + 603 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 603 = 26 + 577 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 577 = 26 + 551 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 551 = 26 + 525 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 525 = 26 + 499 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 499 = 26 + 473 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 473 = 26 + 447 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 447 = 26 + 421 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 421 = 26 + 395 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 395 = 26 + 369 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 369 = 26 + 343 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 343 = 26 + 317 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 317 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_21]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_22]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_23]
  exact ug_r7_24
private theorem r7 : rowCheck 2601 2750 1 ⟨279,379,125,125,60,8,409989⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 402 131 131 59 = (1478250, 343911760, 125028770) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 296 131 131 59 70 333 0 = 1178340 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 296 131 131 59 70 263 1178340 = 9179628 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 296 131 131 59 70 193 9179628 = 31506334 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 296 131 131 59 70 123 31506334 = 73960324 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 296 131 131 59 70 53 73960324 = 119804319 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 296 131 131 59 53 0 119804319 = 126546714 := by decide +kernel
private theorem rank_r8 : triRankFastB 296 402 131 131 59 = 126546714 := by
  apply triRankFastB_of_chunk
  rw [show 402 + 1 = 70 + 333 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 333 = 70 + 263 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 263 = 70 + 193 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 193 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  exact rank_r8_5
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2430, 2490, 2550, 2610, 2669, 2727, 2784, 2840, 2895, 2949, 3002, 3054, 3105, 3155, 3204, 3252, 3299, 3345, 3390, 3434, 3477, 3519, 3560, 3600, 3639, 3677, 3714, 3750, 3785, 3819, 3852, 3884, 3915, 3945, 3974, 4002, 4029, 4055, 4080, 4104, 4127, 4149, 4170, 4190, 4209, 4227, 4244, 4260, 4275, 4289, 4302, 4314, 4325, 4335, 4344, 4352, 4359, 4365, 4370, 4374, 4377, 4379]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354]
private theorem cMF_ug_r8 : cFastB 131 131 59 533 131 131 = 4380 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 4380 = 66 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 131 131 59 533 (nmin (402 + 1) 131) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 9 4380 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 638 0 0 = (660254, 7804936) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 612 660254 7804936 = (4718178, 66052833) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 586 4718178 66052833 = (14988129, 242831805) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 560 14988129 242831805 = (33865569, 623920929) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 534 33865569 623920929 = (63284606, 1308683782) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 508 63284606 1308683782 = (98211214, 2396459256) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 482 98211214 2396459256 = (131252332, 3966642067) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 456 131252332 3966642067 = (161884150, 6059685222) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 430 161884150 6059685222 = (189746693, 8634372270) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 404 189746693 8634372270 = (214671536, 11578184882) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 378 214671536 11578184882 = (236635504, 14741808878) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 352 236635504 14741808878 = (255638592, 17971279330) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 326 255638592 17971279330 = (271680800, 21112630478) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 300 271680800 21112630478 = (284762128, 24011896562) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 274 284762128 24011896562 = (294882576, 26515111822) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 248 294882576 26515111822 = (302058269, 28472937213) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 222 302058269 28472937213 = (306499862, 29797525215) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 196 306499862 29797525215 = (308689699, 30507170624) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 170 308689699 30507170624 = (309339608, 30735510930) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 144 309339608 30735510930 = (309372039, 30747812352) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 118 309372039 30747812352 = (309372039, 30747812352) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 92 309372039 30747812352 = (309372039, 30747812352) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 66 309372039 30747812352 = (309372039, 30747812352) := by decide +kernel
private theorem ug_r8_23 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 40 309372039 30747812352 = (309372039, 30747812352) := by decide +kernel
private theorem ug_r8_24 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 26 14 309372039 30747812352 = (309372039, 30747812352) := by decide +kernel
private theorem ug_r8_25 : pluckerChunk 402 131 131 59 533 9 66 cML_ug_r8 rIL_ug_r8 4380 14 0 309372039 30747812352 = (309372039, 30747812352) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 402 131 131 59 533 9 = (309372039, 30747812352) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 131 + 533 = 26 + 638 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 638 = 26 + 612 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 612 = 26 + 586 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 586 = 26 + 560 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 560 = 26 + 534 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 534 = 26 + 508 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 508 = 26 + 482 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 482 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_22]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_23]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_24]
  exact ug_r8_25
private theorem r8 : rowCheck 2601 2750 1 ⟨296,402,131,131,59,9,284887⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 386 126 126 59 = (1321920, 295373300, 107821360) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 284 126 126 59 70 317 0 = 1131664 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 284 126 126 59 70 247 1131664 = 8899183 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 284 126 126 59 70 177 8899183 = 30524591 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 284 126 126 59 70 107 30524591 = 70995581 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 284 126 126 59 70 37 70995581 = 106088263 := by decide +kernel
private theorem rank_r9_5 : triRankChunk 284 126 126 59 37 0 106088263 = 108436986 := by decide +kernel
private theorem rank_r9 : triRankFastB 284 386 126 126 59 = 108436986 := by
  apply triRankFastB_of_chunk
  rw [show 386 + 1 = 70 + 317 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 317 = 70 + 247 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 247 = 70 + 177 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 177 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_r9_4]
  exact rank_r9_5
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2369, 2427, 2484, 2540, 2595, 2649, 2702, 2754, 2805, 2855, 2904, 2952, 2999, 3045, 3090, 3134, 3177, 3219, 3260, 3300, 3339, 3377, 3414, 3450, 3485, 3519, 3552, 3584, 3615, 3645, 3674, 3702, 3729, 3755, 3780, 3804, 3827, 3849, 3870, 3890, 3909, 3927, 3944, 3960, 3975, 3989, 4002, 4014, 4025, 4035, 4044, 4052, 4059, 4065, 4070, 4074, 4077, 4079]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259, 2307, 2356, 2405, 2455, 2505, 2556, 2607, 2659, 2711, 2764, 2817, 2871, 2925, 2980, 3035, 3091, 3147, 3204, 3261, 3319, 3377, 3436, 3495, 3555, 3615, 3676, 3737, 3799, 3861, 3924, 3987, 4051]
private theorem cMF_ug_r9 : cFastB 126 126 59 512 126 126 = 4080 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 4080 = 63 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 126 126 59 512 (nmin (386 + 1) 126) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 5 4080 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 612 0 0 = (639506, 5001800) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 586 639506 5001800 = (4565142, 45654405) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 560 4565142 45654405 = (14485809, 176784837) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 534 14485809 176784837 = (32691513, 471672705) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 508 32691513 471672705 = (60908926, 1017879026) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 482 60908926 1017879026 = (92333374, 1903788269) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 456 92333374 1903788269 = (122062121, 3206758236) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 430 122062121 3206758236 = (149591384, 4973472448) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 404 149591384 4973472448 = (174548495, 7173745048) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 378 174548495 7173745048 = (196770420, 9703225175) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 352 196770420 9703225175 = (216234280, 12422915785) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 326 216234280 12422915785 = (232940060, 15189399115) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 300 232940060 15189399115 = (246887760, 17859255005) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 274 246887760 17859255005 = (258077380, 20289063295) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 248 258077380 20289063295 = (266509325, 22335508200) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 222 266509325 22335508200 = (272244704, 23872442763) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 196 272244704 23872442763 = (275568115, 24846900270) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 170 275568115 24846900270 = (276998050, 25303304442) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 144 276998050 25303304442 = (277281489, 25401500321) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 118 277281489 25401500321 = (277282415, 25401849715) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 92 277282415 25401849715 = (277282415, 25401849715) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 66 277282415 25401849715 = (277282415, 25401849715) := by decide +kernel
private theorem ug_r9_22 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 40 277282415 25401849715 = (277282415, 25401849715) := by decide +kernel
private theorem ug_r9_23 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 26 14 277282415 25401849715 = (277282415, 25401849715) := by decide +kernel
private theorem ug_r9_24 : pluckerChunk 386 126 126 59 512 5 63 cML_ug_r9 rIL_ug_r9 4080 14 0 277282415 25401849715 = (277282415, 25401849715) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 386 126 126 59 512 5 = (277282415, 25401849715) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 126 + 512 = 26 + 612 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 612 = 26 + 586 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 586 = 26 + 560 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 560 = 26 + 534 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 534 = 26 + 508 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 508 = 26 + 482 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 482 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_21]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_22]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_23]
  exact ug_r9_24
private theorem r9 : rowCheck 2601 2750 1 ⟨284,386,126,126,59,5,2386⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 83 26 26 12 = (13845, 661375, 230841) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 61 26 26 12 70 14 0 = 219677 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 61 26 26 12 14 0 219677 = 248329 := by decide +kernel
private theorem rank_r10 : triRankFastB 61 83 26 26 12 = 248329 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_ug_r10 : cFastB 26 26 12 109 26 26 = 195 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 26 26 12 109 (nmin (83 + 1) 26) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 2 195 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 109 0 0 = (120806, 586382) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 83 120806 586382 = (403828, 4675953) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 57 403828 4675953 = (559737, 10655537) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 31 559737 10655537 = (594001, 12717660) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 5 594001 12717660 = (594001, 12717660) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 5 0 594001 12717660 = (594001, 12717660) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 83 26 26 12 109 2 = (594001, 12717660) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 2601 2750 2 ⟨61,83,26,26,12,2,82⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w10_stage0 : triStatsFast 186 59 59 27 = (145530, 15608824, 5538218) := by decide +kernel
private theorem rank_w10_stage0_0 : triRankChunk 137 59 59 27 70 117 0 = 514395 := by decide +kernel
private theorem rank_w10_stage0_1 : triRankChunk 137 59 59 27 70 47 514395 = 4109350 := by decide +kernel
private theorem rank_w10_stage0_2 : triRankChunk 137 59 59 27 47 0 4109350 = 5818015 := by decide +kernel
private theorem rank_w10_stage0 : triRankFastB 137 186 59 59 27 = 5818015 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 70 + 117 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage0_0]
  rw [show 117 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage0_1]
  exact rank_w10_stage0_2
private def cML_ug_w10_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_ug_w10_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug_w10_stage0 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem root_ug_w10_stage0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_ug_w10_stage0 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_ug_w10_stage0 := by decide +kernel
private theorem rl_ug_w10_stage0 : buildRInf 44 924 200 1 = rIL_ug_w10_stage0 := by decide +kernel
private theorem ug_w10_stage0_0 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 278 0 0 = (226275, 10597635) := by decide +kernel
private theorem ug_w10_stage0_1 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 252 226275 10597635 = (1517175, 74437053) := by decide +kernel
private theorem ug_w10_stage0_2 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 226 1517175 74437053 = (3835868, 209335690) := by decide +kernel
private theorem ug_w10_stage0_3 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 200 3835868 209335690 = (5623082, 357561404) := by decide +kernel
private theorem ug_w10_stage0_4 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 174 5623082 357561404 = (6785672, 484103742) := by decide +kernel
private theorem ug_w10_stage0_5 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 148 6785672 484103742 = (7326039, 556801689) := by decide +kernel
private theorem ug_w10_stage0_6 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 122 7326039 556801689 = (7395944, 567901650) := by decide +kernel
private theorem ug_w10_stage0_7 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 96 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w10_stage0_8 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 70 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w10_stage0_9 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 44 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w10_stage0_10 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 26 18 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w10_stage0_11 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w10_stage0 rIL_ug_w10_stage0 924 18 0 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w10_stage0 : pluckerUGFast 186 59 59 27 245 44 = (7395944, 567901650) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage0 root_ug_w10_stage0 cm_ug_w10_stage0 rl_ug_w10_stage0
  rw [show 59 + 245 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage0_10]
  exact ug_w10_stage0_11
private def cML_other_w10_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_other_w10_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem cMF_other_w10_stage0 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem root_other_w10_stage0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_other_w10_stage0 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_other_w10_stage0 := by decide +kernel
private theorem rl_other_w10_stage0 : buildRInf 8 924 200 1 = rIL_other_w10_stage0 := by decide +kernel
private theorem other_w10_stage0_0 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 278 0 0 = (288519, 3124827) := by decide +kernel
private theorem other_w10_stage0_1 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 252 288519 3124827 = (1976283, 25773225) := by decide +kernel
private theorem other_w10_stage0_2 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 226 1976283 25773225 = (5181146, 90267107) := by decide +kernel
private theorem other_w10_stage0_3 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 200 5181146 90267107 = (7967613, 204864204) := by decide +kernel
private theorem other_w10_stage0_4 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 174 7967613 204864204 = (10134401, 349477322) := by decide +kernel
private theorem other_w10_stage0_5 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 148 10134401 349477322 = (11676565, 492144912) := by decide +kernel
private theorem other_w10_stage0_6 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 122 11676565 492144912 = (12594121, 600388617) := by decide +kernel
private theorem other_w10_stage0_7 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 96 12594121 600388617 = (12928791, 648084041) := by decide +kernel
private theorem other_w10_stage0_8 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 70 12928791 648084041 = (12954411, 652319856) := by decide +kernel
private theorem other_w10_stage0_9 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 44 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem other_w10_stage0_10 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 26 18 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem other_w10_stage0_11 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w10_stage0 rIL_other_w10_stage0 924 18 0 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem other_w10_stage0 : pluckerUGFast 186 59 59 27 245 8 = (12954411, 652319856) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage0 root_other_w10_stage0 cm_other_w10_stage0 rl_other_w10_stage0
  rw [show 59 + 245 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage0_10]
  exact other_w10_stage0_11
theorem w10_stage0 : skewCheck 2601 2750 25000 8 ⟨137,186,59,59,27,44,133⟩ = true :=
  skewCheck_of_vals stats_w10_stage0 rank_w10_stage0 other_w10_stage0 ug_w10_stage0 (by decide +kernel)

private theorem stats_w10_stage1 : triStatsFast 176 55 55 25 = (120497, 12205661, 4272775) := by decide +kernel
private theorem rank_w10_stage1_0 : triRankChunk 129 55 55 25 70 107 0 = 456579 := by decide +kernel
private theorem rank_w10_stage1_1 : triRankChunk 129 55 55 25 70 37 456579 = 3620213 := by decide +kernel
private theorem rank_w10_stage1_2 : triRankChunk 129 55 55 25 37 0 3620213 = 4519800 := by decide +kernel
private theorem rank_w10_stage1 : triRankFastB 129 176 55 55 25 = 4519800 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage1_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage1_1]
  exact rank_w10_stage1_2
private def cML_ug_w10_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_ug_w10_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_ug_w10_stage1 : cFastB 55 55 25 231 55 55 = 806 := by decide +kernel
private theorem root_ug_w10_stage1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_ug_w10_stage1 : buildCMid 55 55 25 231 (nmin (176 + 1) 55) 0 = cML_ug_w10_stage1 := by decide +kernel
private theorem rl_ug_w10_stage1 : buildRInf 33 806 200 1 = rIL_ug_w10_stage1 := by decide +kernel
private theorem ug_w10_stage1_0 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 260 0 0 = (228004, 8170532) := by decide +kernel
private theorem ug_w10_stage1_1 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 234 228004 8170532 = (1529928, 58232355) := by decide +kernel
private theorem ug_w10_stage1_2 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 208 1529928 58232355 = (3604178, 161371019) := by decide +kernel
private theorem ug_w10_stage1_3 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 182 3604178 161371019 = (5151776, 278067456) := by decide +kernel
private theorem ug_w10_stage1_4 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 156 5151776 278067456 = (6154518, 379616761) := by decide +kernel
private theorem ug_w10_stage1_5 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 130 6154518 379616761 = (6614189, 437911543) := by decide +kernel
private theorem ug_w10_stage1_6 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 104 6614189 437911543 = (6667984, 446015066) := by decide +kernel
private theorem ug_w10_stage1_7 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 78 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w10_stage1_8 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 52 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w10_stage1_9 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 26 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w10_stage1_10 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w10_stage1 rIL_ug_w10_stage1 806 26 0 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w10_stage1 : pluckerUGFast 176 55 55 25 231 33 = (6667984, 446015066) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage1 root_ug_w10_stage1 cm_ug_w10_stage1 rl_ug_w10_stage1
  rw [show 55 + 231 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_0]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_1]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_2]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_3]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_4]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_5]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_6]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_7]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_8]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage1_9]
  exact ug_w10_stage1_10
private def cML_other_w10_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_other_w10_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794]
private theorem cMF_other_w10_stage1 : cFastB 55 55 25 231 55 55 = 806 := by decide +kernel
private theorem root_other_w10_stage1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_other_w10_stage1 : buildCMid 55 55 25 231 (nmin (176 + 1) 55) 0 = cML_other_w10_stage1 := by decide +kernel
private theorem rl_other_w10_stage1 : buildRInf 11 806 200 1 = rIL_other_w10_stage1 := by decide +kernel
private theorem other_w10_stage1_0 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 260 0 0 = (266042, 3679892) := by decide +kernel
private theorem other_w10_stage1_1 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 234 266042 3679892 = (1810494, 29054481) := by decide +kernel
private theorem other_w10_stage1_2 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 208 1810494 29054481 = (4379745, 95801450) := by decide +kernel
private theorem other_w10_stage1_3 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 182 4379745 95801450 = (6452840, 199826379) := by decide +kernel
private theorem other_w10_stage1_4 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 156 6452840 199826379 = (7981146, 316027776) := by decide +kernel
private theorem other_w10_stage1_5 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 130 7981146 316027776 = (8964596, 416078857) := by decide +kernel
private theorem other_w10_stage1_6 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 104 8964596 416078857 = (9408375, 472349731) := by decide +kernel
private theorem other_w10_stage1_7 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 78 9408375 472349731 = (9469591, 481530572) := by decide +kernel
private theorem other_w10_stage1_8 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 52 9469591 481530572 = (9469591, 481530572) := by decide +kernel
private theorem other_w10_stage1_9 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 26 9469591 481530572 = (9469591, 481530572) := by decide +kernel
private theorem other_w10_stage1_10 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w10_stage1 rIL_other_w10_stage1 806 26 0 9469591 481530572 = (9469591, 481530572) := by decide +kernel
private theorem other_w10_stage1 : pluckerUGFast 176 55 55 25 231 11 = (9469591, 481530572) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage1 root_other_w10_stage1 cm_other_w10_stage1 rl_other_w10_stage1
  rw [show 55 + 231 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_0]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_1]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_2]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_3]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_4]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_5]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_6]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_7]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_8]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage1_9]
  exact other_w10_stage1_10
theorem w10_stage1 : skewCheck 2601 2750 25000 11 ⟨129,176,55,55,25,33,133⟩ = true :=
  skewCheck_of_vals stats_w10_stage1 rank_w10_stage1 other_w10_stage1 ug_w10_stage1 (by decide +kernel)

private theorem stats_w10_stage2 : triStatsFast 165 52 52 25 = (101920, 9689134, 3425968) := by decide +kernel
private theorem rank_w10_stage2_0 : triRankChunk 121 52 52 25 70 96 0 = 448184 := by decide +kernel
private theorem rank_w10_stage2_1 : triRankChunk 121 52 52 25 70 26 448184 = 3249609 := by decide +kernel
private theorem rank_w10_stage2_2 : triRankChunk 121 52 52 25 26 0 3249609 = 3584580 := by decide +kernel
private theorem rank_w10_stage2 : triRankFastB 121 165 52 52 25 = 3584580 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage2_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage2_1]
  exact rank_w10_stage2_2
private def cML_ug_w10_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_ug_w10_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718]
private theorem cMF_ug_w10_stage2 : cFastB 52 52 25 217 52 52 = 728 := by decide +kernel
private theorem root_ug_w10_stage2 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem cm_ug_w10_stage2 : buildCMid 52 52 25 217 (nmin (165 + 1) 52) 0 = cML_ug_w10_stage2 := by decide +kernel
private theorem rl_ug_w10_stage2 : buildRInf 28 728 200 1 = rIL_ug_w10_stage2 := by decide +kernel
private theorem ug_w10_stage2_0 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 243 0 0 = (217630, 6710850) := by decide +kernel
private theorem ug_w10_stage2_1 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 217 217630 6710850 = (1453410, 48059943) := by decide +kernel
private theorem ug_w10_stage2_2 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 191 1453410 48059943 = (3209700, 130537124) := by decide +kernel
private theorem ug_w10_stage2_3 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 165 3209700 130537124 = (4473508, 222657594) := by decide +kernel
private theorem ug_w10_stage2_4 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 139 4473508 222657594 = (5245188, 298802832) := by decide +kernel
private theorem ug_w10_stage2_5 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 113 5245188 298802832 = (5532885, 334418180) := by decide +kernel
private theorem ug_w10_stage2_6 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 87 5532885 334418180 = (5545499, 336281174) := by decide +kernel
private theorem ug_w10_stage2_7 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 61 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w10_stage2_8 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 35 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w10_stage2_9 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 26 9 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w10_stage2_10 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w10_stage2 rIL_ug_w10_stage2 728 9 0 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w10_stage2 : pluckerUGFast 165 52 52 25 217 28 = (5545499, 336281174) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage2 root_ug_w10_stage2 cm_ug_w10_stage2 rl_ug_w10_stage2
  rw [show 52 + 217 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_0]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_1]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_2]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_3]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_4]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_5]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_6]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_7]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_8]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage2_9]
  exact ug_w10_stage2_10
private def cML_other_w10_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_other_w10_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719]
private theorem cMF_other_w10_stage2 : cFastB 52 52 25 217 52 52 = 728 := by decide +kernel
private theorem root_other_w10_stage2 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem cm_other_w10_stage2 : buildCMid 52 52 25 217 (nmin (165 + 1) 52) 0 = cML_other_w10_stage2 := by decide +kernel
private theorem rl_other_w10_stage2 : buildRInf 13 728 200 1 = rIL_other_w10_stage2 := by decide +kernel
private theorem other_w10_stage2_0 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 243 0 0 = (243565, 3856530) := by decide +kernel
private theorem other_w10_stage2_1 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 217 243565 3856530 = (1644705, 29696298) := by decide +kernel
private theorem other_w10_stage2_2 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 191 1644705 29696298 = (3710943, 92930574) := by decide +kernel
private theorem other_w10_stage2_3 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 165 3710943 92930574 = (5292913, 181521908) := by decide +kernel
private theorem other_w10_stage2_4 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 139 5292913 181521908 = (6382755, 270682434) := by decide +kernel
private theorem other_w10_stage2_5 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 113 6382755 270682434 = (6980485, 334823164) := by decide +kernel
private theorem other_w10_stage2_6 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 87 6980485 334823164 = (7133620, 354950890) := by decide +kernel
private theorem other_w10_stage2_7 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 61 7133620 354950890 = (7134883, 355147870) := by decide +kernel
private theorem other_w10_stage2_8 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 35 7134883 355147870 = (7134883, 355147870) := by decide +kernel
private theorem other_w10_stage2_9 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 26 9 7134883 355147870 = (7134883, 355147870) := by decide +kernel
private theorem other_w10_stage2_10 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w10_stage2 rIL_other_w10_stage2 728 9 0 7134883 355147870 = (7134883, 355147870) := by decide +kernel
private theorem other_w10_stage2 : pluckerUGFast 165 52 52 25 217 13 = (7134883, 355147870) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage2 root_other_w10_stage2 cm_other_w10_stage2 rl_other_w10_stage2
  rw [show 52 + 217 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_0]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_1]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_2]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_3]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_4]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_5]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_6]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_7]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_8]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage2_9]
  exact other_w10_stage2_10
theorem w10_stage2 : skewCheck 2601 2750 25000 13 ⟨121,165,52,52,25,28,140⟩ = true :=
  skewCheck_of_vals stats_w10_stage2 rank_w10_stage2 other_w10_stage2 ug_w10_stage2 (by decide +kernel)

private theorem stats_w10_stage3 : triStatsFast 156 49 49 24 = (86125, 7737600, 2728700) := by decide +kernel
private theorem rank_w10_stage3_0 : triRankChunk 115 49 49 24 70 87 0 = 436106 := by decide +kernel
private theorem rank_w10_stage3_1 : triRankChunk 115 49 49 24 70 17 436106 = 2802338 := by decide +kernel
private theorem rank_w10_stage3_2 : triRankChunk 115 49 49 24 17 0 2802338 = 2902145 := by decide +kernel
private theorem rank_w10_stage3 : triRankFastB 115 156 49 49 24 = 2902145 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage3_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage3_1]
  exact rank_w10_stage3_2
private def cML_ug_w10_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 374, 397, 419, 440, 460, 479, 497, 514, 530, 545, 559, 572, 584, 595, 605, 614, 622, 629, 635, 640, 644, 647, 649]
private def rIL_ug_w10_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616]
private theorem cMF_ug_w10_stage3 : cFastB 49 49 24 205 49 49 = 650 := by decide +kernel
private theorem root_ug_w10_stage3 : Nat.sqrt 650 = 25 := by decide +kernel
private theorem cm_ug_w10_stage3 : buildCMid 49 49 24 205 (nmin (156 + 1) 49) 0 = cML_ug_w10_stage3 := by decide +kernel
private theorem rl_ug_w10_stage3 : buildRInf 23 650 200 1 = rIL_ug_w10_stage3 := by decide +kernel
private theorem ug_w10_stage3_0 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 228 0 0 = (210714, 5444172) := by decide +kernel
private theorem ug_w10_stage3_1 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 202 210714 5444172 = (1393571, 39288533) := by decide +kernel
private theorem ug_w10_stage3_2 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 176 1393571 39288533 = (2875372, 105246227) := by decide +kernel
private theorem ug_w10_stage3_3 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 150 2875372 105246227 = (3917712, 178614132) := by decide +kernel
private theorem ug_w10_stage3_4 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 124 3917712 178614132 = (4520652, 236538816) := by decide +kernel
private theorem ug_w10_stage3_5 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 98 4520652 236538816 = (4701682, 258371240) := by decide +kernel
private theorem ug_w10_stage3_6 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 72 4701682 258371240 = (4703702, 258665219) := by decide +kernel
private theorem ug_w10_stage3_7 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 46 4703702 258665219 = (4703702, 258665219) := by decide +kernel
private theorem ug_w10_stage3_8 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 26 20 4703702 258665219 = (4703702, 258665219) := by decide +kernel
private theorem ug_w10_stage3_9 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w10_stage3 rIL_ug_w10_stage3 650 20 0 4703702 258665219 = (4703702, 258665219) := by decide +kernel
private theorem ug_w10_stage3 : pluckerUGFast 156 49 49 24 205 23 = (4703702, 258665219) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage3 root_ug_w10_stage3 cm_ug_w10_stage3 rl_ug_w10_stage3
  rw [show 49 + 205 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage3_8]
  exact ug_w10_stage3_9
private def cML_other_w10_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 374, 397, 419, 440, 460, 479, 497, 514, 530, 545, 559, 572, 584, 595, 605, 614, 622, 629, 635, 640, 644, 647, 649]
private def rIL_other_w10_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646]
private theorem cMF_other_w10_stage3 : cFastB 49 49 24 205 49 49 = 650 := by decide +kernel
private theorem root_other_w10_stage3 : Nat.sqrt 650 = 25 := by decide +kernel
private theorem cm_other_w10_stage3 : buildCMid 49 49 24 205 (nmin (156 + 1) 49) 0 = cML_other_w10_stage3 := by decide +kernel
private theorem rl_other_w10_stage3 : buildRInf 14 650 200 1 = rIL_other_w10_stage3 := by decide +kernel
private theorem other_w10_stage3_0 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 228 0 0 = (226275, 3809385) := by decide +kernel
private theorem other_w10_stage3_1 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 202 226275 3809385 = (1507974, 28894792) := by decide +kernel
private theorem other_w10_stage3_2 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 176 1507974 28894792 = (3158742, 85847318) := by decide +kernel
private theorem other_w10_stage3_3 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 150 3158742 85847318 = (4372006, 158922671) := by decide +kernel
private theorem other_w10_stage3_4 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 124 4372006 158922671 = (5145870, 225442852) := by decide +kernel
private theorem other_w10_stage3_5 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 98 5145870 225442852 = (5482735, 262841228) := by decide +kernel
private theorem other_w10_stage3_6 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 72 5482735 262841228 = (5516150, 267313453) := by decide +kernel
private theorem other_w10_stage3_7 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 46 5516150 267313453 = (5516150, 267313453) := by decide +kernel
private theorem other_w10_stage3_8 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 26 20 5516150 267313453 = (5516150, 267313453) := by decide +kernel
private theorem other_w10_stage3_9 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w10_stage3 rIL_other_w10_stage3 650 20 0 5516150 267313453 = (5516150, 267313453) := by decide +kernel
private theorem other_w10_stage3 : pluckerUGFast 156 49 49 24 205 14 = (5516150, 267313453) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage3 root_other_w10_stage3 cm_other_w10_stage3 rl_other_w10_stage3
  rw [show 49 + 205 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage3_8]
  exact other_w10_stage3_9
theorem w10_stage3 : skewCheck 2601 2750 25000 14 ⟨115,156,49,49,24,23,138⟩ = true :=
  skewCheck_of_vals stats_w10_stage3 rank_w10_stage3 other_w10_stage3 ug_w10_stage3 (by decide +kernel)

private theorem stats_w10_stage4 : triStatsFast 153 46 46 21 = (74932, 6566417, 2223023) := by decide +kernel
private theorem rank_w10_stage4_0 : triRankChunk 112 46 46 21 70 84 0 = 367198 := by decide +kernel
private theorem rank_w10_stage4_1 : triRankChunk 112 46 46 21 70 14 367198 = 2398139 := by decide +kernel
private theorem rank_w10_stage4_2 : triRankChunk 112 46 46 21 14 0 2398139 = 2455399 := by decide +kernel
private theorem rank_w10_stage4 : triRankFastB 112 153 46 46 21 = 2455399 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage4_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage4_1]
  exact rank_w10_stage4_2
private def cML_ug_w10_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_ug_w10_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567]
private theorem cMF_ug_w10_stage4 : cFastB 46 46 21 199 46 46 = 572 := by decide +kernel
private theorem root_ug_w10_stage4 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem cm_ug_w10_stage4 : buildCMid 46 46 21 199 (nmin (153 + 1) 46) 0 = cML_ug_w10_stage4 := by decide +kernel
private theorem rl_ug_w10_stage4 : buildRInf 21 572 200 1 = rIL_ug_w10_stage4 := by decide +kernel
private theorem ug_w10_stage4_0 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 219 0 0 = (208985, 4981570) := by decide +kernel
private theorem ug_w10_stage4_1 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 193 208985 4981570 = (1345010, 35815354) := by decide +kernel
private theorem ug_w10_stage4_2 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 167 1345010 35815354 = (2616232, 93240688) := by decide +kernel
private theorem ug_w10_stage4_3 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 141 2616232 93240688 = (3500778, 156062148) := by decide +kernel
private theorem ug_w10_stage4_4 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 115 3500778 156062148 = (3998652, 204172490) := by decide +kernel
private theorem ug_w10_stage4_5 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 89 3998652 204172490 = (4130589, 220095911) := by decide +kernel
private theorem ug_w10_stage4_6 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 63 4130589 220095911 = (4130988, 220154368) := by decide +kernel
private theorem ug_w10_stage4_7 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 37 4130988 220154368 = (4130988, 220154368) := by decide +kernel
private theorem ug_w10_stage4_8 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 26 11 4130988 220154368 = (4130988, 220154368) := by decide +kernel
private theorem ug_w10_stage4_9 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w10_stage4 rIL_ug_w10_stage4 572 11 0 4130988 220154368 = (4130988, 220154368) := by decide +kernel
private theorem ug_w10_stage4 : pluckerUGFast 153 46 46 21 199 21 = (4130988, 220154368) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage4 root_ug_w10_stage4 cm_ug_w10_stage4 rl_ug_w10_stage4
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage4_8]
  exact ug_w10_stage4_9
private def cML_other_w10_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_other_w10_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem cMF_other_w10_stage4 : cFastB 46 46 21 199 46 46 = 572 := by decide +kernel
private theorem root_other_w10_stage4 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem cm_other_w10_stage4 : buildCMid 46 46 21 199 (nmin (153 + 1) 46) 0 = cML_other_w10_stage4 := by decide +kernel
private theorem rl_other_w10_stage4 : buildRInf 15 572 200 1 = rIL_other_w10_stage4 := by decide +kernel
private theorem other_w10_stage4_0 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 219 0 0 = (219359, 3912460) := by decide +kernel
private theorem other_w10_stage4_1 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 193 219359 3912460 = (1419926, 29200608) := by decide +kernel
private theorem other_w10_stage4_2 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 167 1419926 29200608 = (2789070, 82014547) := by decide +kernel
private theorem other_w10_stage4_3 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 141 2789070 82014547 = (3771740, 145310143) := by decide +kernel
private theorem other_w10_stage4_4 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 115 3771740 145310143 = (4367738, 198997075) := by decide +kernel
private theorem other_w10_stage4_5 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 89 4367738 198997075 = (4583624, 223766292) := by decide +kernel
private theorem other_w10_stage4_6 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 63 4583624 223766292 = (4592065, 224928428) := by decide +kernel
private theorem other_w10_stage4_7 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 37 4592065 224928428 = (4592065, 224928428) := by decide +kernel
private theorem other_w10_stage4_8 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 26 11 4592065 224928428 = (4592065, 224928428) := by decide +kernel
private theorem other_w10_stage4_9 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w10_stage4 rIL_other_w10_stage4 572 11 0 4592065 224928428 = (4592065, 224928428) := by decide +kernel
private theorem other_w10_stage4 : pluckerUGFast 153 46 46 21 199 15 = (4592065, 224928428) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage4 root_other_w10_stage4 cm_other_w10_stage4 rl_other_w10_stage4
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage4_8]
  exact other_w10_stage4_9
theorem w10_stage4 : skewCheck 2601 2750 25000 15 ⟨112,153,46,46,21,21,146⟩ = true :=
  skewCheck_of_vals stats_w10_stage4 rank_w10_stage4 other_w10_stage4 ug_w10_stage4 (by decide +kernel)

private theorem stats_w10_stage5 : triStatsFast 167 50 50 20 = (93093, 8898953, 2962085) := by decide +kernel
private theorem rank_w10_stage5_0 : triRankChunk 122 50 50 20 70 98 0 = 370890 := by decide +kernel
private theorem rank_w10_stage5_1 : triRankChunk 122 50 50 20 70 28 370890 = 2910628 := by decide +kernel
private theorem rank_w10_stage5_2 : triRankChunk 122 50 50 20 28 0 2910628 = 3315627 := by decide +kernel
private theorem rank_w10_stage5 : triRankFastB 122 167 50 50 20 = 3315627 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 70 + 98 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage5_0]
  rw [show 98 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage5_1]
  exact rank_w10_stage5_2
private def cML_ug_w10_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_ug_w10_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem cMF_ug_w10_stage5 : cFastB 50 50 20 217 50 50 = 651 := by decide +kernel
private theorem root_ug_w10_stage5 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_ug_w10_stage5 : buildCMid 50 50 20 217 (nmin (167 + 1) 50) 0 = cML_ug_w10_stage5 := by decide +kernel
private theorem rl_ug_w10_stage5 : buildRInf 20 651 200 1 = rIL_ug_w10_stage5 := by decide +kernel
private theorem ug_w10_stage5_0 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 241 0 0 = (234920, 5364260) := by decide +kernel
private theorem ug_w10_stage5_1 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 215 234920 5364260 = (1562117, 39367023) := by decide +kernel
private theorem ug_w10_stage5_2 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 189 1562117 39367023 = (3285998, 109906078) := by decide +kernel
private theorem ug_w10_stage5_3 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 163 3285998 109906078 = (4569917, 195709614) := by decide +kernel
private theorem ug_w10_stage5_4 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 137 4569917 195709614 = (5413760, 273904094) := by decide +kernel
private theorem ug_w10_stage5_5 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 111 5413760 273904094 = (5817937, 321653128) := by decide +kernel
private theorem ug_w10_stage5_6 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 85 5817937 321653128 = (5872673, 329403175) := by decide +kernel
private theorem ug_w10_stage5_7 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 59 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w10_stage5_8 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 33 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w10_stage5_9 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 26 7 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w10_stage5_10 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w10_stage5 rIL_ug_w10_stage5 651 7 0 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w10_stage5 : pluckerUGFast 167 50 50 20 217 20 = (5872673, 329403175) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage5 root_ug_w10_stage5 cm_ug_w10_stage5 rl_ug_w10_stage5
  rw [show 50 + 217 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_0]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_1]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_2]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_3]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_4]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_5]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_6]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_7]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_8]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage5_9]
  exact ug_w10_stage5_10
private def cML_other_w10_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_other_w10_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem cMF_other_w10_stage5 : cFastB 50 50 20 217 50 50 = 651 := by decide +kernel
private theorem root_other_w10_stage5 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_other_w10_stage5 : buildCMid 50 50 20 217 (nmin (167 + 1) 50) 0 = cML_other_w10_stage5 := by decide +kernel
private theorem rl_other_w10_stage5 : buildRInf 20 651 200 1 = rIL_other_w10_stage5 := by decide +kernel
private theorem other_w10_stage5_0 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 241 0 0 = (234920, 5364260) := by decide +kernel
private theorem other_w10_stage5_1 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 215 234920 5364260 = (1562117, 39367023) := by decide +kernel
private theorem other_w10_stage5_2 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 189 1562117 39367023 = (3285998, 109906078) := by decide +kernel
private theorem other_w10_stage5_3 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 163 3285998 109906078 = (4569917, 195709614) := by decide +kernel
private theorem other_w10_stage5_4 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 137 4569917 195709614 = (5413760, 273904094) := by decide +kernel
private theorem other_w10_stage5_5 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 111 5413760 273904094 = (5817937, 321653128) := by decide +kernel
private theorem other_w10_stage5_6 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 85 5817937 321653128 = (5872673, 329403175) := by decide +kernel
private theorem other_w10_stage5_7 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 59 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w10_stage5_8 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 33 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w10_stage5_9 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 26 7 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w10_stage5_10 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w10_stage5 rIL_other_w10_stage5 651 7 0 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w10_stage5 : pluckerUGFast 167 50 50 20 217 20 = (5872673, 329403175) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage5 root_other_w10_stage5 cm_other_w10_stage5 rl_other_w10_stage5
  rw [show 50 + 217 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_0]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_1]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_2]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_3]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_4]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_5]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_6]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_7]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_8]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage5_9]
  exact other_w10_stage5_10
theorem w10_stage5 : skewCheck 2601 2750 25000 20 ⟨122,167,50,50,20,20,160⟩ = true :=
  skewCheck_of_vals stats_w10_stage5 rank_w10_stage5 other_w10_stage5 ug_w10_stage5 (by decide +kernel)

private theorem stats_w10_stage6 : triStatsFast 156 46 46 19 = (75040, 6688500, 2205420) := by decide +kernel
private theorem rank_w10_stage6_0 : triRankChunk 114 46 46 19 70 87 0 = 343515 := by decide +kernel
private theorem rank_w10_stage6_1 : triRankChunk 114 46 46 19 70 17 343515 = 2407152 := by decide +kernel
private theorem rank_w10_stage6_2 : triRankChunk 114 46 46 19 17 0 2407152 = 2505990 := by decide +kernel
private theorem rank_w10_stage6 : triRankFastB 114 156 46 46 19 = 2505990 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage6_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage6_1]
  exact rank_w10_stage6_2
private def cML_ug_w10_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_ug_w10_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem cMF_ug_w10_stage6 : cFastB 46 46 19 202 46 46 = 560 := by decide +kernel
private theorem root_ug_w10_stage6 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_ug_w10_stage6 : buildCMid 46 46 19 202 (nmin (156 + 1) 46) 0 = cML_ug_w10_stage6 := by decide +kernel
private theorem rl_ug_w10_stage6 : buildRInf 18 560 200 1 = rIL_ug_w10_stage6 := by decide +kernel
private theorem ug_w10_stage6_0 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 222 0 0 = (219359, 4570537) := by decide +kernel
private theorem ug_w10_stage6_1 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 196 219359 4570537 = (1407127, 33313782) := by decide +kernel
private theorem ug_w10_stage6_2 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 170 1407127 33313782 = (2738732, 89534115) := by decide +kernel
private theorem ug_w10_stage6_3 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 144 2738732 89534115 = (3691788, 154427983) := by decide +kernel
private theorem ug_w10_stage6_4 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 118 3691788 154427983 = (4266284, 208311163) := by decide +kernel
private theorem ug_w10_stage6_5 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 92 4266284 208311163 = (4468781, 232310061) := by decide +kernel
private theorem ug_w10_stage6_6 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 66 4468781 232310061 = (4474866, 233173793) := by decide +kernel
private theorem ug_w10_stage6_7 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 40 4474866 233173793 = (4474866, 233173793) := by decide +kernel
private theorem ug_w10_stage6_8 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 26 14 4474866 233173793 = (4474866, 233173793) := by decide +kernel
private theorem ug_w10_stage6_9 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w10_stage6 rIL_ug_w10_stage6 560 14 0 4474866 233173793 = (4474866, 233173793) := by decide +kernel
private theorem ug_w10_stage6 : pluckerUGFast 156 46 46 19 202 18 = (4474866, 233173793) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage6 root_ug_w10_stage6 cm_ug_w10_stage6 rl_ug_w10_stage6
  rw [show 46 + 202 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_0]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_1]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_2]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_3]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_4]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_5]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_6]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_7]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage6_8]
  exact ug_w10_stage6_9
private def cML_other_w10_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_other_w10_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem cMF_other_w10_stage6 : cFastB 46 46 19 202 46 46 = 560 := by decide +kernel
private theorem root_other_w10_stage6 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_other_w10_stage6 : buildCMid 46 46 19 202 (nmin (156 + 1) 46) 0 = cML_other_w10_stage6 := by decide +kernel
private theorem rl_other_w10_stage6 : buildRInf 19 560 200 1 = rIL_other_w10_stage6 := by decide +kernel
private theorem other_w10_stage6_0 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 222 0 0 = (217630, 4752180) := by decide +kernel
private theorem other_w10_stage6_1 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 196 217630 4752180 = (1394762, 34428606) := by decide +kernel
private theorem other_w10_stage6_2 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 170 1394762 34428606 = (2710647, 91408154) := by decide +kernel
private theorem other_w10_stage6_3 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 144 2710647 91408154 = (3647973, 156244094) := by decide +kernel
private theorem other_w10_stage6_4 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 118 3647973 156244094 = (4206739, 209251386) := by decide +kernel
private theorem other_w10_stage6_5 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 92 4206739 209251386 = (4395090, 231760640) := by decide +kernel
private theorem other_w10_stage6_6 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 66 4395090 231760640 = (4399330, 232368031) := by decide +kernel
private theorem other_w10_stage6_7 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 40 4399330 232368031 = (4399330, 232368031) := by decide +kernel
private theorem other_w10_stage6_8 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 26 14 4399330 232368031 = (4399330, 232368031) := by decide +kernel
private theorem other_w10_stage6_9 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w10_stage6 rIL_other_w10_stage6 560 14 0 4399330 232368031 = (4399330, 232368031) := by decide +kernel
private theorem other_w10_stage6 : pluckerUGFast 156 46 46 19 202 19 = (4399330, 232368031) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage6 root_other_w10_stage6 cm_other_w10_stage6 rl_other_w10_stage6
  rw [show 46 + 202 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_0]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_1]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_2]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_3]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_4]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_5]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_6]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_7]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage6_8]
  exact other_w10_stage6_9
theorem w10_stage6 : skewCheck 2601 2750 25000 19 ⟨114,156,46,46,19,18,161⟩ = true :=
  skewCheck_of_vals stats_w10_stage6 rank_w10_stage6 other_w10_stage6 ug_w10_stage6 (by decide +kernel)

private theorem stats_w10_stage7 : triStatsFast 142 43 43 17 = (59049, 4805973, 1611171) := by decide +kernel
private theorem rank_w10_stage7_0 : triRankChunk 104 43 43 17 70 73 0 = 343163 := by decide +kernel
private theorem rank_w10_stage7_1 : triRankChunk 104 43 43 17 70 3 343163 = 1796776 := by decide +kernel
private theorem rank_w10_stage7_2 : triRankChunk 104 43 43 17 3 0 1796776 = 1797801 := by decide +kernel
private theorem rank_w10_stage7 : triRankFastB 104 142 43 43 17 = 1797801 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage7_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage7_1]
  exact rank_w10_stage7_2
private def cML_ug_w10_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_ug_w10_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481]
private theorem cMF_ug_w10_stage7 : cFastB 43 43 17 185 43 43 = 486 := by decide +kernel
private theorem root_ug_w10_stage7 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem cm_ug_w10_stage7 : buildCMid 43 43 17 185 (nmin (142 + 1) 43) 0 = cML_ug_w10_stage7 := by decide +kernel
private theorem rl_ug_w10_stage7 : buildRInf 15 486 200 1 = rIL_ug_w10_stage7 := by decide +kernel
private theorem ug_w10_stage7_0 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 202 0 0 = (200340, 3573660) := by decide +kernel
private theorem ug_w10_stage7_1 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 176 200340 3573660 = (1210583, 25792379) := by decide +kernel
private theorem ug_w10_stage7_2 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 150 1210583 25792379 = (2213710, 67616167) := by decide +kernel
private theorem ug_w10_stage7_3 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 124 2213710 67616167 = (2888306, 113143402) := by decide +kernel
private theorem ug_w10_stage7_4 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 98 2888306 113143402 = (3234371, 145290852) := by decide +kernel
private theorem ug_w10_stage7_5 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 72 3234371 145290852 = (3294706, 152283177) := by decide +kernel
private theorem ug_w10_stage7_6 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 46 3294706 152283177 = (3294706, 152283177) := by decide +kernel
private theorem ug_w10_stage7_7 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 26 20 3294706 152283177 = (3294706, 152283177) := by decide +kernel
private theorem ug_w10_stage7_8 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w10_stage7 rIL_ug_w10_stage7 486 20 0 3294706 152283177 = (3294706, 152283177) := by decide +kernel
private theorem ug_w10_stage7 : pluckerUGFast 142 43 43 17 185 15 = (3294706, 152283177) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage7 root_ug_w10_stage7 cm_ug_w10_stage7 rl_ug_w10_stage7
  rw [show 43 + 185 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_0]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_1]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_2]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_3]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_4]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_5]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_6]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage7_7]
  exact ug_w10_stage7_8
private def cML_other_w10_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_other_w10_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471]
private theorem cMF_other_w10_stage7 : cFastB 43 43 17 185 43 43 = 486 := by decide +kernel
private theorem root_other_w10_stage7 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem cm_other_w10_stage7 : buildCMid 43 43 17 185 (nmin (142 + 1) 43) 0 = cML_other_w10_stage7 := by decide +kernel
private theorem rl_other_w10_stage7 : buildRInf 17 486 200 1 = rIL_other_w10_stage7 := by decide +kernel
private theorem other_w10_stage7_0 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 202 0 0 = (196882, 3905824) := by decide +kernel
private theorem other_w10_stage7_1 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 176 196882 3905824 = (1186745, 27705865) := by decide +kernel
private theorem other_w10_stage7_2 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 150 1186745 27705865 = (2161875, 70528112) := by decide +kernel
private theorem other_w10_stage7_3 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 124 2161875 70528112 = (2808469, 115598059) := by decide +kernel
private theorem other_w10_stage7_4 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 98 2808469 115598059 = (3126566, 145835208) := by decide +kernel
private theorem other_w10_stage7_5 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 72 3126566 145835208 = (3171930, 151180739) := by decide +kernel
private theorem other_w10_stage7_6 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 46 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem other_w10_stage7_7 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 26 20 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem other_w10_stage7_8 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w10_stage7 rIL_other_w10_stage7 486 20 0 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem other_w10_stage7 : pluckerUGFast 142 43 43 17 185 17 = (3171930, 151180739) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage7 root_other_w10_stage7 cm_other_w10_stage7 rl_other_w10_stage7
  rw [show 43 + 185 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_0]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_1]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_2]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_3]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_4]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_5]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_6]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage7_7]
  exact other_w10_stage7_8
theorem w10_stage7 : skewCheck 2601 2750 25000 17 ⟨104,142,43,43,17,15,148⟩ = true :=
  skewCheck_of_vals stats_w10_stage7 rank_w10_stage7 other_w10_stage7 ug_w10_stage7 (by decide +kernel)

private theorem stats_w10_stage8 : triStatsFast 142 44 44 19 = (62920, 5136170, 1774510) := by decide +kernel
private theorem rank_w10_stage8_0 : triRankChunk 104 44 44 19 70 73 0 = 371646 := by decide +kernel
private theorem rank_w10_stage8_1 : triRankChunk 104 44 44 19 70 3 371646 = 1906126 := by decide +kernel
private theorem rank_w10_stage8_2 : triRankChunk 104 44 44 19 3 0 1906126 = 1907151 := by decide +kernel
private theorem rank_w10_stage8 : triRankFastB 104 142 44 44 19 = 1907151 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage8_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, rank_w10_stage8_1]
  exact rank_w10_stage8_2
private def cML_ug_w10_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517, 519]
private def rIL_ug_w10_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem cMF_ug_w10_stage8 : cFastB 44 44 19 186 44 44 = 520 := by decide +kernel
private theorem root_ug_w10_stage8 : Nat.sqrt 520 = 22 := by decide +kernel
private theorem cm_ug_w10_stage8 : buildCMid 44 44 19 186 (nmin (142 + 1) 44) 0 = cML_ug_w10_stage8 := by decide +kernel
private theorem rl_ug_w10_stage8 : buildRInf 13 520 200 1 = rIL_ug_w10_stage8 := by decide +kernel
private theorem ug_w10_stage8_0 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 204 0 0 = (203798, 3227664) := by decide +kernel
private theorem ug_w10_stage8_1 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 178 203798 3227664 = (1270309, 24056340) := by decide +kernel
private theorem ug_w10_stage8_2 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 152 1270309 24056340 = (2385021, 66540566) := by decide +kernel
private theorem ug_w10_stage8_3 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 126 2385021 66540566 = (3148381, 115312536) := by decide +kernel
private theorem ug_w10_stage8_4 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 100 3148381 115312536 = (3560221, 152105730) := by decide +kernel
private theorem ug_w10_stage8_5 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 74 3560221 152105730 = (3652391, 162499778) := by decide +kernel
private theorem ug_w10_stage8_6 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 48 3652391 162499778 = (3652446, 162507406) := by decide +kernel
private theorem ug_w10_stage8_7 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 26 22 3652446 162507406 = (3652446, 162507406) := by decide +kernel
private theorem ug_w10_stage8_8 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w10_stage8 rIL_ug_w10_stage8 520 22 0 3652446 162507406 = (3652446, 162507406) := by decide +kernel
private theorem ug_w10_stage8 : pluckerUGFast 142 44 44 19 186 13 = (3652446, 162507406) := by
  apply pluckerUGFast_of_chunk cMF_ug_w10_stage8 root_ug_w10_stage8 cm_ug_w10_stage8 rl_ug_w10_stage8
  rw [show 44 + 186 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w10_stage8_7]
  exact ug_w10_stage8_8
private def cML_other_w10_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517, 519]
private def rIL_other_w10_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492]
private theorem cMF_other_w10_stage8 : cFastB 44 44 19 186 44 44 = 520 := by decide +kernel
private theorem root_other_w10_stage8 : Nat.sqrt 520 = 22 := by decide +kernel
private theorem cm_other_w10_stage8 : buildCMid 44 44 19 186 (nmin (142 + 1) 44) 0 = cML_other_w10_stage8 := by decide +kernel
private theorem rl_other_w10_stage8 : buildRInf 20 520 200 1 = rIL_other_w10_stage8 := by decide +kernel
private theorem other_w10_stage8_0 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 204 0 0 = (191695, 4378135) := by decide +kernel
private theorem other_w10_stage8_1 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 178 191695 4378135 = (1184748, 30878954) := by decide +kernel
private theorem other_w10_stage8_2 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 152 1184748 30878954 = (2193574, 77246496) := by decide +kernel
private theorem other_w10_stage8_3 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 126 2193574 77246496 = (2850880, 124399550) := by decide +kernel
private theorem other_w10_stage8_4 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 100 2850880 124399550 = (3156922, 154083871) := by decide +kernel
private theorem other_w10_stage8_5 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 74 3156922 154083871 = (3190970, 158158067) := by decide +kernel
private theorem other_w10_stage8_6 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 48 3190970 158158067 = (3190970, 158158067) := by decide +kernel
private theorem other_w10_stage8_7 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 26 22 3190970 158158067 = (3190970, 158158067) := by decide +kernel
private theorem other_w10_stage8_8 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w10_stage8 rIL_other_w10_stage8 520 22 0 3190970 158158067 = (3190970, 158158067) := by decide +kernel
private theorem other_w10_stage8 : pluckerUGFast 142 44 44 19 186 20 = (3190970, 158158067) := by
  apply pluckerUGFast_of_chunk cMF_other_w10_stage8 root_other_w10_stage8 cm_other_w10_stage8 rl_other_w10_stage8
  rw [show 44 + 186 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w10_stage8_7]
  exact other_w10_stage8_8
theorem w10_stage8 : skewCheck 2601 2750 25000 20 ⟨104,142,44,44,19,13,144⟩ = true :=
  skewCheck_of_vals stats_w10_stage8 rank_w10_stage8 other_w10_stage8 ug_w10_stage8 (by decide +kernel)

theorem w10_window_dimensions : windowCheck win704010 = true :=
  windowCheck_of_rows (W := win704010) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w10_window_dimensions

end Koala7000.MiddleBanks
