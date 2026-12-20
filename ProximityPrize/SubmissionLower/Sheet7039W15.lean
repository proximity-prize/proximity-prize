import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell15 : WindowCert :=
  { lo := 2901, hi := 3000
    ones := ![
    ⟨209, 284, 92, 92, 43, 3, 68274⟩,
    ⟨209, 284, 92, 92, 43, 3, 68274⟩,
    ⟨209, 284, 92, 92, 43, 3, 68274⟩,
    ⟨209, 284, 92, 92, 43, 3, 68274⟩,
    ⟨209, 284, 92, 92, 43, 3, 68274⟩,
    ⟨209, 284, 92, 92, 43, 3, 68274⟩,
    ⟨276, 375, 122, 122, 57, 7, 159212⟩,
    ⟨293, 398, 129, 129, 60, 8, 196295⟩,
    ⟨310, 422, 136, 136, 63, 9, 155738⟩,
    ⟨300, 408, 132, 132, 61, 3, 1573⟩]
    h0 := ⟨59, 80, 28, 27, 12, 1, 66⟩
    h1 := ⟨59, 80, 28, 27, 12, 1, 66⟩
    mI := 0
    skI := ⟨59, 203, 65, 65, 29, 175, 1⟩
    mT := 0
    skT := ⟨59, 203, 65, 65, 29, 175, 1⟩
    mU := 0
    skU := ⟨59, 203, 65, 65, 29, 175, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191]
private theorem hMF_o4 : cFastB 92 92 43 376 92 92 = 2200 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem hML_o4 : buildCMid 92 92 43 376 (nmin (284 + 1) 92) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 2200 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 284 92 92 43 = (525800, 86350550, 31287190) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 209 92 92 43 80 205 0 = 1201942 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 209 92 92 43 80 125 1201942 = 9875419 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 209 92 92 43 80 45 9875419 = 28979499 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 209 92 92 43 45 0 28979499 = 31833174 := by decide +kernel
private theorem hTR_o4 : triRankFastB 209 284 92 92 43 = 31833174 := by
  apply triRankFastB_of_chunk
  rw [show 284 + 1 = 80 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 205 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 428 0 0 = (1567601, 10970146) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 388 1567601 10970146 = (11055691, 115034816) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 348 11055691 115034816 = (29771810, 466973645) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 308 29771810 466973645 = (46917171, 1214954400) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 268 46917171 1214954400 = (60754570, 2330216073) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 228 60754570 2330216073 = (71073930, 3570281713) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 188 71073930 3570281713 = (77873290, 4653816153) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 148 77873290 4653816153 = (81231195, 5316419866) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 108 81231195 5316419866 = (81993115, 5494133888) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 68 81993115 5494133888 = (81997307, 5495270119) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 40 28 81997307 5495270119 = (81997307, 5495270119) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 284 92 92 43 376 3 46 cML_o4 rIL_o4 2200 28 0 81997307 5495270119 = (81997307, 5495270119) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 284 92 92 43 376 3 = (81997307, 5495270119) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 92 + 376 = 40 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 428 = 40 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 388 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 4) = true := by
  change rowCheck 2901 3000 1 ⟨209, 284, 92, 92, 43, 3, 68274⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1885, 1943, 2001, 2059, 2117, 2175, 2232, 2288, 2343, 2397, 2450, 2502, 2553, 2603, 2652, 2700, 2747, 2793, 2838, 2882, 2925, 2967, 3008, 3048, 3087, 3125, 3162, 3198, 3233, 3267, 3300, 3332, 3363, 3393, 3422, 3450, 3477, 3503, 3528, 3552, 3575, 3597, 3618, 3638, 3657, 3675, 3692, 3708, 3723, 3737, 3750, 3762, 3773, 3783, 3792, 3800, 3807, 3813, 3818, 3822, 3825, 3827]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822]
private theorem hMF_o6 : cFastB 122 122 57 497 122 122 = 3828 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3828 = 61 := by decide +kernel
private theorem hML_o6 : buildCMid 122 122 57 497 (nmin (375 + 1) 122) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 3828 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 375 122 122 57 = (1205820, 261637739, 95218513) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 276 122 122 57 50 326 0 = 421644 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 276 122 122 57 50 276 421644 = 3104608 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 276 122 122 57 50 226 3104608 = 10598405 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 276 122 122 57 50 176 10598405 = 25449181 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 276 122 122 57 50 126 25449181 = 49474067 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 276 122 122 57 50 76 49474067 = 79800147 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 276 122 122 57 50 26 79800147 = 95396397 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 276 122 122 57 26 0 95396397 = 96239148 := by decide +kernel
private theorem hTR_o6 : triRankFastB 276 375 122 122 57 = 96239148 := by
  apply triRankFastB_of_chunk
  rw [show 375 + 1 = 50 + 326 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 326 = 50 + 276 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 276 = 50 + 226 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 226 = 50 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 176 = 50 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 126 = 50 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 76 = 50 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 591 0 0 = (759965, 7590571) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 563 759965 7590571 = (5433179, 67043359) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 535 5433179 67043359 = (17199938, 253160049) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 507 17199938 253160049 = (38677103, 662261033) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 479 38677103 662261033 = (69040998, 1403141441) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 451 69040998 1403141441 = (98583171, 2571437465) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 423 98583171 2571437465 = (125786943, 4229441322) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 395 125786943 4229441322 = (150199187, 6346091463) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 367 150199187 6346091463 = (171631031, 8797668227) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 339 171631031 8797668227 = (190061723, 11420033119) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 311 190061723 11420033119 = (205491263, 14045121627) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 283 205491263 14045121627 = (217919651, 16504869239) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 255 217919651 16504869239 = (227346887, 18631211443) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 227 227346887 18631211443 = (233790647, 20260830003) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 199 233790647 20260830003 = (237491694, 21297226150) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 171 237491694 21297226150 = (239031057, 21770842767) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 143 239031057 21770842767 = (239297792, 21860519363) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 115 239297792 21860519363 = (239297872, 21860549032) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 87 239297872 21860549032 = (239297872, 21860549032) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 59 239297872 21860549032 = (239297872, 21860549032) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 31 239297872 21860549032 = (239297872, 21860549032) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 28 3 239297872 21860549032 = (239297872, 21860549032) := by decide +kernel
private theorem hPK_o6_22 : pluckerChunk 375 122 122 57 497 7 61 cML_o6 rIL_o6 3828 3 0 239297872 21860549032 = (239297872, 21860549032) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 375 122 122 57 497 7 = (239297872, 21860549032) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 122 + 497 = 28 + 591 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 591 = 28 + 563 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 563 = 28 + 535 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 535 = 28 + 507 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 507 = 28 + 479 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 479 = 28 + 451 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 451 = 28 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 423 = 28 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 395 = 28 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 367 = 28 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 339 = 28 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 311 = 28 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 283 = 28 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 255 = 28 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 227 = 28 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 199 = 28 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 171 = 28 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 143 = 28 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 115 = 28 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 87 = 28 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 59 = 28 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  rw [show 31 = 28 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_21]
  exact hPK_o6_22
private theorem row_o6_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 6) = true := by
  change rowCheck 2901 3000 1 ⟨276, 375, 122, 122, 57, 7, 159212⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2196, 2257, 2318, 2379, 2440, 2500, 2559, 2617, 2674, 2730, 2785, 2839, 2892, 2944, 2995, 3045, 3094, 3142, 3189, 3235, 3280, 3324, 3367, 3409, 3450, 3490, 3529, 3567, 3604, 3640, 3675, 3709, 3742, 3774, 3805, 3835, 3864, 3892, 3919, 3945, 3970, 3994, 4017, 4039, 4060, 4080, 4099, 4117, 4134, 4150, 4165, 4179, 4192, 4204, 4215, 4225, 4234, 4242, 4249, 4255, 4260, 4264, 4267, 4269]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248]
private theorem hMF_o7 : cFastB 129 129 60 527 129 129 = 4270 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4270 = 65 := by decide +kernel
private theorem hML_o7 : buildCMid 129 129 60 527 (nmin (398 + 1) 129) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4270 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 398 129 129 60 = (1428315, 328764380, 119258050) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 293 129 129 60 50 349 0 = 444513 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 293 129 129 60 50 299 444513 = 3241974 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 293 129 129 60 50 249 3241974 = 11076727 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 293 129 129 60 50 199 11076727 = 26662950 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 293 129 129 60 50 149 26662950 = 52200731 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 293 129 129 60 50 99 52200731 = 87462701 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 293 129 129 60 50 49 87462701 = 115764371 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 293 129 129 60 49 0 115764371 = 121116396 := by decide +kernel
private theorem hTR_o7 : triRankFastB 293 398 129 129 60 = 121116396 := by
  apply triRankFastB_of_chunk
  rw [show 398 + 1 = 50 + 349 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 349 = 50 + 299 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 299 = 50 + 249 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 249 = 50 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 199 = 50 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 149 = 50 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 99 = 50 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 628 0 0 = (806935, 8866216) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 600 806935 8866216 = (5781527, 77110332) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 572 5781527 77110332 = (18345544, 288268185) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 544 18345544 288268185 = (41357319, 749084630) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 516 41357319 749084630 = (75914686, 1582363707) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 488 75914686 1582363707 = (111516535, 2900757313) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 460 111516535 2900757313 = (144689153, 4789822178) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 432 144689153 4789822178 = (174879192, 7252183381) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 404 174879192 7252183381 = (201791187, 10180674878) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 376 201791187 10180674878 = (225356379, 13402596672) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 348 225356379 13402596672 = (245573891, 16730635218) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 320 245573891 16730635218 = (262443723, 19977320436) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 292 262443723 19977320436 = (275965875, 22955182246) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 264 275965875 22955182246 = (286140348, 25476750831) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 236 286140348 25476750831 = (293008909, 27366667888) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 208 293008909 27366667888 = (296903632, 28544357821) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 180 296903632 28544357821 = (298493983, 29069707023) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 152 298493983 29069707023 = (298756826, 29164141605) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 124 298756826 29164141605 = (298756848, 29164150308) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 96 298756848 29164150308 = (298756848, 29164150308) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 68 298756848 29164150308 = (298756848, 29164150308) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 40 298756848 29164150308 = (298756848, 29164150308) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 28 12 298756848 29164150308 = (298756848, 29164150308) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 398 129 129 60 527 8 65 cML_o7 rIL_o7 4270 12 0 298756848 29164150308 = (298756848, 29164150308) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 398 129 129 60 527 8 = (298756848, 29164150308) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 129 + 527 = 28 + 628 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 628 = 28 + 600 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 600 = 28 + 572 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 572 = 28 + 544 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 544 = 28 + 516 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 516 = 28 + 488 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 488 = 28 + 460 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 460 = 28 + 432 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 432 = 28 + 404 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 404 = 28 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 376 = 28 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 348 = 28 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 320 = 28 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 292 = 28 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 264 = 28 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 236 = 28 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 208 = 28 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 180 = 28 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 152 = 28 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 124 = 28 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 96 = 28 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 68 = 28 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 40 = 28 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  exact hPK_o7_23
private theorem row_o7_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 7) = true := by
  change rowCheck 2901 3000 1 ⟨293, 398, 129, 129, 60, 8, 196295⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2144, 2208, 2272, 2336, 2400, 2464, 2528, 2592, 2656, 2720, 2783, 2845, 2906, 2966, 3025, 3083, 3140, 3196, 3251, 3305, 3358, 3410, 3461, 3511, 3560, 3608, 3655, 3701, 3746, 3790, 3833, 3875, 3916, 3956, 3995, 4033, 4070, 4106, 4141, 4175, 4208, 4240, 4271, 4301, 4330, 4358, 4385, 4411, 4436, 4460, 4483, 4505, 4526, 4546, 4565, 4583, 4600, 4616, 4631, 4645, 4658, 4670, 4681, 4691, 4700, 4708, 4715, 4721, 4726, 4730, 4733, 4735]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695]
private theorem hMF_o8 : cFastB 136 136 63 558 136 136 = 4736 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4736 = 68 := by decide +kernel
private theorem hML_o8 : buildCMid 136 136 63 558 (nmin (422 + 1) 136) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 4736 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 422 136 136 63 = (1681280, 410025120, 148004000) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 310 136 136 63 50 373 0 = 444786 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 310 136 136 63 50 323 444786 = 3279145 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 310 136 136 63 50 273 3279145 = 11314770 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 310 136 136 63 50 223 11314770 = 27421974 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 310 136 136 63 50 173 27421974 = 54152074 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 310 136 136 63 50 123 54152074 = 92548354 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 310 136 136 63 50 73 92548354 = 133276954 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 310 136 136 63 50 23 133276954 = 149848704 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 310 136 136 63 23 0 149848704 = 150523754 := by decide +kernel
private theorem hTR_o8 : triRankFastB 310 422 136 136 63 = 150523754 := by
  apply triRankFastB_of_chunk
  rw [show 422 + 1 = 50 + 373 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 373 = 50 + 323 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 323 = 50 + 273 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 273 = 50 + 223 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 223 = 50 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 173 = 50 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 123 = 50 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 73 = 50 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 666 0 0 = (856040, 10261376) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 638 856040 10261376 = (6145709, 88100462) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 610 6145709 88100462 = (19543223, 326533615) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 582 19543223 326533615 = (44159363, 843578964) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 554 44159363 843578964 = (82347761, 1776169683) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 526 82347761 1776169683 = (124862810, 3256471600) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 498 124862810 3256471600 = (164869982, 5391111926) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 470 164869982 5391111926 = (201730772, 8219285819) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 442 201730772 8219285819 = (235039892, 11659916688) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 414 235039892 11659916688 = (264646252, 15542250136) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 386 264646252 15542250136 = (290539588, 19660451552) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 358 290539588 19660451552 = (312719900, 23806591592) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 330 312719900 23806591592 = (331187188, 27772740912) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 302 331187188 27772740912 = (345941452, 31350970168) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 274 345941452 31350970168 = (356982842, 34333392916) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 246 356982842 34333392916 = (364387147, 36535720162) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 218 364387147 36535720162 = (368569605, 37894087511) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 190 368569605 37894087511 = (370276583, 38496669278) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 162 370276583 38496669278 = (370561777, 38605725463) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 134 370561777 38605725463 = (370561818, 38605742630) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 106 370561818 38605742630 = (370561818, 38605742630) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 78 370561818 38605742630 = (370561818, 38605742630) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 50 370561818 38605742630 = (370561818, 38605742630) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 28 22 370561818 38605742630 = (370561818, 38605742630) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 422 136 136 63 558 9 68 cML_o8 rIL_o8 4736 22 0 370561818 38605742630 = (370561818, 38605742630) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 422 136 136 63 558 9 = (370561818, 38605742630) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 136 + 558 = 28 + 666 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 666 = 28 + 638 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 638 = 28 + 610 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 610 = 28 + 582 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 582 = 28 + 554 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 554 = 28 + 526 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 526 = 28 + 498 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 498 = 28 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 470 = 28 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 442 = 28 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 414 = 28 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 386 = 28 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 358 = 28 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 330 = 28 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 302 = 28 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 274 = 28 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 246 = 28 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 218 = 28 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 190 = 28 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 162 = 28 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 134 = 28 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 106 = 28 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 78 = 28 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 50 = 28 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  exact hPK_o8_24
private theorem row_o8_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 8) = true := by
  change rowCheck 2901 3000 1 ⟨310, 422, 136, 136, 63, 9, 155738⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2511, 2573, 2634, 2694, 2753, 2811, 2868, 2924, 2979, 3033, 3086, 3138, 3189, 3239, 3288, 3336, 3383, 3429, 3474, 3518, 3561, 3603, 3644, 3684, 3723, 3761, 3798, 3834, 3869, 3903, 3936, 3968, 3999, 4029, 4058, 4086, 4113, 4139, 4164, 4188, 4211, 4233, 4254, 4274, 4293, 4311, 4328, 4344, 4359, 4373, 4386, 4398, 4409, 4419, 4428, 4436, 4443, 4449, 4454, 4458, 4461, 4463]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404]
private theorem hMF_o9 : cFastB 132 132 61 540 132 132 = 4464 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 4464 = 66 := by decide +kernel
private theorem hML_o9 : buildCMid 132 132 61 540 (nmin (408 + 1) 132) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 4464 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 408 132 132 61 = (1531152, 361204188, 130777623) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 300 132 132 61 50 359 0 = 444625 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 300 132 132 61 50 309 444625 = 3256681 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 300 132 132 61 50 259 3256681 = 11174159 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 300 132 132 61 50 209 11174159 = 26978835 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 300 132 132 61 50 159 26978835 = 53026785 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 300 132 132 61 50 109 53026785 = 89762935 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 300 132 132 61 50 59 89762935 = 123522762 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 300 132 132 61 50 9 123522762 = 132705687 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 300 132 132 61 9 0 132705687 = 132754197 := by decide +kernel
private theorem hTR_o9 : triRankFastB 300 408 132 132 61 = 132754197 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 50 + 359 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 359 = 50 + 309 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 309 = 50 + 259 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 259 = 50 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 209 = 50 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 159 = 50 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 109 = 50 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 59 = 50 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  exact hTR_o9_8
private theorem hPK_o9_0 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 644 0 0 = (838960, 5023016) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 616 838960 5023016 = (6019037, 50174552) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 588 6019037 50174552 = (19126639, 204845125) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 560 19126639 204845125 = (43184739, 565988090) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 532 43184739 565988090 = (79972668, 1251802593) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 504 79972668 1251802593 = (119302417, 2383287034) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 476 119302417 2383287034 = (156515270, 4070133057) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 448 156515270 4070133057 = (190955499, 6380500741) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 420 190955499 6380500741 = (222129017, 9277576727) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 392 222129017 9277576727 = (249827648, 12618221011) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 364 249827648 12618221011 = (274026508, 16211571163) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 336 274026508 16211571163 = (294725592, 19861640579) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 308 294725592 19861640579 = (311924900, 23372441803) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 280 311924900 23372441803 = (325624432, 26547987379) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 252 325624432 26547987379 = (335826637, 29192963326) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 224 335826637 29192963326 = (342636573, 31143289418) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 196 342636573 31143289418 = (346448101, 32338358142) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 168 346448101 32338358142 = (347963685, 32856067276) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 140 347963685 32856067276 = (348193117, 32941090538) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 112 348193117 32941090538 = (348193117, 32941090538) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 84 348193117 32941090538 = (348193117, 32941090538) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 56 348193117 32941090538 = (348193117, 32941090538) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 28 348193117 32941090538 = (348193117, 32941090538) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 408 132 132 61 540 3 66 cML_o9 rIL_o9 4464 28 0 348193117 32941090538 = (348193117, 32941090538) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 408 132 132 61 540 3 = (348193117, 32941090538) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 132 + 540 = 28 + 644 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 644 = 28 + 616 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 616 = 28 + 588 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 588 = 28 + 560 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 560 = 28 + 532 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 532 = 28 + 504 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 504 = 28 + 476 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 476 = 28 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 448 = 28 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 420 = 28 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 392 = 28 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 364 = 28 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 336 = 28 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 308 = 28 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 280 = 28 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 252 = 28 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 224 = 28 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 196 = 28 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 168 = 28 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 140 = 28 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 112 = 28 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 84 = 28 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 56 = 28 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  exact hPK_o9_23
private theorem row_o9_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 9) = true := by
  change rowCheck 2901 3000 1 ⟨300, 408, 132, 132, 61, 3, 1573⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 28 27 12 108 27 28 = 220 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 28 27 12 108 (nmin (80 + 1) 27) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 220 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 80 28 27 12 = (14754, 688868, 261870) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 59 28 27 12 80 1 0 = 252726 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 59 28 27 12 1 0 252726 = 252785 := by decide +kernel
private theorem hTR_h0 : triRankFastB 59 80 28 27 12 = 252785 := by
  apply triRankFastB_of_chunk
  rw [show 80 + 1 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 40 96 0 0 = (298713, 1825924) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 40 56 298713 1825924 = (616157, 10484055) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 40 16 616157 10484055 = (649918, 12422985) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 16 0 649918 12422985 = (649918, 12422985) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 80 28 27 12 108 1 = (649918, 12422985) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 28 + 108 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell15.lo cell15.hi 2 (cell15.h0) = true := by
  change rowCheck 2901 3000 2 ⟨59, 80, 28, 27, 12, 1, 66⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window15_ok : windowCheck cell15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_z0 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1110 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 293 0 0 = (1079701, 8647749) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 253 1079701 8647749 = (6753049, 83856190) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 213 6753049 83856190 = (12737165, 298850586) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 173 12737165 298850586 = (17001405, 613997766) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 133 17001405 613997766 = (19489645, 894660146) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 93 19489645 894660146 = (20304680, 1016168978) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 53 20304680 1016168978 = (20333018, 1021319089) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 40 13 20333018 1021319089 = (20333018, 1021319089) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 203 65 65 29 268 4 33 cML_z0 rIL_z0 1110 13 0 20333018 1021319089 = (20333018, 1021319089) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 203 65 65 29 268 4 = (20333018, 1021319089) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v0 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 64 1110 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 203 65 65 29 = (190365, 22310630, 7966565) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 149 65 65 29 80 124 0 = 837844 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 149 65 65 29 80 44 837844 = 6518010 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 149 65 65 29 44 0 6518010 = 8220065 := by decide +kernel
private theorem hTR_v0 : triRankFastB 149 203 65 65 29 = 8220065 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 293 0 0 = (722701, 49163469) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 253 722701 49163469 = (4227157, 311357664) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 213 4227157 311357664 = (7097397, 614499924) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 173 7097397 614499924 = (8203792, 773488860) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 133 8203792 773488860 = (8249215, 781599555) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 93 8249215 781599555 = (8249215, 781599555) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 53 8249215 781599555 = (8249215, 781599555) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 40 13 8249215 781599555 = (8249215, 781599555) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 203 65 65 29 268 64 33 cML_v0 rIL_v0 1110 13 0 8249215 781599555 = (8249215, 781599555) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 203 65 65 29 268 64 = (8249215, 781599555) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof15stage0 :
    skewCheck cell15.lo cell15.hi 25000 4 ⟨149, 203, 65, 65, 29, 64, 129⟩ = true := by
  change skewCheck 2901 3000 25000 4 ⟨149, 203, 65, 65, 29, 64, 129⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_z1 : cFastB 59 59 27 246 59 59 = 924 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z1 : buildCMid 59 59 27 246 (nmin (187 + 1) 59) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 8 924 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 40 265 0 0 = (960701, 11541773) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 40 225 960701 11541773 = (5454308, 98080801) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 40 185 5454308 98080801 = (9449743, 294863493) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 40 145 9449743 294863493 = (11970143, 517739533) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 40 105 11970143 517739533 = (13023297, 650415769) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 40 65 13023297 650415769 = (13110241, 664191903) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 40 25 13110241 664191903 = (13110241, 664191903) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 187 59 59 27 246 8 30 cML_z1 rIL_z1 924 25 0 13110241 664191903 = (13110241, 664191903) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 187 59 59 27 246 8 = (13110241, 664191903) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 59 + 246 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v1 : cFastB 59 59 27 246 59 59 = 924 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v1 : buildCMid 59 59 27 246 (nmin (187 + 1) 59) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 43 924 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 187 59 59 27 = (146454, 15781612, 5574296) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 137 59 59 27 80 108 0 = 745757 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 137 59 59 27 80 28 745757 = 5344082 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 137 59 59 27 28 0 5344082 = 5818087 := by decide +kernel
private theorem hTR_v1 : triRankFastB 137 187 59 59 27 = 5818087 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 40 265 0 0 = (752451, 35384193) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 40 225 752451 35384193 = (4071206, 220914406) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 40 185 4071206 220914406 = (6562046, 444533286) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 40 145 6562046 444533286 = (7578582, 574518611) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 40 105 7578582 574518611 = (7631282, 583040442) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 40 65 7631282 583040442 = (7631282, 583040442) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 40 25 7631282 583040442 = (7631282, 583040442) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 187 59 59 27 246 43 30 cML_v1 rIL_v1 924 25 0 7631282 583040442 = (7631282, 583040442) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 187 59 59 27 246 43 = (7631282, 583040442) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 59 + 246 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof15stage1 :
    skewCheck cell15.lo cell15.hi 25000 8 ⟨137, 187, 59, 59, 27, 43, 129⟩ = true := by
  change skewCheck 2901 3000 25000 8 ⟨137, 187, 59, 59, 27, 43, 129⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem hMF_z2 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z2 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 12 896 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 258 0 0 = (907151, 14529226) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 218 907151 14529226 = (5013494, 113961070) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 178 5013494 113961070 = (8457366, 309328724) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 138 8457366 309328724 = (10467806, 502086244) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 98 10467806 502086244 = (11091395, 584568240) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 58 11091395 584568240 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 18 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 18 0 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 182 58 58 27 240 12 = (11101162, 586189577) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866]
private theorem hMF_v2 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v2 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 32 896 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 182 58 58 27 = (137984, 14489888, 5166756) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 134 58 58 27 80 103 0 = 770563 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 134 58 58 27 80 23 770563 = 5118651 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 134 58 58 27 23 0 5118651 = 5388901 := by decide +kernel
private theorem hTR_v2 : triRankFastB 134 182 58 58 27 = 5388901 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 40 258 0 0 = (788151, 28391466) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 40 218 788151 28391466 = (4230331, 184340923) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 40 178 4230331 184340923 = (6848131, 392998203) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 40 138 6848131 392998203 = (8032956, 533037423) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 40 98 8032956 533037423 = (8138244, 549014805) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 40 58 8138244 549014805 = (8138244, 549014805) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 40 18 8138244 549014805 = (8138244, 549014805) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 182 58 58 27 240 32 29 cML_v2 rIL_v2 896 18 0 8138244 549014805 = (8138244, 549014805) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 182 58 58 27 240 32 = (8138244, 549014805) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof15stage2 :
    skewCheck cell15.lo cell15.hi 25000 12 ⟨134, 182, 58, 58, 27, 32, 128⟩ = true := by
  change skewCheck 2901 3000 25000 12 ⟨134, 182, 58, 58, 27, 32, 128⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741]
private theorem hMF_z3 : cFastB 53 53 24 221 53 53 = 750 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_z3 : buildCMid 53 53 24 221 (nmin (168 + 1) 53) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 14 750 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 168 53 53 24 221 14 27 cML_z3 rIL_z3 750 40 234 0 0 = (811951, 14632504) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 168 53 53 24 221 14 27 cML_z3 rIL_z3 750 40 194 811951 14632504 = (3982374, 105779567) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 168 53 53 24 221 14 27 cML_z3 rIL_z3 750 40 154 3982374 105779567 = (6281854, 253929707) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 168 53 53 24 221 14 27 cML_z3 rIL_z3 750 40 114 6281854 253929707 = (7381415, 367047166) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 168 53 53 24 221 14 27 cML_z3 rIL_z3 750 40 74 7381415 367047166 = (7514565, 385146605) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 168 53 53 24 221 14 27 cML_z3 rIL_z3 750 40 34 7514565 385146605 = (7514565, 385146605) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 168 53 53 24 221 14 27 cML_z3 rIL_z3 750 34 0 7514565 385146605 = (7514565, 385146605) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 168 53 53 24 221 14 = (7514565, 385146605) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 53 + 221 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747]
private theorem hMF_v3 : cFastB 53 53 24 221 53 53 = 750 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_v3 : buildCMid 53 53 24 221 (nmin (168 + 1) 53) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 25 750 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 168 53 53 24 = (106875, 10346000, 3649000) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 123 53 53 24 80 89 0 = 679605 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 123 53 53 24 80 9 679605 = 3792340 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 123 53 53 24 9 0 3792340 = 3811645 := by decide +kernel
private theorem hTR_v3 : triRankFastB 123 168 53 53 24 = 3811645 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 168 53 53 24 221 25 27 cML_v3 rIL_v3 750 40 234 0 0 = (746501, 21667686) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 168 53 53 24 221 25 27 cML_v3 rIL_v3 750 40 194 746501 21667686 = (3587625, 136724843) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 168 53 53 24 221 25 27 cML_v3 rIL_v3 750 40 154 3587625 136724843 = (5511505, 284555343) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 168 53 53 24 221 25 27 cML_v3 rIL_v3 750 40 114 5511505 284555343 = (6240605, 367956895) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 168 53 53 24 221 25 27 cML_v3 rIL_v3 750 40 74 6240605 367956895 = (6262931, 371258747) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 168 53 53 24 221 25 27 cML_v3 rIL_v3 750 40 34 6262931 371258747 = (6262931, 371258747) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 168 53 53 24 221 25 27 cML_v3 rIL_v3 750 34 0 6262931 371258747 = (6262931, 371258747) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 168 53 53 24 221 25 = (6262931, 371258747) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 53 + 221 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof15stage3 :
    skewCheck cell15.lo cell15.hi 25000 14 ⟨123, 168, 53, 53, 24, 25, 129⟩ = true := by
  change skewCheck 2901 3000 25000 14 ⟨123, 168, 53, 53, 24, 25, 129⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783]
private theorem hMF_z4 : cFastB 55 55 24 230 55 55 = 800 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_z4 : buildCMid 55 55 24 230 (nmin (175 + 1) 55) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 18 800 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 40 245 0 0 = (829801, 18272525) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 40 205 829801 18272525 = (4226958, 127970622) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 40 165 4226958 127970622 = (6772118, 300274782) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 40 125 6772118 300274782 = (8037283, 434911925) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 40 85 8037283 434911925 = (8218535, 460305296) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 40 45 8218535 460305296 = (8218535, 460305296) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 40 5 8218535 460305296 = (8218535, 460305296) := by decide +kernel
private theorem hPK_z4_7 : pluckerChunk 175 55 55 24 230 18 28 cML_z4 rIL_z4 800 5 0 8218535 460305296 = (8218535, 460305296) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 175 55 55 24 230 18 = (8218535, 460305296) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 55 + 230 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_6]
  exact hPK_z4_7
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789]
private theorem hMF_v4 : cFastB 55 55 24 230 55 55 = 800 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_v4 : buildCMid 55 55 24 230 (nmin (175 + 1) 55) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 21 800 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 175 55 55 24 = (118800, 11973600, 4196700) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 128 55 55 24 80 96 0 = 687645 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 128 55 55 24 80 16 687645 = 4310127 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 128 55 55 24 16 0 4310127 = 4405395 := by decide +kernel
private theorem hTR_v4 : triRankFastB 128 175 55 55 24 = 4405395 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 40 245 0 0 = (811951, 20316161) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 40 205 811951 20316161 = (4115535, 137555018) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 40 165 4115535 137555018 = (6551375, 310744778) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 40 125 6551375 310744778 = (7707296, 437530101) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 40 85 7707296 437530101 = (7837223, 456117757) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 40 45 7837223 456117757 = (7837223, 456117757) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 40 5 7837223 456117757 = (7837223, 456117757) := by decide +kernel
private theorem hPK_v4_7 : pluckerChunk 175 55 55 24 230 21 28 cML_v4 rIL_v4 800 5 0 7837223 456117757 = (7837223, 456117757) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 175 55 55 24 230 21 = (7837223, 456117757) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 55 + 230 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_6]
  exact hPK_v4_7

theorem proof15stage4 :
    skewCheck cell15.lo cell15.hi 25000 18 ⟨128, 175, 55, 55, 24, 21, 129⟩ = true := by
  change skewCheck 2901 3000 25000 18 ⟨128, 175, 55, 55, 24, 21, 129⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_z5 : cFastB 50 50 22 211 50 50 = 667 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_z5 : buildCMid 50 50 22 211 (nmin (161 + 1) 50) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 18 667 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 161 50 50 22 211 18 25 cML_z5 rIL_z5 667 40 221 0 0 = (746501, 16442179) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 161 50 50 22 211 18 25 cML_z5 rIL_z5 667 40 181 746501 16442179 = (3340107, 106691898) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 161 50 50 22 211 18 25 cML_z5 rIL_z5 667 40 141 3340107 106691898 = (5029687, 228378418) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 161 50 50 22 211 18 25 cML_z5 rIL_z5 667 40 101 5029687 228378418 = (5657287, 296982131) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 161 50 50 22 211 18 25 cML_z5 rIL_z5 667 40 61 5657287 296982131 = (5674493, 299431643) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 161 50 50 22 211 18 25 cML_z5 rIL_z5 667 40 21 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 161 50 50 22 211 18 25 cML_z5 rIL_z5 667 21 0 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 161 50 50 22 211 18 = (5674493, 299431643) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_v5 : cFastB 50 50 22 211 50 50 = 667 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_v5 : buildCMid 50 50 22 211 (nmin (161 + 1) 50) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 18 667 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 161 50 50 22 = (91379, 8460228, 2936318) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 118 50 50 22 80 82 0 = 630872 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 118 50 50 22 80 2 630872 = 3140437 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 118 50 50 22 2 0 3140437 = 3140906 := by decide +kernel
private theorem hTR_v5 : triRankFastB 118 161 50 50 22 = 3140906 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 161 50 50 22 211 18 25 cML_v5 rIL_v5 667 40 221 0 0 = (746501, 16442179) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 161 50 50 22 211 18 25 cML_v5 rIL_v5 667 40 181 746501 16442179 = (3340107, 106691898) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 161 50 50 22 211 18 25 cML_v5 rIL_v5 667 40 141 3340107 106691898 = (5029687, 228378418) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 161 50 50 22 211 18 25 cML_v5 rIL_v5 667 40 101 5029687 228378418 = (5657287, 296982131) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 161 50 50 22 211 18 25 cML_v5 rIL_v5 667 40 61 5657287 296982131 = (5674493, 299431643) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 161 50 50 22 211 18 25 cML_v5 rIL_v5 667 40 21 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 161 50 50 22 211 18 25 cML_v5 rIL_v5 667 21 0 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 161 50 50 22 211 18 = (5674493, 299431643) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof15stage5 :
    skewCheck cell15.lo cell15.hi 25000 18 ⟨118, 161, 50, 50, 22, 18, 129⟩ = true := by
  change skewCheck 2901 3000 25000 18 ⟨118, 161, 50, 50, 22, 18, 129⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 503, 522, 540, 557, 573, 588, 602, 615, 627, 638, 648, 657, 665, 672, 678, 683, 687, 690, 692]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666]
private theorem hMF_z6 : cFastB 52 52 20 223 52 52 = 693 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 693 = 26 := by decide +kernel
private theorem hML_z6 : buildCMid 52 52 20 223 (nmin (171 + 1) 52) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 20 693 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 171 52 52 20 223 20 26 cML_z6 rIL_z6 693 40 235 0 0 = (794101, 19076293) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 171 52 52 20 223 20 26 cML_z6 rIL_z6 693 40 195 794101 19076293 = (3662654, 122977124) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 171 52 52 20 223 20 26 cML_z6 rIL_z6 693 40 155 3662654 122977124 = (5645714, 267932744) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 171 52 52 20 223 20 26 cML_z6 rIL_z6 693 40 115 5645714 267932744 = (6520384, 365343451) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 171 52 52 20 223 20 26 cML_z6 rIL_z6 693 40 75 6520384 365343451 = (6585416, 374732007) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 171 52 52 20 223 20 26 cML_z6 rIL_z6 693 40 35 6585416 374732007 = (6585416, 374732007) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 171 52 52 20 223 20 26 cML_z6 rIL_z6 693 35 0 6585416 374732007 = (6585416, 374732007) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 171 52 52 20 223 20 = (6585416, 374732007) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 52 + 223 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 503, 522, 540, 557, 573, 588, 602, 615, 627, 638, 648, 657, 665, 672, 678, 683, 687, 690, 692]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677]
private theorem hMF_v6 : cFastB 52 52 20 223 52 52 = 693 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 693 = 26 := by decide +kernel
private theorem hML_v6 : buildCMid 52 52 20 223 (nmin (171 + 1) 52) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 693 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 171 52 52 20 = (101178, 9921912, 3329326) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 125 52 52 20 80 92 0 = 597453 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 125 52 52 20 80 12 597453 = 3643069 := by decide +kernel
private theorem hTR_v6_2 : triRankChunk 125 52 52 20 12 0 3643069 = 3685566 := by decide +kernel
private theorem hTR_v6 : triRankFastB 125 171 52 52 20 = 3685566 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_1]
  exact hTR_v6_2
private theorem hPK_v6_0 : pluckerChunk 171 52 52 20 223 14 26 cML_v6 rIL_v6 693 40 235 0 0 = (829801, 14953321) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 171 52 52 20 223 14 26 cML_v6 rIL_v6 693 40 195 829801 14953321 = (3870810, 105202178) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 171 52 52 20 223 14 26 cML_v6 rIL_v6 693 40 155 3870810 105202178 = (6049670, 249147238) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 171 52 52 20 223 14 26 cML_v6 rIL_v6 693 40 115 6049670 249147238 = (7119735, 361164672) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 171 52 52 20 223 14 26 cML_v6 rIL_v6 693 40 75 7119735 361164672 = (7263916, 381064614) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 171 52 52 20 223 14 26 cML_v6 rIL_v6 693 40 35 7263916 381064614 = (7263916, 381064614) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 171 52 52 20 223 14 26 cML_v6 rIL_v6 693 35 0 7263916 381064614 = (7263916, 381064614) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 171 52 52 20 223 14 = (7263916, 381064614) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 52 + 223 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof15stage6 :
    skewCheck cell15.lo cell15.hi 25000 20 ⟨125, 171, 52, 52, 20, 14, 119⟩ = true := by
  change skewCheck 2901 3000 25000 20 ⟨125, 171, 52, 52, 20, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 390, 405, 419, 432, 444, 455, 465, 474, 482, 489, 495, 500, 504, 507, 509]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492]
private theorem hMF_z7 : cFastB 45 45 16 194 45 45 = 510 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 510 = 22 := by decide +kernel
private theorem hML_z7 : buildCMid 45 45 16 194 (nmin (149 + 1) 45) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 16 510 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 149 45 45 16 194 16 22 cML_z7 rIL_z7 510 40 199 0 0 = (682920, 13713610) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 149 45 45 16 194 16 22 cML_z7 rIL_z7 510 40 159 682920 13713610 = (2502902, 79733230) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 149 45 45 16 194 16 22 cML_z7 rIL_z7 510 40 119 2502902 79733230 = (3537862, 157036850) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 149 45 45 16 194 16 22 cML_z7 rIL_z7 510 40 79 3537862 157036850 = (3789542, 184606724) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 149 45 45 16 194 16 22 cML_z7 rIL_z7 510 40 39 3789542 184606724 = (3789542, 184606724) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 149 45 45 16 194 16 22 cML_z7 rIL_z7 510 39 0 3789542 184606724 = (3789542, 184606724) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 149 45 45 16 194 16 = (3789542, 184606724) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 390, 405, 419, 432, 444, 455, 465, 474, 482, 489, 495, 500, 504, 507, 509]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497]
private theorem hMF_v7 : cFastB 45 45 16 194 45 45 = 510 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 510 = 22 := by decide +kernel
private theorem hML_v7 : buildCMid 45 45 16 194 (nmin (149 + 1) 45) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 14 510 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 149 45 45 16 = (65025, 5550670, 1828775) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 109 45 45 16 80 70 0 = 516179 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 109 45 45 16 70 0 516179 = 2073673 := by decide +kernel
private theorem hTR_v7 : triRankFastB 109 149 45 45 16 = 2073673 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 149 45 45 16 194 14 22 cML_v7 rIL_v7 510 40 199 0 0 = (694752, 12561026) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 149 45 45 16 194 14 22 cML_v7 rIL_v7 510 40 159 694752 12561026 = (2559732, 76109097) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 149 45 45 16 194 14 22 cML_v7 rIL_v7 510 40 119 2559732 76109097 = (3641772, 154493797) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 149 45 45 16 194 14 22 cML_v7 rIL_v7 510 40 79 3641772 154493797 = (3931731, 185749954) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 149 45 45 16 194 14 22 cML_v7 rIL_v7 510 40 39 3931731 185749954 = (3931921, 185777306) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 149 45 45 16 194 14 22 cML_v7 rIL_v7 510 39 0 3931921 185777306 = (3931921, 185777306) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 149 45 45 16 194 14 = (3931921, 185777306) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof15stage7 :
    skewCheck cell15.lo cell15.hi 25000 16 ⟨109, 149, 45, 45, 16, 14, 129⟩ = true := by
  change skewCheck 2901 3000 25000 16 ⟨109, 149, 45, 45, 16, 14, 129⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_z8 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_z8 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 14 390 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 130 39 39 14 169 14 19 cML_z8 rIL_z8 390 40 168 0 0 = (573015, 10435271) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 130 39 39 14 169 14 19 cML_z8 rIL_z8 390 40 128 573015 10435271 = (1688090, 53320285) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 130 39 39 14 169 14 19 cML_z8 rIL_z8 390 40 88 1688090 53320285 = (2179386, 90877683) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 130 39 39 14 169 14 19 cML_z8 rIL_z8 390 40 48 2179386 90877683 = (2211416, 94334951) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 130 39 39 14 169 14 19 cML_z8 rIL_z8 390 40 8 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 130 39 39 14 169 14 19 cML_z8 rIL_z8 390 8 0 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 130 39 39 14 169 14 = (2211416, 94334951) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366]
private theorem hMF_v8 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_v8 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 12 390 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 130 39 39 14 = (43485, 3235895, 1060695) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 95 39 39 14 80 51 0 = 454885 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 95 39 39 14 51 0 454885 = 1209665 := by decide +kernel
private theorem hTR_v8 : triRankFastB 95 130 39 39 14 = 1209665 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 130 39 39 14 169 12 19 cML_v8 rIL_v8 390 40 168 0 0 = (584665, 9477321) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 130 39 39 14 169 12 19 cML_v8 rIL_v8 390 40 128 584665 9477321 = (1735372, 51152150) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 130 39 39 14 169 12 19 cML_v8 rIL_v8 390 40 88 1735372 51152150 = (2262693, 90349302) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 130 39 39 14 169 12 19 cML_v8 rIL_v8 390 40 48 2262693 90349302 = (2306759, 95015769) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 130 39 39 14 169 12 19 cML_v8 rIL_v8 390 40 8 2306759 95015769 = (2306759, 95015769) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 130 39 39 14 169 12 19 cML_v8 rIL_v8 390 8 0 2306759 95015769 = (2306759, 95015769) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 130 39 39 14 169 12 = (2306759, 95015769) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem proof15stage8 :
    skewCheck cell15.lo cell15.hi 25000 14 ⟨95, 130, 39, 39, 14, 12, 129⟩ = true := by
  change skewCheck 2901 3000 25000 14 ⟨95, 130, 39, 39, 14, 12, 129⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_z9 : cFastB 37 37 14 159 37 37 = 360 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_z9 : buildCMid 37 37 14 159 (nmin (122 + 1) 37) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 14 360 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 122 37 37 14 159 14 18 cML_z9 rIL_z9 360 40 156 0 0 = (522365, 9574932) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 122 37 37 14 159 14 18 cML_z9 rIL_z9 360 40 116 522365 9574932 = (1426934, 45629548) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 122 37 37 14 159 14 18 cML_z9 rIL_z9 360 40 76 1426934 45629548 = (1756830, 70938422) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 122 37 37 14 159 14 18 cML_z9 rIL_z9 360 40 36 1756830 70938422 = (1762199, 71521183) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 122 37 37 14 159 14 18 cML_z9 rIL_z9 360 36 0 1762199 71521183 = (1762199, 71521183) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 122 37 37 14 159 14 = (1762199, 71521183) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 37 + 159 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem hMF_v9 : cFastB 37 37 14 159 37 37 = 360 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_v9 : buildCMid 37 37 14 159 (nmin (122 + 1) 37) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 10 360 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 122 37 37 14 = (37620, 2630820, 876820) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 89 37 37 14 80 43 0 = 446330 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 89 37 37 14 43 0 446330 = 976490 := by decide +kernel
private theorem hTR_v9 : triRankFastB 89 122 37 37 14 = 976490 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 122 37 37 14 159 10 18 cML_v9 rIL_v9 360 40 156 0 0 = (545602, 7806814) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 122 37 37 14 159 10 18 cML_v9 rIL_v9 360 40 116 545602 7806814 = (1517686, 42089554) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 122 37 37 14 159 10 18 cML_v9 rIL_v9 360 40 76 1517686 42089554 = (1914622, 70934624) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 122 37 37 14 159 10 18 cML_v9 rIL_v9 360 40 36 1914622 70934624 = (1931129, 72646706) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 122 37 37 14 159 10 18 cML_v9 rIL_v9 360 36 0 1931129 72646706 = (1931129, 72646706) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 122 37 37 14 159 10 = (1931129, 72646706) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 37 + 159 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof15stage9 :
    skewCheck cell15.lo cell15.hi 25000 14 ⟨89, 122, 37, 37, 14, 10, 119⟩ = true := by
  change skewCheck 2901 3000 25000 14 ⟨89, 122, 37, 37, 14, 10, 119⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

private def cML_z10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256]
private theorem hMF_z10 : cFastB 31 31 13 134 31 31 = 266 := by decide +kernel
private theorem hsB_z10 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z10 : buildCMid 31 31 13 134 (nmin (103 + 1) 31) 0 = cML_z10 := by decide +kernel
private theorem hRL_z10 : buildRInf 13 266 200 1 = rIL_z10 := by decide +kernel
private theorem hPK_z10_0 : pluckerChunk 103 31 31 13 134 13 16 cML_z10 rIL_z10 266 40 125 0 0 = (378921, 7001261) := by decide +kernel
private theorem hPK_z10_1 : pluckerChunk 103 31 31 13 134 13 16 cML_z10 rIL_z10 266 40 85 378921 7001261 = (832801, 26523401) := by decide +kernel
private theorem hPK_z10_2 : pluckerChunk 103 31 31 13 134 13 16 cML_z10 rIL_z10 266 40 45 832801 26523401 = (903841, 31851028) := by decide +kernel
private theorem hPK_z10_3 : pluckerChunk 103 31 31 13 134 13 16 cML_z10 rIL_z10 266 40 5 903841 31851028 = (903841, 31851028) := by decide +kernel
private theorem hPK_z10_4 : pluckerChunk 103 31 31 13 134 13 16 cML_z10 rIL_z10 266 5 0 903841 31851028 = (903841, 31851028) := by decide +kernel
private theorem hPK_z10 : pluckerUGFast 103 31 31 13 134 13 = (903841, 31851028) := by
  apply pluckerUGFast_of_chunk hMF_z10 hsB_z10 hML_z10 hRL_z10
  rw [show 31 + 134 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_0]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_1]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_2]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_3]
  exact hPK_z10_4
private def cML_v10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem hMF_v10 : cFastB 31 31 13 134 31 31 = 266 := by decide +kernel
private theorem hsB_v10 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v10 : buildCMid 31 31 13 134 (nmin (103 + 1) 31) 0 = cML_v10 := by decide +kernel
private theorem hRL_v10 : buildRInf 7 266 200 1 = rIL_v10 := by decide +kernel
private theorem hTS_v10 : triStatsFast 103 31 31 13 = (23541, 1388653, 465332) := by decide +kernel
private theorem hTR_v10_0 : triRankChunk 75 31 31 13 80 24 0 = 378619 := by decide +kernel
private theorem hTR_v10_1 : triRankChunk 75 31 31 13 24 0 378619 = 514979 := by decide +kernel
private theorem hTR_v10 : triRankFastB 75 103 31 31 13 = 514979 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_0]
  exact hTR_v10_1
private theorem hPK_v10_0 : pluckerChunk 103 31 31 13 134 7 16 cML_v10 rIL_v10 266 40 125 0 0 = (411884, 5034428) := by decide +kernel
private theorem hPK_v10_1 : pluckerChunk 103 31 31 13 134 7 16 cML_v10 rIL_v10 266 40 85 411884 5034428 = (942703, 24195662) := by decide +kernel
private theorem hPK_v10_2 : pluckerChunk 103 31 31 13 134 7 16 cML_v10 rIL_v10 266 40 45 942703 24195662 = (1065648, 32766722) := by decide +kernel
private theorem hPK_v10_3 : pluckerChunk 103 31 31 13 134 7 16 cML_v10 rIL_v10 266 40 5 1065648 32766722 = (1065648, 32766722) := by decide +kernel
private theorem hPK_v10_4 : pluckerChunk 103 31 31 13 134 7 16 cML_v10 rIL_v10 266 5 0 1065648 32766722 = (1065648, 32766722) := by decide +kernel
private theorem hPK_v10 : pluckerUGFast 103 31 31 13 134 7 = (1065648, 32766722) := by
  apply pluckerUGFast_of_chunk hMF_v10 hsB_v10 hML_v10 hRL_v10
  rw [show 31 + 134 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_0]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_1]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_2]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_3]
  exact hPK_v10_4

theorem proof15stage10 :
    skewCheck cell15.lo cell15.hi 25000 13 ⟨75, 103, 31, 31, 13, 7, 119⟩ = true := by
  change skewCheck 2901 3000 25000 13 ⟨75, 103, 31, 31, 13, 7, 119⟩ = true
  exact skewCheck_of_vals hTS_v10 hTR_v10 hPK_z10 hPK_v10 (by decide +kernel)

end Koala7039
