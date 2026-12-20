import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell10 : WindowCert :=
  { lo := 2031, hi := 2185
    ones := ![
    ⟨218, 296, 96, 96, 45, 5, 100651⟩,
    ⟨218, 296, 96, 96, 45, 5, 100651⟩,
    ⟨218, 296, 96, 96, 45, 5, 100651⟩,
    ⟨218, 296, 96, 96, 45, 5, 100651⟩,
    ⟨218, 296, 96, 96, 45, 5, 100651⟩,
    ⟨218, 296, 96, 96, 45, 5, 100651⟩,
    ⟨255, 347, 112, 112, 54, 8, 30186⟩,
    ⟨242, 329, 107, 107, 50, 7, 43955⟩,
    ⟨242, 329, 106, 106, 49, 7, 203840⟩,
    ⟨234, 318, 103, 103, 48, 3, 1557⟩]
    h0 := ⟨65, 88, 30, 29, 13, 1, 81⟩
    h1 := ⟨65, 88, 30, 29, 13, 1, 81⟩
    mI := 0
    skI := ⟨65, 199, 63, 63, 29, 210, 2⟩
    mT := 0
    skT := ⟨65, 199, 63, 63, 29, 210, 2⟩
    mU := 0
    skU := ⟨65, 199, 63, 63, 29, 210, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1402, 1446, 1489, 1531, 1572, 1612, 1651, 1689, 1726, 1762, 1797, 1831, 1864, 1896, 1927, 1957, 1986, 2014, 2041, 2067, 2092, 2116, 2139, 2161, 2182, 2202, 2221, 2239, 2256, 2272, 2287, 2301, 2314, 2326, 2337, 2347, 2356, 2364, 2371, 2377, 2382, 2386, 2389, 2391]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259, 2307, 2356]
private theorem hMF_o4 : cFastB 96 96 45 392 96 96 = 2392 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2392 = 48 := by decide +kernel
private theorem hML_o4 : buildCMid 96 96 45 392 (nmin (296 + 1) 96) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 5 2392 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 296 96 96 45 = (595608, 101964382, 36992441) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 218 96 96 45 80 217 0 = 1263034 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 218 96 96 45 80 137 1263034 = 10331864 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 218 96 96 45 80 57 10331864 = 31968119 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 218 96 96 45 57 0 31968119 = 37636951 := by decide +kernel
private theorem hTR_o4 : triRankFastB 218 296 96 96 45 = 37636951 := by
  apply triRankFastB_of_chunk
  rw [show 296 + 1 = 80 + 217 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 217 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 448 0 0 = (1627101, 14639238) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 408 1627101 14639238 = (11506691, 142693088) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 368 11506691 142693088 = (32144619, 558482925) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 328 32144619 558482925 = (51679200, 1425546941) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 288 51679200 1425546941 = (67643714, 2720213390) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 248 67643714 2720213390 = (79784794, 4185738510) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 208 79784794 4185738510 = (88098674, 5516489230) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 168 88098674 5516489230 = (92616909, 6413249488) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 128 92616909 6413249488 = (93984489, 6735055409) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 88 93984489 6735055409 = (94035966, 6748994911) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 48 94035966 6748994911 = (94035966, 6748994911) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 40 8 94035966 6748994911 = (94035966, 6748994911) := by decide +kernel
private theorem hPK_o4_12 : pluckerChunk 296 96 96 45 392 5 48 cML_o4 rIL_o4 2392 8 0 94035966 6748994911 = (94035966, 6748994911) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 296 96 96 45 392 5 = (94035966, 6748994911) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 96 + 392 = 40 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 448 = 40 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 408 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_11]
  exact hPK_o4_12
private theorem row_o4_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 4) = true := by
  change rowCheck 2031 2185 1 ⟨218, 296, 96, 96, 45, 5, 100651⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1814, 1867, 1919, 1970, 2020, 2069, 2117, 2164, 2210, 2255, 2299, 2342, 2384, 2425, 2465, 2504, 2542, 2579, 2615, 2650, 2684, 2717, 2749, 2780, 2810, 2839, 2867, 2894, 2920, 2945, 2969, 2992, 3014, 3035, 3055, 3074, 3092, 3109, 3125, 3140, 3154, 3167, 3179, 3190, 3200, 3209, 3217, 3224, 3230, 3235, 3239, 3242, 3244]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198]
private theorem hMF_o6 : cFastB 112 112 54 459 112 112 = 3245 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3245 = 56 := by decide +kernel
private theorem hML_o6 : buildCMid 112 112 54 459 (nmin (347 + 1) 112) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 8 3245 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 347 112 112 54 = (947540, 190049915, 68792790) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 255 112 112 54 50 298 0 = 358828 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 255 112 112 54 50 248 358828 = 2778453 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 255 112 112 54 50 198 2778453 = 9610573 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 255 112 112 54 50 148 9610573 = 23137423 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 255 112 112 54 50 98 23137423 = 44549469 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 255 112 112 54 50 48 44549469 = 65535629 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 255 112 112 54 48 0 65535629 = 69842729 := by decide +kernel
private theorem hTR_o6 : triRankFastB 255 347 112 112 54 = 69842729 := by
  apply triRankFastB_of_chunk
  rw [show 347 + 1 = 50 + 298 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 298 = 50 + 248 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 248 = 50 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 198 = 50 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 148 = 50 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 98 = 50 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  exact hTR_o6_6
private theorem hPK_o6_0 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 543 0 0 = (698050, 7670776) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 515 698050 7670776 = (4973993, 66368355) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 487 4973993 66368355 = (15689821, 246753726) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 459 15689821 246753726 = (35143213, 637471631) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 431 35143213 637471631 = (59071446, 1330653448) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 403 59071446 1330653448 = (81221829, 2396846917) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 375 81221829 2396846917 = (101107861, 3842827273) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 347 101107861 3842827273 = (118490149, 5583047069) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 319 118490149 5583047069 = (133328427, 7482562771) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 291 133328427 7482562771 = (145622625, 9398916441) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 263 145622625 9398916441 = (155372743, 11189639599) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 235 155372743 11189639599 = (162578781, 12712263765) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 207 162578781 12712263765 = (167262093, 13829732980) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 179 167262093 13829732980 = (169688587, 14474492201) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 151 169688587 14474492201 = (170472209, 14704464990) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 123 170472209 14704464990 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 95 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 67 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 39 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 11 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 11 0 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 347 112 112 54 459 8 = (170524568, 14721298729) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 112 + 459 = 28 + 543 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 543 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  exact hPK_o6_20
private theorem row_o6_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 6) = true := by
  change rowCheck 2031 2185 1 ⟨255, 347, 112, 112, 54, 8, 30186⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1733, 1782, 1830, 1877, 1923, 1968, 2012, 2055, 2097, 2138, 2178, 2217, 2255, 2292, 2328, 2363, 2397, 2430, 2462, 2493, 2523, 2552, 2580, 2607, 2633, 2658, 2682, 2705, 2727, 2748, 2768, 2787, 2805, 2822, 2838, 2853, 2867, 2880, 2892, 2903, 2913, 2922, 2930, 2937, 2943, 2948, 2952, 2955, 2957]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941]
private theorem hMF_o7 : cFastB 107 107 50 436 107 107 = 2958 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2958 = 54 := by decide +kernel
private theorem hML_o7 : buildCMid 107 107 50 436 (nmin (329 + 1) 107) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2958 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 329 107 107 50 = (817887, 155685949, 56623600) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 242 107 107 50 50 280 0 = 357780 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 242 107 107 50 50 230 357780 = 2730144 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 242 107 107 50 50 180 2730144 = 9367317 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 242 107 107 50 50 130 9367317 = 22373307 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 242 107 107 50 50 80 22373307 = 42141360 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 242 107 107 50 50 30 42141360 = 56128572 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 242 107 107 50 30 0 56128572 = 57221012 := by decide +kernel
private theorem hTR_o7 : triRankFastB 242 329 107 107 50 = 57221012 := by
  apply triRankFastB_of_chunk
  rw [show 329 + 1 = 50 + 280 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 280 = 50 + 230 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 230 = 50 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 180 = 50 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 130 = 50 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 80 = 50 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 515 0 0 = (661755, 6610541) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 487 661755 6610541 = (4704815, 58082881) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 459 4704815 58082881 = (14804580, 218110993) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 431 14804580 218110993 = (32913095, 567061657) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 403 32913095 567061657 = (53325369, 1185314215) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 375 53325369 1185314215 = (72028257, 2129816938) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 347 72028257 2129816938 = (88599773, 3387829466) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 319 88599773 3387829466 = (102868489, 4865860608) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 291 102868489 4865860608 = (114818133, 6436782422) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 263 114818133 6436782422 = (124448705, 7970726876) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 235 124448705 7970726876 = (131760205, 9337825938) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 207 131760205 9337825938 = (136754964, 10408747454) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 179 136754964 10408747454 = (139561565, 11086474816) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 151 139561565 11086474816 = (140645522, 11377808177) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 123 140645522 11377808177 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 95 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 67 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 39 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 11 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 11 0 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 329 107 107 50 436 7 = (140785961, 11419408238) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 107 + 436 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  exact hPK_o7_19
private theorem row_o7_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 7) = true := by
  change rowCheck 2031 2185 1 ⟨242, 329, 107, 107, 50, 7, 43955⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1575, 1625, 1675, 1724, 1772, 1819, 1865, 1910, 1954, 1997, 2039, 2080, 2120, 2159, 2197, 2234, 2270, 2305, 2339, 2372, 2404, 2435, 2465, 2494, 2522, 2549, 2575, 2600, 2624, 2647, 2669, 2690, 2710, 2729, 2747, 2764, 2780, 2795, 2809, 2822, 2834, 2845, 2855, 2864, 2872, 2879, 2885, 2890, 2894, 2897, 2899]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886]
private theorem hMF_o8 : cFastB 106 106 49 435 106 106 = 2900 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2900 = 53 := by decide +kernel
private theorem hML_o8 : buildCMid 106 106 49 435 (nmin (329 + 1) 106) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 7 2900 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 329 106 106 49 = (803300, 152721975, 55070575) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 242 106 106 49 50 280 0 = 338423 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 242 106 106 49 50 230 338423 = 2636998 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 242 106 106 49 50 180 2636998 = 9122470 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 242 106 106 49 50 130 9122470 = 21869310 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 242 106 106 49 50 80 21869310 = 41296573 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 242 106 106 49 50 30 41296573 = 55203495 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 242 106 106 49 30 0 55203495 = 56295935 := by decide +kernel
private theorem hTR_o8 : triRankFastB 242 329 106 106 49 = 56295935 := by
  apply triRankFastB_of_chunk
  rw [show 329 + 1 = 50 + 280 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 280 = 50 + 230 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 230 = 50 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 180 = 50 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 130 = 50 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 80 = 50 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 513 0 0 = (661755, 6610541) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 485 661755 6610541 = (4704815, 58082881) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 457 4704815 58082881 = (14804580, 218110993) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 429 14804580 218110993 = (32832376, 566993532) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 401 32832376 566993532 = (52836343, 1184446753) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 373 52836343 1184446753 = (71137233, 2125447637) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 345 71137233 2125447637 = (87331493, 3373347271) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 317 87331493 3373347271 = (101264377, 4833314339) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 289 101264377 4833314339 = (112923661, 6380074911) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 261 112923661 6380074911 = (122309345, 7886307387) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 233 122309345 7886307387 = (129421429, 9224690167) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 205 129421429 9224690167 = (134262244, 10268439860) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 177 134262244 10268439860 = (136960373, 10923222063) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 149 136960373 10923222063 = (137981330, 11198858456) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 121 137981330 11198858456 = (138103944, 11235317363) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 93 138103944 11235317363 = (138103944, 11235317363) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 65 138103944 11235317363 = (138103944, 11235317363) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 37 138103944 11235317363 = (138103944, 11235317363) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 28 9 138103944 11235317363 = (138103944, 11235317363) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 329 106 106 49 435 7 53 cML_o8 rIL_o8 2900 9 0 138103944 11235317363 = (138103944, 11235317363) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 329 106 106 49 435 7 = (138103944, 11235317363) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 106 + 435 = 28 + 513 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 513 = 28 + 485 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 485 = 28 + 457 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 457 = 28 + 429 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 429 = 28 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 401 = 28 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 373 = 28 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 345 = 28 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 317 = 28 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 289 = 28 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 261 = 28 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 233 = 28 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 205 = 28 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 177 = 28 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 149 = 28 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 121 = 28 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 93 = 28 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 65 = 28 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 37 = 28 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 8) = true := by
  change rowCheck 2031 2185 1 ⟨242, 329, 106, 106, 49, 7, 203840⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1616, 1663, 1709, 1754, 1798, 1841, 1883, 1924, 1964, 2003, 2041, 2078, 2114, 2149, 2183, 2216, 2248, 2279, 2309, 2338, 2366, 2393, 2419, 2444, 2468, 2491, 2513, 2534, 2554, 2573, 2591, 2608, 2624, 2639, 2653, 2666, 2678, 2689, 2699, 2708, 2716, 2723, 2729, 2734, 2738, 2741, 2743]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738]
private theorem hMF_o9 : cFastB 103 103 48 421 103 103 = 2744 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2744 = 52 := by decide +kernel
private theorem hML_o9 : buildCMid 103 103 48 421 (nmin (318 + 1) 103) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 2744 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 318 103 103 48 = (734020, 134977360, 48909840) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 234 103 103 48 50 269 0 = 338030 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 234 103 103 48 50 219 338030 = 2614780 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 234 103 103 48 50 169 2614780 = 8998535 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 234 103 103 48 50 119 8998535 = 21448805 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 234 103 103 48 50 69 21448805 = 39606210 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 234 103 103 48 50 19 39606210 = 49432460 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 234 103 103 48 19 0 49432460 = 49725725 := by decide +kernel
private theorem hTR_o9 : triRankFastB 234 318 103 103 48 = 49725725 := by
  apply triRankFastB_of_chunk
  rw [show 318 + 1 = 50 + 269 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 269 = 50 + 219 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 219 = 50 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 169 = 50 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 119 = 50 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 69 = 50 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 496 0 0 = (646810, 3874166) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 468 646810 3874166 = (4593977, 38343422) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 440 4593977 38343422 = (14440069, 155017165) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 412 14440069 155017165 = (31721063, 423560055) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 384 31721063 423560055 = (50241974, 917362638) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 356 50241974 917362638 = (67262446, 1695748120) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 328 67262446 1695748120 = (82340174, 2760976801) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 300 82340174 2760976801 = (95286253, 4032673568) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 272 95286253 4032673568 = (106081037, 5393642716) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 244 106081037 5393642716 = (114724525, 6723411800) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 216 114724525 6723411800 = (121216717, 7901508244) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 188 121216717 7901508244 = (125565892, 8809321455) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 160 125565892 8809321455 = (127929148, 9366102290) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 132 127929148 9366102290 = (128767132, 9586272020) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 104 128767132 9586272020 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 76 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 48 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 20 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 20 0 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 318 103 103 48 421 3 = (128845298, 9608928060) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 103 + 421 = 28 + 496 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 496 = 28 + 468 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 468 = 28 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 440 = 28 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 412 = 28 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 384 = 28 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 356 = 28 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 328 = 28 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 300 = 28 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 272 = 28 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 244 = 28 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 216 = 28 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 188 = 28 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 160 = 28 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 132 = 28 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 104 = 28 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 76 = 28 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 48 = 28 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  exact hPK_o9_18
private theorem row_o9_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 9) = true := by
  change rowCheck 2031 2185 1 ⟨234, 318, 103, 103, 48, 3, 1557⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 30 29 13 118 29 30 = 251 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 251 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 29 13 118 (nmin (88 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 251 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 88 30 29 13 = (18589, 951452, 354614) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 65 30 29 13 80 9 0 = 342834 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 65 30 29 13 9 0 342834 = 352569 := by decide +kernel
private theorem hTR_h0 : triRankFastB 65 88 30 29 13 = 352569 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 40 108 0 0 = (359358, 2073931) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 40 68 359358 2073931 = (813877, 13851445) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 40 28 813877 13851445 = (901993, 18958819) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 28 0 901993 18958819 = (901993, 18958819) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 88 30 29 13 118 1 = (901993, 18958819) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 118 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell10.lo cell10.hi 2 (cell10.h0) = true := by
  change rowCheck 2031 2185 2 ⟨65, 88, 30, 29, 13, 1, 81⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window10_ok : windowCheck cell10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem hMF_z0 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 9 1050 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 285 0 0 = (1026151, 13351553) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 245 1026151 13351553 = (6224680, 113221941) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 205 6224680 113221941 = (11287856, 351111549) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 165 11287856 351111549 = (14680256, 643448449) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 125 14680256 643448449 = (16393281, 856987847) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 85 16393281 856987847 = (16703751, 906332899) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 45 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 40 5 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 199 63 63 29 262 9 32 cML_z0 rIL_z0 1050 5 0 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v0 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 53 1050 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 146 63 63 29 80 120 0 = 799413 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 146 63 63 29 80 40 799413 = 6184594 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 146 63 63 29 40 0 6184594 = 7497069 := by decide +kernel
private theorem hTR_v0 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 285 0 0 = (764351, 43586681) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 245 764351 43586681 = (4410656, 278537136) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 205 4410656 278537136 = (7390216, 565697636) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 165 7390216 565697636 = (8692177, 741279562) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 125 8692177 741279562 = (8793433, 758390465) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 85 8793433 758390465 = (8793433, 758390465) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 45 8793433 758390465 = (8793433, 758390465) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 40 5 8793433 758390465 = (8793433, 758390465) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 199 63 63 29 262 53 32 cML_v0 rIL_v0 1050 5 0 8793433 758390465 = (8793433, 758390465) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 199 63 63 29 262 53 = (8793433, 758390465) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof10stage0 :
    skewCheck cell10.lo cell10.hi 25000 9 ⟨146, 199, 63, 63, 29, 53, 158⟩ = true := by
  change skewCheck 2031 2185 25000 9 ⟨146, 199, 63, 63, 29, 53, 158⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem hMF_z1 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 12 896 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 40 260 0 0 = (919051, 14719304) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 40 220 919051 14719304 = (5088002, 115678010) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 40 180 5088002 115678010 = (8603554, 315196640) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 40 140 8603554 315196640 = (10685674, 514972000) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 40 100 10685674 514972000 = (11370230, 605745809) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 40 60 11370230 605745809 = (11385504, 608280737) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 40 20 11385504 608280737 = (11385504, 608280737) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 184 58 58 27 242 12 29 cML_z1 rIL_z1 896 20 0 11385504 608280737 = (11385504, 608280737) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 184 58 58 27 242 12 = (11385504, 608280737) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v1 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 135 58 58 27 80 105 0 = 741509 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 135 58 58 27 80 25 741509 = 5141724 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 135 58 58 27 25 0 5141724 = 5483949 := by decide +kernel
private theorem hTR_v1 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 40 260 0 0 = (758401, 32630078) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 40 220 758401 32630078 = (4044022, 204443554) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 40 180 4044022 204443554 = (6482582, 415662874) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 40 140 6482582 415662874 = (7490706, 541405212) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 40 100 7490706 541405212 = (7546211, 550196286) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 40 60 7546211 550196286 = (7546211, 550196286) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 40 20 7546211 550196286 = (7546211, 550196286) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 184 58 58 27 242 39 29 cML_v1 rIL_v1 896 20 0 7546211 550196286 = (7546211, 550196286) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 184 58 58 27 242 39 = (7546211, 550196286) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof10stage1 :
    skewCheck cell10.lo cell10.hi 25000 12 ⟨135, 184, 58, 58, 27, 39, 159⟩ = true := by
  change skewCheck 2031 2185 25000 12 ⟨135, 184, 58, 58, 27, 39, 159⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712]
private theorem hMF_z2 : cFastB 52 52 23 220 52 52 = 720 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_z2 : buildCMid 52 52 23 220 (nmin (168 + 1) 52) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 18 720 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 232 0 0 = (788151, 17357352) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 192 788151 17357352 = (3737372, 116875416) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 152 3737372 116875416 = (5788532, 261136656) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 112 5788532 261136656 = (6688317, 358748628) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 72 6688317 358748628 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 32 6755369 368219780 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 32 0 6755369 368219780 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 168 52 52 23 220 18 = (6755369, 368219780) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_v2 : cFastB 52 52 23 220 52 52 = 720 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_v2 : buildCMid 52 52 23 220 (nmin (168 + 1) 52) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 22 720 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 168 52 52 23 = (102960, 9942900, 3443660) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 123 52 52 23 80 89 0 = 644640 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 123 52 52 23 80 9 644640 = 3665289 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 123 52 52 23 9 0 3665289 = 3684594 := by decide +kernel
private theorem hTR_v2 : triRankFastB 123 168 52 52 23 = 3684594 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 232 0 0 = (764351, 19891800) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 192 764351 19891800 = (3598893, 127502360) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 152 3598893 127502360 = (5523053, 271221000) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 112 5523053 271221000 = (6297614, 358354420) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 72 6297614 358354420 = (6332051, 363365538) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 32 6332051 363365538 = (6332051, 363365538) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 32 0 6332051 363365538 = (6332051, 363365538) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 168 52 52 23 220 22 = (6332051, 363365538) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof10stage2 :
    skewCheck cell10.lo cell10.hi 25000 18 ⟨123, 168, 52, 52, 23, 22, 156⟩ = true := by
  change skewCheck 2031 2185 25000 18 ⟨123, 168, 52, 52, 23, 22, 156⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem hMF_z3 : cFastB 50 50 20 215 50 50 = 651 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_z3 : buildCMid 50 50 20 215 (nmin (165 + 1) 50) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 20 651 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 225 0 0 = (758401, 18220459) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 185 758401 18220459 = (3338715, 114085754) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 145 3338715 114085754 = (5027535, 240052434) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 105 5027535 240052434 = (5677919, 312988896) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 65 5677919 312988896 = (5699220, 316082641) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 25 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 25 0 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 165 50 50 20 215 20 = (5699220, 316082641) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630]
private theorem hMF_v3 : cFastB 50 50 20 215 50 50 = 651 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_v3 : buildCMid 50 50 20 215 (nmin (165 + 1) 50) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 17 651 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 165 50 50 20 = (91791, 8682170, 2919595) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 121 50 50 20 80 86 0 = 592556 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 121 50 50 20 80 6 592556 = 3245896 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 121 50 50 20 6 0 3245896 = 3252462 := by decide +kernel
private theorem hTR_v3 : triRankFastB 121 165 50 50 20 = 3252462 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 225 0 0 = (776251, 16319623) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 185 776251 16319623 = (3436779, 106671824) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 145 3436779 106671824 = (5212519, 233268144) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 105 5212519 233268144 = (5947955, 313550702) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 65 5947955 313550702 = (5986845, 319067208) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 25 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 25 0 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 165 50 50 20 215 17 = (5986845, 319067208) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof10stage3 :
    skewCheck cell10.lo cell10.hi 25000 20 ⟨121, 165, 50, 50, 20, 17, 157⟩ = true := by
  change skewCheck 2031 2185 25000 20 ⟨121, 165, 50, 50, 20, 17, 157⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem hMF_z4 : cFastB 46 46 19 199 46 46 = 560 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_z4 : buildCMid 46 46 19 199 (nmin (153 + 1) 46) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 19 560 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 153 46 46 19 199 19 23 cML_z4 rIL_z4 560 40 205 0 0 = (692951, 15958479) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 153 46 46 19 199 19 23 cML_z4 rIL_z4 560 40 165 692951 15958479 = (2712399, 93362713) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 153 46 46 19 199 19 23 cML_z4 rIL_z4 560 40 125 2712399 93362713 = (3885639, 183229953) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 153 46 46 19 199 19 23 cML_z4 rIL_z4 560 40 85 3885639 183229953 = (4191370, 217411084) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 153 46 46 19 199 19 23 cML_z4 rIL_z4 560 40 45 4191370 217411084 = (4191427, 217419611) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 153 46 46 19 199 19 23 cML_z4 rIL_z4 560 40 5 4191427 217419611 = (4191427, 217419611) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 153 46 46 19 199 19 23 cML_z4 rIL_z4 560 5 0 4191427 217419611 = (4191427, 217419611) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 153 46 46 19 199 19 = (4191427, 217419611) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 46 + 199 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_v4 : cFastB 46 46 19 199 46 46 = 560 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_v4 : buildCMid 46 46 19 199 (nmin (153 + 1) 46) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 15 560 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 153 46 46 19 = (73360, 6428100, 2154810) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 112 46 46 19 80 74 0 = 549094 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 112 46 46 19 74 0 549094 = 2404619 := by decide +kernel
private theorem hTR_v4 : triRankFastB 112 153 46 46 19 = 2404619 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 153 46 46 19 199 15 23 cML_v4 rIL_v4 560 40 205 0 0 = (716751, 13638231) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 153 46 46 19 199 15 23 cML_v4 rIL_v4 560 40 165 716751 13638231 = (2831891, 85618943) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 153 46 46 19 199 15 23 cML_v4 rIL_v4 560 40 125 2831891 85618943 = (4105291, 177597543) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 153 46 46 19 199 15 23 cML_v4 rIL_v4 560 40 85 4105291 177597543 = (4497262, 220058701) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 153 46 46 19 199 15 23 cML_v4 rIL_v4 560 40 45 4497262 220058701 = (4499456, 220371215) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 153 46 46 19 199 15 23 cML_v4 rIL_v4 560 40 5 4499456 220371215 = (4499456, 220371215) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 153 46 46 19 199 15 23 cML_v4 rIL_v4 560 5 0 4499456 220371215 = (4499456, 220371215) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 153 46 46 19 199 15 = (4499456, 220371215) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 46 + 199 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof10stage4 :
    skewCheck cell10.lo cell10.hi 25000 19 ⟨112, 153, 46, 46, 19, 15, 159⟩ = true := by
  change skewCheck 2031 2185 25000 19 ⟨112, 153, 46, 46, 19, 15, 159⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

end Koala7039
