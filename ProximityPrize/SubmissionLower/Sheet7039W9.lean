import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell9 : WindowCert :=
  { lo := 2341, hi := 2600
    ones := ![
    ⟨198, 269, 86, 86, 40, 3, 220635⟩,
    ⟨198, 269, 86, 86, 40, 3, 220635⟩,
    ⟨198, 269, 86, 86, 40, 3, 220635⟩,
    ⟨198, 269, 86, 86, 40, 3, 220635⟩,
    ⟨198, 269, 86, 86, 40, 3, 220635⟩,
    ⟨198, 269, 86, 86, 40, 3, 220635⟩,
    ⟨267, 363, 118, 118, 54, 8, 134968⟩,
    ⟨267, 363, 118, 118, 54, 8, 134968⟩,
    ⟨267, 363, 118, 118, 54, 8, 134968⟩,
    ⟨253, 344, 112, 112, 53, 2, 1193⟩]
    h0 := ⟨65, 88, 30, 30, 14, 2, 85⟩
    h1 := ⟨65, 88, 30, 30, 14, 2, 85⟩
    mI := 0
    skI := ⟨65, 202, 69, 69, 32, 240, 2⟩
    mT := 0
    skT := ⟨65, 202, 69, 69, 32, 240, 2⟩
    mU := 0
    skU := ⟨65, 202, 69, 69, 32, 240, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918]
private theorem hMF_o4 : cFastB 86 86 40 355 86 86 = 1927 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o4 : buildCMid 86 86 40 355 (nmin (269 + 1) 86) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1927 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 269 86 86 40 = (437429, 67926750, 24327719) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 198 86 86 40 80 190 0 = 1091544 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 198 86 86 40 80 110 1091544 = 9098043 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 198 86 86 40 80 30 9098043 = 24287315 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 198 86 86 40 30 0 24287315 = 25161515 := by decide +kernel
private theorem hTR_o4 : triRankFastB 198 269 86 86 40 = 25161515 := by
  apply triRankFastB_of_chunk
  rw [show 269 + 1 = 80 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 190 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 401 0 0 = (1478351, 10347811) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 361 1478351 10347811 = (10379191, 108067481) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 321 10379191 108067481 = (26126795, 434412475) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 281 26126795 434412475 = (39785537, 1104209825) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 241 39785537 1104209825 = (50445942, 2036176642) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 201 50445942 2036176642 = (58023162, 2997760922) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 161 58023162 2997760922 = (62519088, 3742668528) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 121 62519088 3742668528 = (64188718, 4081069962) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 81 64188718 4081069962 = (64325253, 4113384532) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 41 64325253 4113384532 = (64325253, 4113384532) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 40 1 64325253 4113384532 = (64325253, 4113384532) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 269 86 86 40 355 3 43 cML_o4 rIL_o4 1927 1 0 64325253 4113384532 = (64325253, 4113384532) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 269 86 86 40 355 3 = (64325253, 4113384532) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 86 + 355 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 401 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 4) = true := by
  change rowCheck 2341 2600 1 ⟨198, 269, 86, 86, 40, 3, 220635⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1980, 2035, 2090, 2144, 2197, 2249, 2300, 2350, 2399, 2447, 2494, 2540, 2585, 2629, 2672, 2714, 2755, 2795, 2834, 2872, 2909, 2945, 2980, 3014, 3047, 3079, 3110, 3140, 3169, 3197, 3224, 3250, 3275, 3299, 3322, 3344, 3365, 3385, 3404, 3422, 3439, 3455, 3470, 3484, 3497, 3509, 3520, 3530, 3539, 3547, 3554, 3560, 3565, 3569, 3572, 3574]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552]
private theorem hMF_o6 : cFastB 118 118 54 481 118 118 = 3575 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3575 = 59 := by decide +kernel
private theorem hML_o6 : buildCMid 118 118 54 481 (nmin (363 + 1) 118) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 8 3575 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 363 118 118 54 = (1090375, 228989475, 83158350) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 267 118 118 54 50 314 0 = 399464 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 267 118 118 54 50 264 399464 = 2977214 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 267 118 118 54 50 214 2977214 = 10198698 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 267 118 118 54 50 164 10198698 = 24500609 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 267 118 118 54 50 114 24500609 = 47467944 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 267 118 118 54 50 64 47467944 = 74117994 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 267 118 118 54 50 14 74117994 = 83995704 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 267 118 118 54 14 0 83995704 = 84139764 := by decide +kernel
private theorem hTR_o6 : triRankFastB 267 363 118 118 54 = 84139764 := by
  apply triRankFastB_of_chunk
  rw [show 363 + 1 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 571 0 0 = (732210, 8045816) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 543 732210 8045816 = (5227337, 69738387) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 515 5227337 69738387 = (16522989, 259777870) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 487 16522989 259777870 = (37092413, 672487263) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 459 37092413 672487263 = (64702786, 1410603081) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 431 64702786 1410603081 = (90847226, 2558114959) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 403 90847226 2558114959 = (114650171, 4150427564) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 375 114650171 4150427564 = (135761167, 6125677744) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 347 135761167 6125677744 = (154073293, 8349357692) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 319 154073293 8349357692 = (169582619, 10665184296) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 291 169582619 10665184296 = (182289145, 12916200756) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 263 182289145 12916200756 = (192192871, 14945450272) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 235 192192871 14945450272 = (199294207, 16596077723) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 207 199294207 16596077723 = (203681653, 17735336230) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 179 203681653 17735336230 = (205778643, 18337132117) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 151 205778643 18337132117 = (206331545, 18511460465) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 123 206331545 18511460465 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 95 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 67 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 39 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 28 11 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 363 118 118 54 481 8 59 cML_o6 rIL_o6 3575 11 0 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 363 118 118 54 481 8 = (206346063, 18516464743) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 118 + 481 = 28 + 571 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 571 = 28 + 543 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 543 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  exact hPK_o6_21
private theorem row_o6_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 6) = true := by
  change rowCheck 2341 2600 1 ⟨267, 363, 118, 118, 54, 8, 134968⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1980, 2035, 2090, 2144, 2197, 2249, 2300, 2350, 2399, 2447, 2494, 2540, 2585, 2629, 2672, 2714, 2755, 2795, 2834, 2872, 2909, 2945, 2980, 3014, 3047, 3079, 3110, 3140, 3169, 3197, 3224, 3250, 3275, 3299, 3322, 3344, 3365, 3385, 3404, 3422, 3439, 3455, 3470, 3484, 3497, 3509, 3520, 3530, 3539, 3547, 3554, 3560, 3565, 3569, 3572, 3574]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552]
private theorem hMF_o7 : cFastB 118 118 54 481 118 118 = 3575 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3575 = 59 := by decide +kernel
private theorem hML_o7 : buildCMid 118 118 54 481 (nmin (363 + 1) 118) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 3575 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 363 118 118 54 = (1090375, 228989475, 83158350) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 267 118 118 54 50 314 0 = 399464 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 267 118 118 54 50 264 399464 = 2977214 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 267 118 118 54 50 214 2977214 = 10198698 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 267 118 118 54 50 164 10198698 = 24500609 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 267 118 118 54 50 114 24500609 = 47467944 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 267 118 118 54 50 64 47467944 = 74117994 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 267 118 118 54 50 14 74117994 = 83995704 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 267 118 118 54 14 0 83995704 = 84139764 := by decide +kernel
private theorem hTR_o7 : triRankFastB 267 363 118 118 54 = 84139764 := by
  apply triRankFastB_of_chunk
  rw [show 363 + 1 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 571 0 0 = (732210, 8045816) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 543 732210 8045816 = (5227337, 69738387) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 515 5227337 69738387 = (16522989, 259777870) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 487 16522989 259777870 = (37092413, 672487263) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 459 37092413 672487263 = (64702786, 1410603081) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 431 64702786 1410603081 = (90847226, 2558114959) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 403 90847226 2558114959 = (114650171, 4150427564) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 375 114650171 4150427564 = (135761167, 6125677744) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 347 135761167 6125677744 = (154073293, 8349357692) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 319 154073293 8349357692 = (169582619, 10665184296) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 291 169582619 10665184296 = (182289145, 12916200756) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 263 182289145 12916200756 = (192192871, 14945450272) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 235 192192871 14945450272 = (199294207, 16596077723) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 207 199294207 16596077723 = (203681653, 17735336230) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 179 203681653 17735336230 = (205778643, 18337132117) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 151 205778643 18337132117 = (206331545, 18511460465) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 123 206331545 18511460465 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 95 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 67 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 39 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 28 11 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 363 118 118 54 481 8 59 cML_o7 rIL_o7 3575 11 0 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 363 118 118 54 481 8 = (206346063, 18516464743) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 118 + 481 = 28 + 571 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 571 = 28 + 543 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 543 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  exact hPK_o7_21
private theorem row_o7_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 7) = true := by
  change rowCheck 2341 2600 1 ⟨267, 363, 118, 118, 54, 8, 134968⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1980, 2035, 2090, 2144, 2197, 2249, 2300, 2350, 2399, 2447, 2494, 2540, 2585, 2629, 2672, 2714, 2755, 2795, 2834, 2872, 2909, 2945, 2980, 3014, 3047, 3079, 3110, 3140, 3169, 3197, 3224, 3250, 3275, 3299, 3322, 3344, 3365, 3385, 3404, 3422, 3439, 3455, 3470, 3484, 3497, 3509, 3520, 3530, 3539, 3547, 3554, 3560, 3565, 3569, 3572, 3574]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552]
private theorem hMF_o8 : cFastB 118 118 54 481 118 118 = 3575 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3575 = 59 := by decide +kernel
private theorem hML_o8 : buildCMid 118 118 54 481 (nmin (363 + 1) 118) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 3575 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 363 118 118 54 = (1090375, 228989475, 83158350) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 267 118 118 54 50 314 0 = 399464 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 267 118 118 54 50 264 399464 = 2977214 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 267 118 118 54 50 214 2977214 = 10198698 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 267 118 118 54 50 164 10198698 = 24500609 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 267 118 118 54 50 114 24500609 = 47467944 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 267 118 118 54 50 64 47467944 = 74117994 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 267 118 118 54 50 14 74117994 = 83995704 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 267 118 118 54 14 0 83995704 = 84139764 := by decide +kernel
private theorem hTR_o8 : triRankFastB 267 363 118 118 54 = 84139764 := by
  apply triRankFastB_of_chunk
  rw [show 363 + 1 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 571 0 0 = (732210, 8045816) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 543 732210 8045816 = (5227337, 69738387) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 515 5227337 69738387 = (16522989, 259777870) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 487 16522989 259777870 = (37092413, 672487263) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 459 37092413 672487263 = (64702786, 1410603081) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 431 64702786 1410603081 = (90847226, 2558114959) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 403 90847226 2558114959 = (114650171, 4150427564) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 375 114650171 4150427564 = (135761167, 6125677744) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 347 135761167 6125677744 = (154073293, 8349357692) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 319 154073293 8349357692 = (169582619, 10665184296) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 291 169582619 10665184296 = (182289145, 12916200756) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 263 182289145 12916200756 = (192192871, 14945450272) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 235 192192871 14945450272 = (199294207, 16596077723) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 207 199294207 16596077723 = (203681653, 17735336230) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 179 203681653 17735336230 = (205778643, 18337132117) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 151 205778643 18337132117 = (206331545, 18511460465) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 123 206331545 18511460465 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 95 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 67 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 39 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 28 11 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 363 118 118 54 481 8 59 cML_o8 rIL_o8 3575 11 0 206346063 18516464743 = (206346063, 18516464743) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 363 118 118 54 481 8 = (206346063, 18516464743) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 118 + 481 = 28 + 571 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 571 = 28 + 543 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 543 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  exact hPK_o8_21
private theorem row_o8_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 8) = true := by
  change rowCheck 2341 2600 1 ⟨267, 363, 118, 118, 54, 8, 134968⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1862, 1914, 1965, 2015, 2064, 2112, 2159, 2205, 2250, 2294, 2337, 2379, 2420, 2460, 2499, 2537, 2574, 2610, 2645, 2679, 2712, 2744, 2775, 2805, 2834, 2862, 2889, 2915, 2940, 2964, 2987, 3009, 3030, 3050, 3069, 3087, 3104, 3120, 3135, 3149, 3162, 3174, 3185, 3195, 3204, 3212, 3219, 3225, 3230, 3234, 3237, 3239]
private def rIL_o9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183]
private theorem hMF_o9 : cFastB 112 112 53 456 112 112 = 3240 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3240 = 56 := by decide +kernel
private theorem hML_o9 : buildCMid 112 112 53 456 (nmin (344 + 1) 112) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 2 3240 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 344 112 112 53 = (936360, 186392610, 67909005) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 253 112 112 53 50 295 0 = 378531 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 253 112 112 53 50 245 378531 = 2858381 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 253 112 112 53 50 195 2858381 = 9791942 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 253 112 112 53 50 145 9791942 = 23450431 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 253 112 112 53 50 95 23450431 = 44928215 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 253 112 112 53 50 45 44928215 = 64881611 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 253 112 112 53 45 0 64881611 = 68448911 := by decide +kernel
private theorem hTR_o9 : triRankFastB 253 344 112 112 53 = 68448911 := by
  apply triRankFastB_of_chunk
  rw [show 344 + 1 = 50 + 295 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 295 = 50 + 245 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 245 = 50 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 195 = 50 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 145 = 50 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 95 = 50 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 540 0 0 = (704455, 3514366) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 512 704455 3514366 = (5021495, 36871266) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 484 5021495 36871266 = (15846040, 154119513) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 456 15846040 154119513 = (35505806, 430978829) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 428 35505806 430978829 = (59806481, 954172515) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 400 59806481 954172515 = (82652054, 1804069105) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 372 82652054 1804069105 = (103487688, 3031246130) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 344 103487688 3031246130 = (121915642, 4600494470) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 316 121915642 4600494470 = (137810010, 6395748518) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 288 137810010 6395748518 = (151164218, 8275856454) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 260 151164218 8275856454 = (161978266, 10098569318) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 232 161978266 10098569318 = (170252154, 11721638150) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 204 170252154 11721638150 = (175994538, 13004890610) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 176 175994538 13004890610 = (179358199, 13847157101) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 148 179358199 13847157101 = (180793024, 14245409031) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 120 180793024 14245409031 = (181056357, 14325835497) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 92 181056357 14325835497 = (181056584, 14325912277) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 64 181056584 14325912277 = (181056584, 14325912277) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 36 181056584 14325912277 = (181056584, 14325912277) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 28 8 181056584 14325912277 = (181056584, 14325912277) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 344 112 112 53 456 2 56 cML_o9 rIL_o9 3240 8 0 181056584 14325912277 = (181056584, 14325912277) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 344 112 112 53 456 2 = (181056584, 14325912277) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 112 + 456 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  exact hPK_o9_20
private theorem row_o9_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 9) = true := by
  change rowCheck 2341 2600 1 ⟨253, 344, 112, 112, 53, 2, 1193⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem hMF_h0 : cFastB 30 30 14 118 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 118 (nmin (88 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 88 30 30 14 = (18870, 966365, 362820) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 65 30 30 14 80 9 0 = 347844 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 65 30 30 14 9 0 347844 = 357579 := by decide +kernel
private theorem hTR_h0 : triRankFastB 65 88 30 30 14 = 357579 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 88 30 30 14 118 2 15 cML_h0 rIL_h0 255 40 108 0 0 = (356442, 2445579) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 88 30 30 14 118 2 15 cML_h0 rIL_h0 255 40 68 356442 2445579 = (796710, 14681759) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 88 30 30 14 118 2 15 cML_h0 rIL_h0 255 40 28 796710 14681759 = (872197, 19172172) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 88 30 30 14 118 2 15 cML_h0 rIL_h0 255 28 0 872197 19172172 = (872197, 19172172) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 88 30 30 14 118 2 = (872197, 19172172) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 118 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell9.lo cell9.hi 2 (cell9.h0) = true := by
  change rowCheck 2341 2600 2 ⟨65, 88, 30, 30, 14, 2, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window9_ok : windowCheck cell9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_z0 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z0 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 8 896 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 40 260 0 0 = (942851, 11328056) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 40 220 942851 11328056 = (5259178, 95806836) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 40 180 5259178 95806836 = (9007333, 284050780) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 40 140 9007333 284050780 = (11324133, 491116780) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 40 100 11324133 491116780 = (12225689, 605232206) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 40 60 12225689 605232206 = (12279611, 613797238) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 40 20 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 184 58 58 27 242 8 29 cML_z0 rIL_z0 896 20 0 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v0 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v0 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 43 896 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 135 58 58 27 80 105 0 = 741509 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 135 58 58 27 80 25 741509 = 5141724 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 135 58 58 27 25 0 5141724 = 5483949 := by decide +kernel
private theorem hTR_v0 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 40 260 0 0 = (734601, 34545726) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 40 220 734601 34545726 = (3895006, 212413778) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 40 180 3895006 212413778 = (6190206, 420203978) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 40 140 6190206 420203978 = (7059951, 531758844) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 40 100 7059951 531758844 = (7088827, 536447650) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 40 60 7088827 536447650 = (7088827, 536447650) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 40 20 7088827 536447650 = (7088827, 536447650) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 184 58 58 27 242 43 29 cML_v0 rIL_v0 896 20 0 7088827 536447650 = (7088827, 536447650) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 184 58 58 27 242 43 = (7088827, 536447650) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof9stage0 :
    skewCheck cell9.lo cell9.hi 25000 8 ⟨135, 184, 58, 58, 27, 43, 131⟩ = true := by
  change skewCheck 2341 2600 25000 8 ⟨135, 184, 58, 58, 27, 43, 131⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794]
private theorem hMF_z1 : cFastB 55 55 24 228 55 55 = 800 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_z1 : buildCMid 55 55 24 228 (nmin (173 + 1) 55) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 11 800 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 40 243 0 0 = (859551, 12909363) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 40 203 859551 12909363 = (4430972, 100008282) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 40 163 4430972 100008282 = (7208957, 262133679) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 40 123 7208957 262133679 = (8706957, 407777879) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 40 83 8706957 407777879 = (9034803, 451034823) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 40 43 9034803 451034823 = (9034852, 451043142) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 40 3 9034852 451043142 = (9034852, 451043142) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 173 55 55 24 228 11 28 cML_z1 rIL_z1 800 3 0 9034852 451043142 = (9034852, 451043142) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 173 55 55 24 228 11 = (9034852, 451043142) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem hMF_v1 : cFastB 55 55 24 228 55 55 = 800 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_v1 : buildCMid 55 55 24 228 (nmin (173 + 1) 55) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 33 800 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 173 55 55 24 = (117200, 11694400, 4138700) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 127 55 55 24 80 94 0 = 714755 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 127 55 55 24 80 14 714755 = 4259281 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 127 55 55 24 14 0 4259281 = 4324941 := by decide +kernel
private theorem hTR_v1 : triRankFastB 127 173 55 55 24 = 4324941 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 40 243 0 0 = (728651, 26979727) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 40 203 728651 26979727 = (3619441, 164667811) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 40 163 3619441 164667811 = (5596081, 329126691) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 40 123 5596081 329126691 = (6302721, 414322795) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 40 83 6302721 414322795 = (6317649, 416634489) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 40 43 6317649 416634489 = (6317649, 416634489) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 40 3 6317649 416634489 = (6317649, 416634489) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 173 55 55 24 228 33 28 cML_v1 rIL_v1 800 3 0 6317649 416634489 = (6317649, 416634489) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 173 55 55 24 228 33 = (6317649, 416634489) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof9stage1 :
    skewCheck cell9.lo cell9.hi 25000 11 ⟨127, 173, 55, 55, 24, 33, 135⟩ = true := by
  change skewCheck 2341 2600 25000 11 ⟨127, 173, 55, 55, 24, 33, 135⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688]
private theorem hMF_z2 : cFastB 51 51 23 216 51 51 = 696 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_z2 : buildCMid 51 51 23 216 (nmin (165 + 1) 51) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 13 696 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 165 51 51 23 216 13 26 cML_z2 rIL_z2 696 40 227 0 0 = (800051, 13618575) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 165 51 51 23 216 13 26 cML_z2 rIL_z2 696 40 187 800051 13618575 = (3741461, 97852341) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 165 51 51 23 216 13 26 cML_z2 rIL_z2 696 40 147 3741461 97852341 = (5800821, 231752341) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 165 51 51 23 216 13 26 cML_z2 rIL_z2 696 40 107 5800821 231752341 = (6746837, 329425850) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 165 51 51 23 216 13 26 cML_z2 rIL_z2 696 40 67 6746837 329425850 = (6840371, 342130842) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 165 51 51 23 216 13 26 cML_z2 rIL_z2 696 40 27 6840371 342130842 = (6840371, 342130842) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 165 51 51 23 216 13 26 cML_z2 rIL_z2 696 27 0 6840371 342130842 = (6840371, 342130842) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 165 51 51 23 216 13 = (6840371, 342130842) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 51 + 216 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672]
private theorem hMF_v2 : cFastB 51 51 23 216 51 51 = 696 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_v2 : buildCMid 51 51 23 216 (nmin (165 + 1) 51) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 27 696 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 165 51 51 23 = (97788, 9273272, 3212936) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 121 51 51 23 80 86 0 = 640379 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 121 51 51 23 80 6 640379 = 3444724 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 121 51 51 23 6 0 3444724 = 3451290 := by decide +kernel
private theorem hTR_v2 : triRankFastB 121 165 51 51 23 = 3451290 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 165 51 51 23 216 27 26 cML_v2 rIL_v2 696 40 227 0 0 = (716751, 22239243) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 165 51 51 23 216 27 26 cML_v2 rIL_v2 696 40 187 716751 22239243 = (3263713, 133028946) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 165 51 51 23 216 27 26 cML_v2 rIL_v2 696 40 147 3263713 133028946 = (4887113, 263660146) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 165 51 51 23 216 27 26 cML_v2 rIL_v2 696 40 107 4887113 263660146 = (5411554, 325082630) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 165 51 51 23 216 27 26 cML_v2 rIL_v2 696 40 67 5411554 325082630 = (5415865, 325738084) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 165 51 51 23 216 27 26 cML_v2 rIL_v2 696 40 27 5415865 325738084 = (5415865, 325738084) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 165 51 51 23 216 27 26 cML_v2 rIL_v2 696 27 0 5415865 325738084 = (5415865, 325738084) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 165 51 51 23 216 27 = (5415865, 325738084) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 51 + 216 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof9stage2 :
    skewCheck cell9.lo cell9.hi 25000 13 ⟨121, 165, 51, 51, 23, 27, 139⟩ = true := by
  change skewCheck 2341 2600 25000 13 ⟨121, 165, 51, 51, 23, 27, 139⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615]
private theorem hMF_z3 : cFastB 48 48 22 203 48 48 = 621 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_z3 : buildCMid 48 48 22 203 (nmin (155 + 1) 48) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 14 621 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 155 48 48 22 203 14 24 cML_z3 rIL_z3 621 40 211 0 0 = (734601, 13242297) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 155 48 48 22 203 14 24 cML_z3 rIL_z3 621 40 171 734601 13242297 = (3138950, 88832994) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 155 48 48 22 203 14 24 cML_z3 rIL_z3 621 40 131 3138950 88832994 = (4660090, 193709134) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 155 48 48 22 203 14 24 cML_z3 rIL_z3 621 40 91 4660090 193709134 = (5195760, 250375490) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 155 48 48 22 203 14 24 cML_z3 rIL_z3 621 40 51 5195760 250375490 = (5206806, 251905631) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 155 48 48 22 203 14 24 cML_z3 rIL_z3 621 40 11 5206806 251905631 = (5206806, 251905631) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 155 48 48 22 203 14 24 cML_z3 rIL_z3 621 11 0 5206806 251905631 = (5206806, 251905631) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 155 48 48 22 203 14 = (5206806, 251905631) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616]
private theorem hMF_v3 : cFastB 48 48 22 203 48 48 = 621 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_v3 : buildCMid 48 48 22 203 (nmin (155 + 1) 48) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 23 621 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 155 48 48 22 = (81972, 7303995, 2536854) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 114 48 48 22 80 76 0 = 621232 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 114 48 48 22 76 0 621232 = 2736796 := by decide +kernel
private theorem hTR_v3 : triRankFastB 114 155 48 48 22 = 2736796 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  exact hTR_v3_1
private theorem hPK_v3_0 : pluckerChunk 155 48 48 22 203 23 24 cML_v3 rIL_v3 621 40 211 0 0 = (681051, 18409305) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 155 48 48 22 203 23 24 cML_v3 rIL_v3 621 40 171 681051 18409305 = (2852141, 107493990) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 155 48 48 22 203 23 24 cML_v3 rIL_v3 621 40 131 2852141 107493990 = (4124401, 207675450) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 155 48 48 22 203 23 24 cML_v3 rIL_v3 621 40 91 4124401 207675450 = (4441462, 243756666) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 155 48 48 22 203 23 24 cML_v3 rIL_v3 621 40 51 4441462 243756666 = (4441467, 243757436) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 155 48 48 22 203 23 24 cML_v3 rIL_v3 621 40 11 4441467 243757436 = (4441467, 243757436) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 155 48 48 22 203 23 24 cML_v3 rIL_v3 621 11 0 4441467 243757436 = (4441467, 243757436) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 155 48 48 22 203 23 = (4441467, 243757436) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof9stage3 :
    skewCheck cell9.lo cell9.hi 25000 14 ⟨114, 155, 48, 48, 22, 23, 143⟩ = true := by
  change skewCheck 2341 2600 25000 14 ⟨114, 155, 48, 48, 22, 23, 143⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_z4 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_z4 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 15 567 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 150 46 46 20 196 15 23 cML_z4 rIL_z4 567 40 202 0 0 = (698901, 13299564) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 150 46 46 20 196 15 23 cML_z4 rIL_z4 567 40 162 698901 13299564 = (2774777, 83628526) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 150 46 46 20 196 15 23 cML_z4 rIL_z4 567 40 122 2774777 83628526 = (3999037, 171749586) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 150 46 46 20 196 15 23 cML_z4 rIL_z4 567 40 82 3999037 171749586 = (4340181, 208419061) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 150 46 46 20 196 15 23 cML_z4 rIL_z4 567 40 42 4340181 208419061 = (4340747, 208499921) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 150 46 46 20 196 15 23 cML_z4 rIL_z4 567 40 2 4340747 208499921 = (4340747, 208499921) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 150 46 46 20 196 15 23 cML_z4 rIL_z4 567 2 0 4340747 208499921 = (4340747, 208499921) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 150 46 46 20 196 15 = (4340747, 208499921) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537]
private theorem hMF_v4 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_v4 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 22 567 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 150 46 46 20 = (72576, 6250230, 2142700) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 110 46 46 20 80 71 0 = 577941 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 110 46 46 20 71 0 577941 = 2333817 := by decide +kernel
private theorem hTR_v4 : triRankFastB 110 150 46 46 20 = 2333817 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 150 46 46 20 196 22 23 cML_v4 rIL_v4 567 40 202 0 0 = (657251, 17110098) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 150 46 46 20 196 22 23 cML_v4 rIL_v4 567 40 162 657251 17110098 = (2566988, 95891507) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 150 46 46 20 196 22 23 cML_v4 rIL_v4 567 40 122 2566988 95891507 = (3618488, 179328927) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 150 46 46 20 196 22 23 cML_v4 rIL_v4 567 40 82 3618488 179328927 = (3827563, 203007841) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 150 46 46 20 196 22 23 cML_v4 rIL_v4 567 40 42 3827563 203007841 = (3827563, 203007841) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 150 46 46 20 196 22 23 cML_v4 rIL_v4 567 40 2 3827563 203007841 = (3827563, 203007841) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 150 46 46 20 196 22 23 cML_v4 rIL_v4 567 2 0 3827563 203007841 = (3827563, 203007841) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 150 46 46 20 196 22 = (3827563, 203007841) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof9stage4 :
    skewCheck cell9.lo cell9.hi 25000 15 ⟨110, 150, 46, 46, 20, 22, 160⟩ = true := by
  change skewCheck 2341 2600 25000 15 ⟨110, 150, 46, 46, 20, 22, 160⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem hMF_z5 : cFastB 50 50 20 212 50 50 = 651 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_z5 : buildCMid 50 50 20 212 (nmin (162 + 1) 50) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 20 651 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 162 50 50 20 212 20 25 cML_z5 rIL_z5 651 40 222 0 0 = (740551, 17792542) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 162 50 50 20 212 20 25 cML_z5 rIL_z5 651 40 182 740551 17792542 = (3246210, 110830844) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 162 50 50 20 212 20 25 cML_z5 rIL_z5 651 40 142 3246210 110830844 = (4856910, 230849064) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 162 50 50 20 212 20 25 cML_z5 rIL_z5 651 40 102 4856910 230849064 = (5432571, 295139231) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 162 50 50 20 212 20 25 cML_z5 rIL_z5 651 40 62 5432571 295139231 = (5443923, 296788645) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 162 50 50 20 212 20 25 cML_z5 rIL_z5 651 40 22 5443923 296788645 = (5443923, 296788645) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 162 50 50 20 212 20 25 cML_z5 rIL_z5 651 22 0 5443923 296788645 = (5443923, 296788645) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 162 50 50 20 212 20 = (5443923, 296788645) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 50 + 212 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem hMF_v5 : cFastB 50 50 20 212 50 50 = 651 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_v5 : buildCMid 50 50 20 212 (nmin (162 + 1) 50) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 19 651 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 162 50 50 20 = (89838, 8361878, 2855860) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 119 50 50 20 80 83 0 = 616190 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 119 50 50 20 80 3 616190 = 3126919 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 119 50 50 20 3 0 3126919 = 3128094 := by decide +kernel
private theorem hTR_v5 : triRankFastB 119 162 50 50 20 = 3128094 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 162 50 50 20 212 19 25 cML_v5 rIL_v5 651 40 222 0 0 = (746501, 17188680) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 162 50 50 20 212 19 25 cML_v5 rIL_v5 651 40 182 746501 17188680 = (3278476, 108551278) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 162 50 50 20 212 19 25 cML_v5 rIL_v5 651 40 142 3278476 108551278 = (4917416, 228926578) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 162 50 50 20 212 19 25 cML_v5 rIL_v5 651 40 102 4917416 228926578 = (5519976, 295660025) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 162 50 50 20 212 19 25 cML_v5 rIL_v5 651 40 62 5519976 295660025 = (5534752, 297789085) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 162 50 50 20 212 19 25 cML_v5 rIL_v5 651 40 22 5534752 297789085 = (5534752, 297789085) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 162 50 50 20 212 19 25 cML_v5 rIL_v5 651 22 0 5534752 297789085 = (5534752, 297789085) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 162 50 50 20 212 19 = (5534752, 297789085) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 50 + 212 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof9stage5 :
    skewCheck cell9.lo cell9.hi 25000 20 ⟨119, 162, 50, 50, 20, 19, 159⟩ = true := by
  change skewCheck 2341 2600 25000 20 ⟨119, 162, 50, 50, 20, 19, 159⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem hMF_z6 : cFastB 46 46 19 196 46 46 = 560 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_z6 : buildCMid 46 46 19 196 (nmin (150 + 1) 46) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 19 560 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 150 46 46 19 196 19 23 cML_z6 rIL_z6 560 40 202 0 0 = (675101, 15548412) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 150 46 46 19 196 19 23 cML_z6 rIL_z6 560 40 162 675101 15548412 = (2628609, 90357940) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 150 46 46 19 196 19 23 cML_z6 rIL_z6 560 40 122 2628609 90357940 = (3734649, 174941700) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 150 46 46 19 196 19 23 cML_z6 rIL_z6 560 40 82 3734649 174941700 = (3988564, 203131431) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 150 46 46 19 196 19 23 cML_z6 rIL_z6 560 40 42 3988564 203131431 = (3988564, 203131431) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 150 46 46 19 196 19 23 cML_z6 rIL_z6 560 40 2 3988564 203131431 = (3988564, 203131431) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 150 46 46 19 196 19 23 cML_z6 rIL_z6 560 2 0 3988564 203131431 = (3988564, 203131431) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 150 46 46 19 196 19 = (3988564, 203131431) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem hMF_v6 : cFastB 46 46 19 196 46 46 = 560 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_v6 : buildCMid 46 46 19 196 (nmin (150 + 1) 46) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 16 560 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 150 46 46 19 = (71680, 6172740, 2104200) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 110 46 46 19 80 71 0 = 570955 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 110 46 46 19 71 0 570955 = 2305481 := by decide +kernel
private theorem hTR_v6 : triRankFastB 110 150 46 46 19 = 2305481 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 150 46 46 19 196 16 23 cML_v6 rIL_v6 560 40 202 0 0 = (692951, 13879626) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 150 46 46 19 196 16 23 cML_v6 rIL_v6 560 40 162 692951 13879626 = (2717540, 84950322) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 150 46 46 19 196 16 23 cML_v6 rIL_v6 560 40 122 2717540 84950322 = (3897700, 171410482) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 150 46 46 19 196 16 23 cML_v6 rIL_v6 560 40 82 3897700 171410482 = (4210091, 205313584) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 150 46 46 19 196 16 23 cML_v6 rIL_v6 560 40 42 4210091 205313584 = (4210256, 205337530) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 150 46 46 19 196 16 23 cML_v6 rIL_v6 560 40 2 4210256 205337530 = (4210256, 205337530) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 150 46 46 19 196 16 23 cML_v6 rIL_v6 560 2 0 4210256 205337530 = (4210256, 205337530) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 150 46 46 19 196 16 = (4210256, 205337530) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof9stage6 :
    skewCheck cell9.lo cell9.hi 25000 19 ⟨110, 150, 46, 46, 19, 16, 152⟩ = true := by
  change skewCheck 2341 2600 25000 19 ⟨110, 150, 46, 46, 19, 16, 152⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471]
private theorem hMF_z7 : cFastB 43 43 17 183 43 43 = 486 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem hML_z7 : buildCMid 43 43 17 183 (nmin (140 + 1) 43) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 17 486 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 140 43 43 17 183 17 22 cML_z7 rIL_z7 486 40 186 0 0 = (626069, 13182345) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 140 43 43 17 183 17 22 cML_z7 rIL_z7 486 40 146 626069 13182345 = (2172739, 72354015) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 140 43 43 17 183 17 22 cML_z7 rIL_z7 486 40 106 2172739 72354015 = (2953659, 132184595) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 140 43 43 17 183 17 22 cML_z7 rIL_z7 486 40 66 2953659 132184595 = (3061934, 144013034) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 140 43 43 17 183 17 22 cML_z7 rIL_z7 486 40 26 3061934 144013034 = (3061934, 144013034) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 140 43 43 17 183 17 22 cML_z7 rIL_z7 486 26 0 3061934 144013034 = (3061934, 144013034) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 140 43 43 17 183 17 = (3061934, 144013034) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 43 + 183 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469]
private theorem hMF_v7 : cFastB 43 43 17 183 43 43 = 486 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem hML_v7 : buildCMid 43 43 17 183 (nmin (140 + 1) 43) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 14 486 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 140 43 43 17 = (58077, 4668435, 1583949) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 103 43 43 17 80 61 0 = 541392 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 103 43 43 17 61 0 541392 = 1757688 := by decide +kernel
private theorem hTR_v7 : triRankFastB 103 140 43 43 17 = 1757688 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 140 43 43 17 183 14 22 cML_v7 rIL_v7 486 40 186 0 0 = (643880, 11624613) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 140 43 43 17 183 14 22 cML_v7 rIL_v7 486 40 146 643880 11624613 = (2254500, 68003055) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 140 43 43 17 183 14 22 cML_v7 rIL_v7 486 40 106 2254500 68003055 = (3101060, 130137595) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 140 43 43 17 183 14 22 cML_v7 rIL_v7 486 40 66 3101060 130137595 = (3246299, 145615013) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 140 43 43 17 183 14 22 cML_v7 rIL_v7 486 40 26 3246299 145615013 = (3246299, 145615013) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 140 43 43 17 183 14 22 cML_v7 rIL_v7 486 26 0 3246299 145615013 = (3246299, 145615013) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 140 43 43 17 183 14 = (3246299, 145615013) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 43 + 183 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof9stage7 :
    skewCheck cell9.lo cell9.hi 25000 17 ⟨103, 140, 43, 43, 17, 14, 149⟩ = true := by
  change skewCheck 2341 2600 25000 17 ⟨103, 140, 43, 43, 17, 14, 149⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492]
private theorem hMF_z8 : cFastB 43 43 20 184 43 43 = 504 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_z8 : buildCMid 43 43 20 184 (nmin (141 + 1) 43) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 20 504 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 141 43 43 20 184 20 22 cML_z8 rIL_z8 504 40 187 0 0 = (615601, 14797123) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 141 43 43 20 184 20 22 cML_z8 rIL_z8 504 40 147 615601 14797123 = (2181872, 79053981) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 141 43 43 20 184 20 22 cML_z8 rIL_z8 504 40 107 2181872 79053981 = (2954712, 140331375) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 141 43 43 20 184 20 22 cML_z8 rIL_z8 504 40 67 2954712 140331375 = (3049037, 150856380) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 141 43 43 20 184 20 22 cML_z8 rIL_z8 504 40 27 3049037 150856380 = (3049037, 150856380) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 141 43 43 20 184 20 22 cML_z8 rIL_z8 504 27 0 3049037 150856380 = (3049037, 150856380) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 141 43 43 20 184 20 = (3049037, 150856380) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 43 + 184 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483]
private theorem hMF_v8 : cFastB 43 43 20 184 43 43 = 504 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_v8 : buildCMid 43 43 20 184 (nmin (141 + 1) 43) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 13 504 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 141 43 43 20 = (60732, 4913160, 1684858) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 103 43 43 20 80 62 0 = 539972 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 103 43 43 20 62 0 539972 = 1821729 := by decide +kernel
private theorem hTR_v8 : triRankFastB 103 141 43 43 20 = 1821729 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 141 43 43 20 184 13 22 cML_v8 rIL_v8 504 40 187 0 0 = (657251, 11194839) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 141 43 43 20 184 13 22 cML_v8 rIL_v8 504 40 147 657251 11194839 = (2376731, 68806017) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 141 43 43 20 184 13 22 cML_v8 rIL_v8 504 40 107 2376731 68806017 = (3306611, 135647617) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 141 43 43 20 184 13 22 cML_v8 rIL_v8 504 40 67 3306611 135647617 = (3490627, 155055307) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 141 43 43 20 184 13 22 cML_v8 rIL_v8 504 40 27 3490627 155055307 = (3490627, 155055307) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 141 43 43 20 184 13 22 cML_v8 rIL_v8 504 27 0 3490627 155055307 = (3490627, 155055307) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 141 43 43 20 184 13 = (3490627, 155055307) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 43 + 184 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem proof9stage8 :
    skewCheck cell9.lo cell9.hi 25000 20 ⟨103, 141, 43, 43, 20, 13, 153⟩ = true := by
  change skewCheck 2341 2600 25000 20 ⟨103, 141, 43, 43, 20, 13, 153⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)


end Koala7039
