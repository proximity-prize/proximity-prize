import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell19 : WindowCert :=
  { lo := 3266, hi := 3322
    ones := ![
    ⟨195, 265, 86, 86, 40, 2, 88253⟩,
    ⟨216, 293, 95, 95, 44, 3, 63376⟩,
    ⟨216, 293, 95, 95, 44, 3, 63376⟩,
    ⟨216, 293, 95, 95, 44, 3, 63376⟩,
    ⟨216, 293, 95, 95, 44, 3, 63376⟩,
    ⟨216, 293, 95, 95, 44, 3, 63376⟩,
    ⟨292, 397, 128, 128, 60, 7, 86331⟩,
    ⟨309, 420, 137, 137, 63, 8, 115972⟩,
    ⟨327, 445, 144, 144, 67, 9, 213787⟩,
    ⟨334, 454, 147, 147, 68, 4, 1982⟩]
    h0 := ⟨59, 80, 28, 27, 12, 1, 62⟩
    h1 := ⟨59, 80, 28, 27, 12, 1, 62⟩
    mI := 0
    skI := ⟨59, 203, 66, 66, 31, 164, 1⟩
    mT := 0
    skT := ⟨59, 203, 66, 66, 31, 164, 1⟩
    mU := 0
    skU := ⟨59, 203, 66, 66, 31, 164, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337, 2339]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334]
private theorem hMF_o4 : cFastB 95 95 44 388 95 95 = 2340 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2340 = 48 := by decide +kernel
private theorem hML_o4 : buildCMid 95 95 44 388 (nmin (293 + 1) 95) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 2340 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 293 95 95 44 = (576810, 97741020, 35424660) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 216 95 95 44 80 214 0 = 1257434 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 216 95 95 44 80 134 1257434 = 10251791 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 216 95 95 44 80 54 10251791 = 31308554 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 216 95 95 44 54 0 31308554 = 36166326 := by decide +kernel
private theorem hTR_o4 : triRankFastB 216 293 95 95 44 = 36166326 := by
  apply triRankFastB_of_chunk
  rw [show 293 + 1 = 80 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 214 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 443 0 0 = (1621151, 11343547) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 403 1621151 11343547 = (11461591, 119215217) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 363 11461591 119215217 = (31755540, 486095133) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 323 31755540 486095133 = (50929450, 1276585803) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 283 50929450 1276585803 = (66667113, 2492689648) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 243 66667113 2492689648 = (78666953, 3894739968) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 203 78666953 3894739968 = (86922793, 5184121488) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 163 86922793 5184121488 = (91464783, 6067859420) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 123 91464783 6067859420 = (92888713, 6397299029) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 83 92888713 6397299029 = (92951128, 6413933614) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 43 92951128 6413933614 = (92951128, 6413933614) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 40 3 92951128 6413933614 = (92951128, 6413933614) := by decide +kernel
private theorem hPK_o4_12 : pluckerChunk 293 95 95 44 388 3 48 cML_o4 rIL_o4 2340 3 0 92951128 6413933614 = (92951128, 6413933614) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 293 95 95 44 388 3 = (92951128, 6413933614) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 95 + 388 = 40 + 443 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 443 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_11]
  exact hPK_o4_12
private theorem row_o4_ok : rowCheck cell19.lo cell19.hi 1 (cell19.ones 4) = true := by
  change rowCheck 3266 3322 1 ⟨216, 293, 95, 95, 44, 3, 63376⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883]
private theorem hMF_o0 : cFastB 86 86 40 351 86 86 = 1927 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o0 : buildCMid 86 86 40 351 (nmin (265 + 1) 86) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 2 1927 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 265 86 86 40 = (429721, 65864860, 23888035) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 195 86 86 40 80 186 0 = 1133471 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 195 86 86 40 80 106 1133471 = 9269276 := by decide +kernel
private theorem hTR_o0_2 : triRankChunk 195 86 86 40 80 26 9269276 = 23693576 := by decide +kernel
private theorem hTR_o0_3 : triRankChunk 195 86 86 40 26 0 23693576 = 24270971 := by decide +kernel
private theorem hTR_o0 : triRankFastB 195 265 86 86 40 = 24270971 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_2]
  exact hTR_o0_3
private theorem hPK_o0_0 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 397 0 0 = (1460501, 8762843) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 357 1460501 8762843 = (10243891, 96430123) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 317 10243891 96430123 = (25790941, 397791368) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 277 25790941 397791368 = (39322899, 1029688745) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 237 39322899 1029688745 = (49877013, 1924240847) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 197 49877013 1924240847 = (57347993, 2852238127) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 157 57347993 2852238127 = (61739173, 3567664481) := by decide +kernel
private theorem hPK_o0_7 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 117 61739173 3567664481 = (63332813, 3886092277) := by decide +kernel
private theorem hPK_o0_8 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 77 63332813 3886092277 = (63452049, 3913968227) := by decide +kernel
private theorem hPK_o0_9 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 40 37 63452049 3913968227 = (63452049, 3913968227) := by decide +kernel
private theorem hPK_o0_10 : pluckerChunk 265 86 86 40 351 2 43 cML_o0 rIL_o0 1927 37 0 63452049 3913968227 = (63452049, 3913968227) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 265 86 86 40 351 2 = (63452049, 3913968227) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 86 + 351 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_6]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_7]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_8]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_9]
  exact hPK_o0_10
private theorem row_o0_ok : rowCheck cell19.lo cell19.hi 1 (cell19.ones 0) = true := by
  change rowCheck 3266 3322 1 ⟨195, 265, 86, 86, 40, 2, 88253⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2196, 2257, 2318, 2379, 2439, 2498, 2556, 2613, 2669, 2724, 2778, 2831, 2883, 2934, 2984, 3033, 3081, 3128, 3174, 3219, 3263, 3306, 3348, 3389, 3429, 3468, 3506, 3543, 3579, 3614, 3648, 3681, 3713, 3744, 3774, 3803, 3831, 3858, 3884, 3909, 3933, 3956, 3978, 3999, 4019, 4038, 4056, 4073, 4089, 4104, 4118, 4131, 4143, 4154, 4164, 4173, 4181, 4188, 4194, 4199, 4203, 4206, 4208]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206]
private theorem hMF_o6 : cFastB 128 128 60 525 128 128 = 4209 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 4209 = 64 := by decide +kernel
private theorem hML_o6 : buildCMid 128 128 60 525 (nmin (397 + 1) 128) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 4209 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 397 128 128 60 = (1405806, 322551103, 116539524) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 292 128 128 60 50 348 0 = 422064 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 292 128 128 60 50 298 422064 = 3143828 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 292 128 128 60 50 248 3143828 = 10828925 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 292 128 128 60 50 198 10828925 = 26171080 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 292 128 128 60 50 148 26171080 = 51341800 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 292 128 128 60 50 98 51341800 = 86086795 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 292 128 128 60 50 48 86086795 = 113734874 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 292 128 128 60 48 0 113734874 = 118767174 := by decide +kernel
private theorem hTR_o6 : triRankFastB 292 397 128 128 60 = 118767174 := by
  apply triRankFastB_of_chunk
  rw [show 397 + 1 = 50 + 348 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 348 = 50 + 298 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 298 = 50 + 248 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 248 = 50 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 198 = 50 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 148 = 50 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 98 = 50 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 625 0 0 = (806935, 8059281) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 597 806935 8059281 = (5781527, 71328805) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 569 5781527 71328805 = (18345544, 269922641) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 541 18345544 269922641 = (41357319, 707727311) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 513 41357319 707727311 = (75718027, 1505149214) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 485 75718027 1505149214 = (110859262, 2774130237) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 457 110859262 2774130237 = (143632672, 4602655913) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 429 143632672 4602655913 = (173477808, 6999299538) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 401 173477808 6999299538 = (200094650, 9861339166) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 373 200094650 9861339166 = (223412644, 13019249320) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 345 223412644 13019249320 = (243430782, 16288419266) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 317 243430782 16288419266 = (260149064, 19484057068) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 289 260149064 19484057068 = (273567490, 22421370790) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 261 273567490 22421370790 = (283686061, 24915568758) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 233 283686061 24915568758 = (290544773, 26793423084) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 205 290544773 26793423084 = (294460188, 27971804834) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 177 294460188 27971804834 = (296079855, 28504370815) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 149 296079855 28504370815 = (296358686, 28604108778) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 121 296358686 28604108778 = (296358760, 28604137851) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 93 296358760 28604137851 = (296358760, 28604137851) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 65 296358760 28604137851 = (296358760, 28604137851) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 37 296358760 28604137851 = (296358760, 28604137851) := by decide +kernel
private theorem hPK_o6_22 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 28 9 296358760 28604137851 = (296358760, 28604137851) := by decide +kernel
private theorem hPK_o6_23 : pluckerChunk 397 128 128 60 525 7 64 cML_o6 rIL_o6 4209 9 0 296358760 28604137851 = (296358760, 28604137851) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 397 128 128 60 525 7 = (296358760, 28604137851) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 128 + 525 = 28 + 625 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 625 = 28 + 597 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 597 = 28 + 569 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 569 = 28 + 541 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 541 = 28 + 513 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 513 = 28 + 485 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 485 = 28 + 457 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 457 = 28 + 429 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 429 = 28 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 401 = 28 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 373 = 28 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 345 = 28 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 317 = 28 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 289 = 28 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 261 = 28 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 233 = 28 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 205 = 28 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 177 = 28 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 149 = 28 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 121 = 28 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 93 = 28 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  rw [show 65 = 28 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_21]
  rw [show 37 = 28 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_22]
  exact hPK_o6_23
private theorem row_o6_ok : rowCheck cell19.lo cell19.hi 1 (cell19.ones 6) = true := by
  change rowCheck 3266 3322 1 ⟨292, 397, 128, 128, 60, 7, 86331⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2144, 2208, 2272, 2336, 2400, 2464, 2528, 2592, 2656, 2720, 2784, 2847, 2909, 2970, 3030, 3089, 3147, 3204, 3260, 3315, 3369, 3422, 3474, 3525, 3575, 3624, 3672, 3719, 3765, 3810, 3854, 3897, 3939, 3980, 4020, 4059, 4097, 4134, 4170, 4205, 4239, 4272, 4304, 4335, 4365, 4394, 4422, 4449, 4475, 4500, 4524, 4547, 4569, 4590, 4610, 4629, 4647, 4664, 4680, 4695, 4709, 4722, 4734, 4745, 4755, 4764, 4772, 4779, 4785, 4790, 4794, 4797, 4799]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792]
private theorem hMF_o7 : cFastB 137 137 63 557 137 137 = 4800 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4800 = 69 := by decide +kernel
private theorem hML_o7 : buildCMid 137 137 63 557 (nmin (420 + 1) 137) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4800 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 420 137 137 63 = (1692000, 411327200, 149915200) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 309 137 137 63 50 371 0 = 492289 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 309 137 137 63 50 321 492289 = 3481637 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 309 137 137 63 50 271 3481637 = 11804959 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 309 137 137 63 50 221 11804959 = 28352265 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 309 137 137 63 50 171 28352265 = 55682365 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 309 137 137 63 50 121 55682365 = 94772017 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 309 137 137 63 50 71 94772017 = 135050093 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 309 137 137 63 50 21 135050093 = 150462491 := by decide +kernel
private theorem hTR_o7_8 : triRankChunk 309 137 137 63 21 0 150462491 = 150983165 := by decide +kernel
private theorem hTR_o7 : triRankFastB 309 420 137 137 63 = 150983165 := by
  apply triRankFastB_of_chunk
  rw [show 420 + 1 = 50 + 371 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 371 = 50 + 321 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 321 = 50 + 271 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 271 = 50 + 221 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 221 = 50 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 171 = 50 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 121 = 50 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  rw [show 71 = 50 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_7]
  exact hTR_o7_8
private theorem hPK_o7_0 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 666 0 0 = (853905, 9381896) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 638 853905 9381896 = (6129875, 81744126) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 610 6129875 81744126 = (19491150, 306176383) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 582 19491150 306176383 = (44037535, 797231124) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 554 44037535 797231124 = (82173436, 1688910856) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 526 82173436 1688910856 = (125158354, 3113013324) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 498 125158354 3113013324 = (165698401, 5178440141) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 470 165698401 5178440141 = (203131671, 7936511710) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 442 203131671 7936511710 = (237007575, 11320753205) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 414 237007575 11320753205 = (267139467, 15167270873) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 386 267139467 15167270873 = (293508159, 19269276893) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 358 293508159 19269276893 = (316113651, 23416032065) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 330 316113651 23416032065 = (334955943, 27396797189) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 302 334955943 27396797189 = (350035035, 31000833065) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 274 350035035 31000833065 = (361351183, 34017472685) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 246 361351183 34017472685 = (368984844, 36260818062) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 218 368984844 36260818062 = (373346677, 37661745103) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 190 373346677 37661745103 = (375172074, 38299449597) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 162 375172074 38299449597 = (375503755, 38425091928) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 134 375503755 38425091928 = (375504082, 38425227148) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 106 375504082 38425227148 = (375504082, 38425227148) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 78 375504082 38425227148 = (375504082, 38425227148) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 50 375504082 38425227148 = (375504082, 38425227148) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 28 22 375504082 38425227148 = (375504082, 38425227148) := by decide +kernel
private theorem hPK_o7_24 : pluckerChunk 420 137 137 63 557 8 69 cML_o7 rIL_o7 4800 22 0 375504082 38425227148 = (375504082, 38425227148) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 420 137 137 63 557 8 = (375504082, 38425227148) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 137 + 557 = 28 + 666 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 666 = 28 + 638 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 638 = 28 + 610 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 610 = 28 + 582 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 582 = 28 + 554 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 554 = 28 + 526 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 526 = 28 + 498 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 498 = 28 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 470 = 28 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 442 = 28 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 414 = 28 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 386 = 28 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 358 = 28 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 330 = 28 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 302 = 28 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 274 = 28 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 246 = 28 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 218 = 28 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 190 = 28 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 162 = 28 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 134 = 28 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 106 = 28 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 78 = 28 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  rw [show 50 = 28 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_23]
  exact hPK_o7_24
private theorem row_o7_ok : rowCheck cell19.lo cell19.hi 1 (cell19.ones 7) = true := by
  change rowCheck 3266 3322 1 ⟨309, 420, 137, 137, 63, 8, 115972⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3026, 3093, 3159, 3224, 3288, 3351, 3413, 3474, 3534, 3593, 3651, 3708, 3764, 3819, 3873, 3926, 3978, 4029, 4079, 4128, 4176, 4223, 4269, 4314, 4358, 4401, 4443, 4484, 4524, 4563, 4601, 4638, 4674, 4709, 4743, 4776, 4808, 4839, 4869, 4898, 4926, 4953, 4979, 5004, 5028, 5051, 5073, 5094, 5114, 5133, 5151, 5168, 5184, 5199, 5213, 5226, 5238, 5249, 5259, 5268, 5276, 5283, 5289, 5294, 5298, 5301, 5303]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267]
private theorem hMF_o8 : cFastB 144 144 67 589 144 144 = 5304 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 5304 = 72 := by decide +kernel
private theorem hML_o8 : buildCMid 144 144 67 589 (nmin (445 + 1) 144) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 5304 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 445 144 144 67 = (1983696, 510419390, 184952520) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 327 144 144 67 50 396 0 = 492545 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 327 144 144 67 50 346 492545 = 3522259 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 327 144 144 67 50 296 3522259 = 12056595 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 327 144 144 67 50 246 12056595 = 29136140 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 327 144 144 67 50 196 29136140 = 57619354 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 327 144 144 67 50 146 57619354 = 99123749 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 327 144 144 67 50 96 99123749 = 149590249 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 327 144 144 67 50 46 149590249 = 182178099 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 327 144 144 67 46 0 182178099 = 187250151 := by decide +kernel
private theorem hTR_o8 : triRankFastB 327 445 144 144 67 = 187250151 := by
  apply triRankFastB_of_chunk
  rw [show 445 + 1 = 50 + 396 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 396 = 50 + 346 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 346 = 50 + 296 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 296 = 50 + 246 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 246 = 50 + 196 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 196 = 50 + 146 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 146 = 50 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 96 = 50 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 705 0 0 = (905145, 10849601) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 677 905145 10849601 = (6509891, 93309065) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 649 6509891 93309065 = (20740902, 346453501) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 621 20740902 346453501 = (46961407, 896715979) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 593 46961407 896715979 = (87966301, 1891986711) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 565 87966301 1891986711 = (138720172, 3485530541) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 537 138720172 3485530541 = (187187303, 5805641209) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 509 187187303 5805641209 = (232417290, 8939101075) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 481 232417290 8939101075 = (273848965, 12857058116) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 453 273848965 12857058116 = (311189636, 17411654633) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 425 311189636 17411654633 = (344372660, 22385580905) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 397 344372660 22385580905 = (373397348, 27546105449) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 369 373397348 27546105449 = (398263700, 32660361449) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 341 398263700 32660361449 = (418971716, 37495482089) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 313 418971716 37495482089 = (435521396, 41818600553) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 285 435521396 41818600553 = (447914035, 45397244954) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 257 447914035 45397244954 = (456269788, 48038316764) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 229 456269788 48038316764 = (461069121, 49686740317) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 201 461069121 49686740317 = (463113282, 50446826965) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 173 463113282 50446826965 = (463510847, 50606536675) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 145 463510847 50606536675 = (463511946, 50607015595) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 117 463511946 50607015595 = (463511946, 50607015595) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 89 463511946 50607015595 = (463511946, 50607015595) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 61 463511946 50607015595 = (463511946, 50607015595) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 33 463511946 50607015595 = (463511946, 50607015595) := by decide +kernel
private theorem hPK_o8_25 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 28 5 463511946 50607015595 = (463511946, 50607015595) := by decide +kernel
private theorem hPK_o8_26 : pluckerChunk 445 144 144 67 589 9 72 cML_o8 rIL_o8 5304 5 0 463511946 50607015595 = (463511946, 50607015595) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 445 144 144 67 589 9 = (463511946, 50607015595) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 144 + 589 = 28 + 705 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 705 = 28 + 677 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 677 = 28 + 649 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 649 = 28 + 621 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 621 = 28 + 593 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 593 = 28 + 565 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 565 = 28 + 537 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 537 = 28 + 509 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 509 = 28 + 481 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 481 = 28 + 453 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 453 = 28 + 425 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 425 = 28 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 397 = 28 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 369 = 28 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 341 = 28 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 313 = 28 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 285 = 28 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 257 = 28 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 229 = 28 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 201 = 28 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 173 = 28 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 145 = 28 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 117 = 28 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 89 = 28 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  rw [show 61 = 28 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_24]
  rw [show 33 = 28 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_25]
  exact hPK_o8_26
private theorem row_o8_ok : rowCheck cell19.lo cell19.hi 1 (cell19.ones 8) = true := by
  change rowCheck 3266 3322 1 ⟨327, 445, 144, 144, 67, 9, 213787⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2967, 3036, 3105, 3174, 3242, 3309, 3375, 3440, 3504, 3567, 3629, 3690, 3750, 3809, 3867, 3924, 3980, 4035, 4089, 4142, 4194, 4245, 4295, 4344, 4392, 4439, 4485, 4530, 4574, 4617, 4659, 4700, 4740, 4779, 4817, 4854, 4890, 4925, 4959, 4992, 5024, 5055, 5085, 5114, 5142, 5169, 5195, 5220, 5244, 5267, 5289, 5310, 5330, 5349, 5367, 5384, 5400, 5415, 5429, 5442, 5454, 5465, 5475, 5484, 5492, 5499, 5505, 5510, 5514, 5517, 5519]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299, 5372, 5446]
private theorem hMF_o9 : cFastB 147 147 68 601 147 147 = 5520 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 5520 = 74 := by decide +kernel
private theorem hML_o9 : buildCMid 147 147 68 601 (nmin (454 + 1) 147) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 4 5520 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 454 147 147 68 = (2105880, 552859280, 200365650) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 334 147 147 68 50 405 0 = 517681 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 334 147 147 68 50 355 517681 = 3639112 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 334 147 147 68 50 305 3639112 = 12387915 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 334 147 147 68 50 255 12387915 = 29867450 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 334 147 147 68 50 205 29867450 = 59031086 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 334 147 147 68 50 155 59031086 = 101675060 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 334 147 147 68 50 105 101675060 = 155219935 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 334 147 147 68 50 55 155219935 = 194739890 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 334 147 147 68 50 5 194739890 = 203316115 := by decide +kernel
private theorem hTR_o9_9 : triRankChunk 334 147 147 68 5 0 203316115 = 203327700 := by decide +kernel
private theorem hTR_o9 : triRankFastB 334 454 147 147 68 = 203327700 := by
  apply triRankFastB_of_chunk
  rw [show 454 + 1 = 50 + 405 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 405 = 50 + 355 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 355 = 50 + 305 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 305 = 50 + 255 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 255 = 50 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 205 = 50 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 155 = 50 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 105 = 50 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  rw [show 55 = 50 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_8]
  exact hTR_o9_9
private theorem hPK_o9_0 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 720 0 0 = (935035, 6532476) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 692 935035 6532476 = (6731567, 62821684) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 664 6731567 62821684 = (21469924, 251229029) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 636 21469924 251229029 = (48666999, 685725254) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 608 48666999 685725254 = (91275094, 1505993122) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 580 91275094 1505993122 = (145862904, 2866310406) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 552 145862904 2866310406 = (198930685, 4910057896) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 524 198930685 4910057896 = (249099466, 7762534263) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 496 249099466 7762534263 = (295656382, 11479407666) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 468 295656382 11479407666 = (338110949, 15985219304) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 440 338110949 15985219304 = (376261368, 21092361671) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 412 376261368 21092361671 = (410084108, 26563742411) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 384 410084108 26563742411 = (439579168, 32157011631) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 356 439579168 32157011631 = (464746548, 37629819251) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 328 464746548 37629819251 = (485586248, 42739815191) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 300 485586248 42739815191 = (502098268, 47244649371) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 272 502098268 47244649371 = (514302314, 50908210889) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 244 514302314 50908210889 = (522420809, 53565710701) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 216 522420809 53565710701 = (526991508, 55186980957) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 188 526991508 55186980957 = (528859563, 55902925433) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 160 528859563 55902925433 = (529177454, 56034273201) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 132 529177454 56034273201 = (529177528, 56034306479) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 104 529177528 56034306479 = (529177528, 56034306479) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 76 529177528 56034306479 = (529177528, 56034306479) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 48 529177528 56034306479 = (529177528, 56034306479) := by decide +kernel
private theorem hPK_o9_25 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 28 20 529177528 56034306479 = (529177528, 56034306479) := by decide +kernel
private theorem hPK_o9_26 : pluckerChunk 454 147 147 68 601 4 74 cML_o9 rIL_o9 5520 20 0 529177528 56034306479 = (529177528, 56034306479) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 454 147 147 68 601 4 = (529177528, 56034306479) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 147 + 601 = 28 + 720 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 720 = 28 + 692 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 692 = 28 + 664 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 664 = 28 + 636 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 636 = 28 + 608 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 608 = 28 + 580 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 580 = 28 + 552 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 552 = 28 + 524 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 524 = 28 + 496 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 496 = 28 + 468 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 468 = 28 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 440 = 28 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 412 = 28 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 384 = 28 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 356 = 28 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 328 = 28 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 300 = 28 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 272 = 28 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 244 = 28 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 216 = 28 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 188 = 28 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 160 = 28 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 132 = 28 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  rw [show 104 = 28 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_23]
  rw [show 76 = 28 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_24]
  rw [show 48 = 28 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_25]
  exact hPK_o9_26
private theorem row_o9_ok : rowCheck cell19.lo cell19.hi 1 (cell19.ones 9) = true := by
  change rowCheck 3266 3322 1 ⟨334, 454, 147, 147, 68, 4, 1982⟩ = true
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
private theorem row_h0_ok : rowCheck cell19.lo cell19.hi 2 (cell19.h0) = true := by
  change rowCheck 3266 3322 2 ⟨59, 80, 28, 27, 12, 1, 62⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window19_ok : windowCheck cell19 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_z0 : cFastB 66 66 31 269 66 66 = 1152 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 66 66 31 269 (nmin (203 + 1) 66) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1152 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 295 0 0 = (1079701, 8647749) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 255 1079701 8647749 = (6851163, 83933523) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 215 6851163 83933523 = (13088813, 301412801) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 175 13088813 301412801 = (17551493, 625344281) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 135 17551493 625344281 = (20170973, 917374961) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 95 20170973 917374961 = (21050048, 1047351493) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 55 21050048 1047351493 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 15 21085280 1053709567 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 15 0 21085280 1053709567 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 203 66 66 31 269 4 = (21085280, 1053709567) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 66 + 269 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_v0 : cFastB 66 66 31 269 66 66 = 1152 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 66 66 31 269 (nmin (203 + 1) 66) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 59 1152 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 203 66 66 31 = (196992, 23133792, 8398608) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 149 66 66 31 80 124 0 = 883101 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 149 66 66 31 80 44 883101 = 6762717 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 149 66 66 31 44 0 6762717 = 8482467 := by decide +kernel
private theorem hTR_v0 : triRankFastB 149 203 66 66 31 = 8482467 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 295 0 0 = (752451, 47423409) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 255 752451 47423409 = (4501516, 307876006) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 215 4501516 307876006 = (7732796, 630172886) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 175 7732796 630172886 = (9124972, 822648280) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 135 9124972 822648280 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 95 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 55 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 15 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 15 0 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 203 66 66 31 269 59 = (9228988, 840615098) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 66 + 269 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof19stage0 :
    skewCheck cell19.lo cell19.hi 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true := by
  change skewCheck 3266 3322 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem hMF_z1 : cFastB 63 63 29 257 63 63 = 1050 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_z1 : buildCMid 63 63 29 257 (nmin (194 + 1) 63) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 9 1050 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 280 0 0 = (996401, 12965608) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 240 996401 12965608 = (6023705, 109552241) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 200 6023705 109552241 = (10876881, 337372729) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 160 10876881 337372729 = (14059281, 611286629) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 120 14059281 611286629 = (15564810, 798363993) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 80 15564810 798363993 = (15776851, 831831679) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 40 15776851 831831679 = (15776851, 831831679) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 194 63 63 29 257 9 32 cML_z1 rIL_z1 1050 40 0 15776851 831831679 = (15776851, 831831679) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 194 63 63 29 257 9 = (15776851, 831831679) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 63 + 257 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v1 : cFastB 63 63 29 257 63 63 = 1050 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_v1 : buildCMid 63 63 29 257 (nmin (194 + 1) 63) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 1050 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 194 63 63 29 = (171675, 19263475, 6976355) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 143 63 63 29 80 115 0 = 862765 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 143 63 63 29 80 35 862765 = 6230205 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 143 63 63 29 35 0 6230205 = 7139330 := by decide +kernel
private theorem hTR_v1 : triRankFastB 143 194 63 63 29 = 7139330 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 280 0 0 = (817901, 35186968) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 240 817901 35186968 = (4772411, 234655058) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 200 4772411 234655058 = (8129971, 511686678) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 160 8129971 511686678 = (9807570, 715445711) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 120 9807570 715445711 = (10057114, 754382148) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 80 10057114 754382148 = (10057114, 754382148) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 40 10057114 754382148 = (10057114, 754382148) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 194 63 63 29 257 39 32 cML_v1 rIL_v1 1050 40 0 10057114 754382148 = (10057114, 754382148) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 194 63 63 29 257 39 = (10057114, 754382148) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 63 + 257 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof19stage1 :
    skewCheck cell19.lo cell19.hi 25000 9 ⟨143, 194, 63, 63, 29, 39, 119⟩ = true := by
  change skewCheck 3266 3322 25000 9 ⟨143, 194, 63, 63, 29, 39, 119⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem hMF_z2 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z2 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 16 924 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 263 0 0 = (901201, 18038991) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 223 901201 18038991 = (5039265, 135164185) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 183 5039265 135164185 = (8513984, 348497510) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 143 8513984 348497510 = (10510304, 549302750) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 103 10510304 549302750 = (11084124, 627837351) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 63 11084124 627837351 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 23 11088364 628567413 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 23 0 11088364 628567413 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 185 59 59 27 244 16 = (11088364, 628567413) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906]
private theorem hMF_v2 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v2 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 24 924 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_v2 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 40 263 0 0 = (853601, 23917087) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 40 223 853601 23917087 = (4718844, 166194851) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 40 183 4718844 166194851 = (7847524, 387584731) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 40 143 7847524 387584731 = (9497804, 568763355) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 40 103 9497804 568763355 = (9812336, 614232256) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 40 63 9812336 614232256 = (9812336, 614232256) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 40 23 9812336 614232256 = (9812336, 614232256) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 185 59 59 27 244 24 30 cML_v2 rIL_v2 924 23 0 9812336 614232256 = (9812336, 614232256) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 185 59 59 27 244 24 = (9812336, 614232256) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof19stage2 :
    skewCheck cell19.lo cell19.hi 25000 16 ⟨136, 185, 59, 59, 27, 24, 121⟩ = true := by
  change skewCheck 3266 3322 25000 16 ⟨136, 185, 59, 59, 27, 24, 121⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_z3 : cFastB 50 50 22 212 50 50 = 667 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_z3 : buildCMid 50 50 22 212 (nmin (162 + 1) 50) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 18 667 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 162 50 50 22 212 18 25 cML_z3 rIL_z3 667 40 222 0 0 = (752451, 16572918) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 162 50 50 22 212 18 25 cML_z3 rIL_z3 667 40 182 752451 16572918 = (3371479, 107725793) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 162 50 50 22 212 18 25 cML_z3 rIL_z3 667 40 142 3371479 107725793 = (5087739, 231377893) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 162 50 50 22 212 18 25 cML_z3 rIL_z3 667 40 102 5087739 231377893 = (5740895, 302874744) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 162 50 50 22 212 18 25 cML_z3 rIL_z3 667 40 62 5740895 302874744 = (5761778, 305848021) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 162 50 50 22 212 18 25 cML_z3 rIL_z3 667 40 22 5761778 305848021 = (5761778, 305848021) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 162 50 50 22 212 18 25 cML_z3 rIL_z3 667 22 0 5761778 305848021 = (5761778, 305848021) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 162 50 50 22 212 18 = (5761778, 305848021) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 50 + 212 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663]
private theorem hMF_v3 : cFastB 50 50 22 212 50 50 = 667 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_v3 : buildCMid 50 50 22 212 (nmin (162 + 1) 50) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 17 667 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 162 50 50 22 = (92046, 8568282, 2958306) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 119 50 50 22 80 83 0 = 630872 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 119 50 50 22 80 3 630872 = 3202429 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 119 50 50 22 3 0 3202429 = 3203604 := by decide +kernel
private theorem hTR_v3 : triRankFastB 119 162 50 50 22 = 3203604 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 162 50 50 22 212 17 25 cML_v3 rIL_v3 667 40 222 0 0 = (758401, 15945256) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 162 50 50 22 212 17 25 cML_v3 rIL_v3 667 40 182 758401 15945256 = (3405196, 105206432) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 162 50 50 22 212 17 25 cML_v3 rIL_v3 667 40 142 3405196 105206432 = (5151936, 229084172) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 162 50 50 22 212 17 25 cML_v3 rIL_v3 667 40 102 5151936 229084172 = (5834640, 303126474) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 162 50 50 22 212 17 25 cML_v3 rIL_v3 667 40 62 5834640 303126474 = (5860835, 306824498) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 162 50 50 22 212 17 25 cML_v3 rIL_v3 667 40 22 5860835 306824498 = (5860835, 306824498) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 162 50 50 22 212 17 25 cML_v3 rIL_v3 667 22 0 5860835 306824498 = (5860835, 306824498) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 162 50 50 22 212 17 = (5860835, 306824498) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 50 + 212 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof19stage3 :
    skewCheck cell19.lo cell19.hi 25000 18 ⟨119, 162, 50, 50, 22, 17, 121⟩ = true := by
  change skewCheck 3266 3322 25000 18 ⟨119, 162, 50, 50, 22, 17, 121⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem hMF_z4 : cFastB 47 47 18 201 47 47 = 570 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem hML_z4 : buildCMid 47 47 18 201 (nmin (154 + 1) 47) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 18 570 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 154 47 47 18 201 18 23 cML_z4 rIL_z4 570 40 208 0 0 = (704481, 15522267) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 154 47 47 18 201 18 23 cML_z4 rIL_z4 570 40 168 704481 15522267 = (2797378, 92702502) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 154 47 47 18 201 18 23 cML_z4 rIL_z4 570 40 128 2797378 92702502 = (4043018, 186079882) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 154 47 47 18 201 18 23 cML_z4 rIL_z4 570 40 88 4043018 186079882 = (4397359, 225323473) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 154 47 47 18 201 18 23 cML_z4 rIL_z4 570 40 48 4397359 225323473 = (4397948, 225409898) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 154 47 47 18 201 18 23 cML_z4 rIL_z4 570 40 8 4397948 225409898 = (4397948, 225409898) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 154 47 47 18 201 18 23 cML_z4 rIL_z4 570 8 0 4397948 225409898 = (4397948, 225409898) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 154 47 47 18 201 18 = (4397948, 225409898) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 47 + 201 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem hMF_v4 : cFastB 47 47 18 201 47 47 = 570 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem hML_v4 : buildCMid 47 47 18 201 (nmin (154 + 1) 47) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 14 570 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 154 47 47 18 = (74955, 6622355, 2226325) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 113 47 47 18 80 75 0 = 565147 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 113 47 47 18 75 0 565147 = 2481266 := by decide +kernel
private theorem hTR_v4 : triRankFastB 113 154 47 47 18 = 2481266 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 154 47 47 18 201 14 23 cML_v4 rIL_v4 570 40 208 0 0 = (728269, 13131999) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 154 47 47 18 201 14 23 cML_v4 rIL_v4 570 40 168 728269 13131999 = (2919901, 84367992) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 154 47 47 18 201 14 23 cML_v4 rIL_v4 570 40 128 2919901 84367992 = (4270701, 179510892) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 154 47 47 18 201 14 23 cML_v4 rIL_v4 570 40 88 4270701 179510892 = (4719466, 227538231) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 154 47 47 18 201 14 23 cML_v4 rIL_v4 570 40 48 4719466 227538231 = (4724946, 228307634) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 154 47 47 18 201 14 23 cML_v4 rIL_v4 570 40 8 4724946 228307634 = (4724946, 228307634) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 154 47 47 18 201 14 23 cML_v4 rIL_v4 570 8 0 4724946 228307634 = (4724946, 228307634) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 154 47 47 18 201 14 = (4724946, 228307634) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 47 + 201 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof19stage4 :
    skewCheck cell19.lo cell19.hi 25000 18 ⟨113, 154, 47, 47, 18, 14, 119⟩ = true := by
  change skewCheck 3266 3322 25000 18 ⟨113, 154, 47, 47, 18, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_z5 : cFastB 42 42 15 180 42 42 = 448 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem hML_z5 : buildCMid 42 42 15 180 (nmin (138 + 1) 42) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 15 448 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 138 42 42 15 180 15 21 cML_z5 rIL_z5 448 40 182 0 0 = (619811, 11860394) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 138 42 42 15 180 15 21 cML_z5 rIL_z5 448 40 142 619811 11860394 = (2040713, 64725507) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 138 42 42 15 180 15 21 cML_z5 rIL_z5 448 40 102 2040713 64725507 = (2750553, 118419907) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 138 42 42 15 180 15 21 cML_z5 rIL_z5 448 40 62 2750553 118419907 = (2845029, 128639581) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 138 42 42 15 180 15 21 cML_z5 rIL_z5 448 40 22 2845029 128639581 = (2845029, 128639581) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 138 42 42 15 180 15 21 cML_z5 rIL_z5 448 22 0 2845029 128639581 = (2845029, 128639581) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 138 42 42 15 180 15 = (2845029, 128639581) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 42 + 180 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429]
private theorem hMF_v5 : cFastB 42 42 15 180 42 42 = 448 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem hML_v5 : buildCMid 42 42 15 180 (nmin (138 + 1) 42) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 13 448 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 138 42 42 15 = (52864, 4183312, 1387632) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 101 42 42 15 80 59 0 = 495627 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 101 42 42 15 59 0 495627 = 1561979 := by decide +kernel
private theorem hTR_v5 : triRankFastB 101 138 42 42 15 = 1561979 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 138 42 42 15 180 13 21 cML_v5 rIL_v5 448 40 182 0 0 = (631571, 10821550) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 138 42 42 15 180 13 21 cML_v5 rIL_v5 448 40 142 631571 10821550 = (2092865, 61942943) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 138 42 42 15 180 13 21 cML_v5 rIL_v5 448 40 102 2092865 61942943 = (2844145, 117115663) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 138 42 42 15 180 13 21 cML_v5 rIL_v5 448 40 62 2844145 117115663 = (2960923, 129530281) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 138 42 42 15 180 13 21 cML_v5 rIL_v5 448 40 22 2960923 129530281 = (2960923, 129530281) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 138 42 42 15 180 13 21 cML_v5 rIL_v5 448 22 0 2960923 129530281 = (2960923, 129530281) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 138 42 42 15 180 13 = (2960923, 129530281) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 42 + 180 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem proof19stage5 :
    skewCheck cell19.lo cell19.hi 25000 15 ⟨101, 138, 42, 42, 15, 13, 121⟩ = true := by
  change skewCheck 3266 3322 25000 15 ⟨101, 138, 42, 42, 15, 13, 121⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem hMF_z6 : cFastB 37 37 13 158 37 37 = 350 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem hML_z6 : buildCMid 37 37 13 158 (nmin (121 + 1) 37) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 13 350 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 121 37 37 13 158 13 18 cML_z6 rIL_z6 350 40 155 0 0 = (515325, 8974912) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 121 37 37 13 158 13 18 cML_z6 rIL_z6 350 40 115 515325 8974912 = (1393099, 43197134) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 121 37 37 13 158 13 18 cML_z6 rIL_z6 350 40 75 1393099 43197134 = (1712235, 67401009) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 121 37 37 13 158 13 18 cML_z6 rIL_z6 350 40 35 1712235 67401009 = (1717330, 67949987) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 121 37 37 13 158 13 18 cML_z6 rIL_z6 350 35 0 1717330 67949987 = (1717330, 67949987) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 121 37 37 13 158 13 = (1717330, 67949987) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 37 + 158 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  exact hPK_z6_4
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331]
private theorem hMF_v6 : cFastB 37 37 13 158 37 37 = 350 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem hML_v6 : buildCMid 37 37 13 158 (nmin (121 + 1) 37) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 11 350 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 121 37 37 13 = (36225, 2514750, 834645) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 89 37 37 13 80 42 0 = 450744 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 89 37 37 13 42 0 450744 = 950019 := by decide +kernel
private theorem hTR_v6 : triRankFastB 89 121 37 37 13 = 950019 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 121 37 37 13 158 11 18 cML_v6 rIL_v6 350 40 155 0 0 = (526790, 8115620) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 121 37 37 13 158 11 18 cML_v6 rIL_v6 350 40 115 526790 8115620 = (1437094, 41537474) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 121 37 37 13 158 11 18 cML_v6 rIL_v6 350 40 75 1437094 41537474 = (1788319, 67482826) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 121 37 37 13 158 11 18 cML_v6 rIL_v6 350 40 35 1788319 67482826 = (1797839, 68485007) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 121 37 37 13 158 11 18 cML_v6 rIL_v6 350 35 0 1797839 68485007 = (1797839, 68485007) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 121 37 37 13 158 11 = (1797839, 68485007) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 37 + 158 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  exact hPK_v6_4

theorem proof19stage6 :
    skewCheck cell19.lo cell19.hi 25000 13 ⟨89, 121, 37, 37, 13, 11, 119⟩ = true := by
  change skewCheck 3266 3322 25000 13 ⟨89, 121, 37, 37, 13, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_z7 : cFastB 34 34 12 147 34 34 = 299 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem hML_z7 : buildCMid 34 34 12 147 (nmin (113 + 1) 34) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 12 299 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 113 34 34 12 147 12 17 cML_z7 rIL_z7 299 40 141 0 0 = (453653, 7668485) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 113 34 34 12 147 12 17 cML_z7 rIL_z7 299 40 101 453653 7668485 = (1106508, 33960577) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 113 34 34 12 147 12 17 cML_z7 rIL_z7 299 40 61 1106508 33960577 = (1289043, 47705750) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 113 34 34 12 147 12 17 cML_z7 rIL_z7 299 40 21 1289043 47705750 = (1289078, 47709609) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 113 34 34 12 147 12 17 cML_z7 rIL_z7 299 21 0 1289078 47709609 = (1289078, 47709609) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 113 34 34 12 147 12 = (1289078, 47709609) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 34 + 147 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  exact hPK_z7_4
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297]
private theorem hMF_v7 : cFastB 34 34 12 147 34 34 = 299 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem hML_v7 : buildCMid 34 34 12 147 (nmin (113 + 1) 34) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 10 299 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 113 34 34 12 = (29003, 1876524, 614419) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 83 34 34 12 80 34 0 = 406955 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 83 34 34 12 34 0 406955 = 710440 := by decide +kernel
private theorem hTR_v7 : triRankFastB 83 113 34 34 12 = 710440 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 113 34 34 12 147 10 17 cML_v7 rIL_v7 299 40 141 0 0 = (464778, 6908766) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 113 34 34 12 147 10 17 cML_v7 rIL_v7 299 40 101 464778 6908766 = (1145594, 32777612) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 113 34 34 12 147 10 17 cML_v7 rIL_v7 299 40 61 1145594 32777612 = (1353204, 48051199) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 113 34 34 12 147 10 17 cML_v7 rIL_v7 299 40 21 1353204 48051199 = (1353650, 48098697) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 113 34 34 12 147 10 17 cML_v7 rIL_v7 299 21 0 1353650 48098697 = (1353650, 48098697) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 113 34 34 12 147 10 = (1353650, 48098697) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 34 + 147 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  exact hPK_v7_4

theorem proof19stage7 :
    skewCheck cell19.lo cell19.hi 25000 12 ⟨83, 113, 34, 34, 12, 10, 119⟩ = true := by
  change skewCheck 3266 3322 25000 12 ⟨83, 113, 34, 34, 12, 10, 119⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem hMF_z8 : cFastB 32 32 12 137 32 32 = 273 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem hML_z8 : buildCMid 32 32 12 137 (nmin (105 + 1) 32) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 12 273 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 105 32 32 12 137 12 16 cML_z8 rIL_z8 273 40 129 0 0 = (397278, 6870050) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 105 32 32 12 137 12 16 cML_z8 rIL_z8 273 40 89 397278 6870050 = (898658, 27671990) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 105 32 32 12 137 12 16 cML_z8 rIL_z8 273 40 49 898658 27671990 = (993342, 34705121) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 105 32 32 12 137 12 16 cML_z8 rIL_z8 273 40 9 993342 34705121 = (993342, 34705121) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 105 32 32 12 137 12 16 cML_z8 rIL_z8 273 9 0 993342 34705121 = (993342, 34705121) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 105 32 32 12 137 12 = (993342, 34705121) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  exact hPK_z8_4
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem hMF_v8 : cFastB 32 32 12 137 32 32 = 273 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem hML_v8 : buildCMid 32 32 12 137 (nmin (105 + 1) 32) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 9 273 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 105 32 32 12 = (24570, 1479569, 493948) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 77 32 32 12 80 26 0 = 392144 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 77 32 32 12 26 0 392144 = 556091 := by decide +kernel
private theorem hTR_v8 : triRankFastB 77 105 32 32 12 = 556091 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 105 32 32 12 137 9 16 cML_v8 rIL_v8 273 40 129 0 0 = (413692, 5872334) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 105 32 32 12 137 9 16 cML_v8 rIL_v8 273 40 89 413692 5872334 = (953577, 26444961) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 105 32 32 12 137 9 16 cML_v8 rIL_v8 273 40 49 953577 26444961 = (1075536, 35191263) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 105 32 32 12 137 9 16 cML_v8 rIL_v8 273 40 9 1075536 35191263 = (1075536, 35191263) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 105 32 32 12 137 9 16 cML_v8 rIL_v8 273 9 0 1075536 35191263 = (1075536, 35191263) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 105 32 32 12 137 9 = (1075536, 35191263) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  exact hPK_v8_4

theorem proof19stage8 :
    skewCheck cell19.lo cell19.hi 25000 12 ⟨77, 105, 32, 32, 12, 9, 119⟩ = true := by
  change skewCheck 3266 3322 25000 12 ⟨77, 105, 32, 32, 12, 9, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202]
private theorem hMF_z9 : cFastB 28 28 11 121 28 28 = 216 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_z9 : buildCMid 28 28 11 121 (nmin (93 + 1) 28) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 11 216 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 93 28 28 11 121 11 14 cML_z9 rIL_z9 216 40 109 0 0 = (302465, 5252284) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 93 28 28 11 121 11 14 cML_z9 rIL_z9 216 40 69 302465 5252284 = (591505, 17646724) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 93 28 28 11 121 11 14 cML_z9 rIL_z9 216 40 29 591505 17646724 = (612916, 19212801) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 93 28 28 11 121 11 14 cML_z9 rIL_z9 216 29 0 612916 19212801 = (612916, 19212801) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 93 28 28 11 121 11 = (612916, 19212801) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 28 + 121 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  exact hPK_z9_3
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205]
private theorem hMF_v9 : cFastB 28 28 11 121 28 28 = 216 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_v9 : buildCMid 28 28 11 121 (nmin (93 + 1) 28) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 7 216 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 93 28 28 11 = (17280, 920286, 305692) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 68 28 28 11 80 14 0 = 312759 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 68 28 28 11 14 0 312759 = 345158 := by decide +kernel
private theorem hTR_v9 : triRankFastB 68 93 28 28 11 = 345158 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 93 28 28 11 121 7 14 cML_v9 rIL_v9 216 40 109 0 0 = (322677, 4234318) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 93 28 28 11 121 7 14 cML_v9 rIL_v9 216 40 69 322677 4234318 = (653037, 16946438) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 93 28 28 11 121 7 14 cML_v9 rIL_v9 216 40 29 653037 16946438 = (691442, 19611376) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 93 28 28 11 121 7 14 cML_v9 rIL_v9 216 29 0 691442 19611376 = (691442, 19611376) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 93 28 28 11 121 7 = (691442, 19611376) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 28 + 121 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  exact hPK_v9_3

theorem proof19stage9 :
    skewCheck cell19.lo cell19.hi 25000 11 ⟨68, 93, 28, 28, 11, 7, 118⟩ = true := by
  change skewCheck 3266 3322 25000 11 ⟨68, 93, 28, 28, 11, 7, 118⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

end Koala7039
