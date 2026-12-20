import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell11 : WindowCert :=
  { lo := 2751, hi := 2900
    ones := ![
    ⟨203, 276, 89, 88, 41, 3, 127953⟩,
    ⟨203, 276, 89, 88, 41, 3, 127953⟩,
    ⟨203, 276, 89, 88, 41, 3, 127953⟩,
    ⟨203, 276, 89, 88, 41, 3, 127953⟩,
    ⟨203, 276, 89, 88, 41, 3, 127953⟩,
    ⟨203, 276, 89, 88, 41, 3, 127953⟩,
    ⟨219, 298, 96, 96, 45, 4, 82376⟩,
    ⟨281, 382, 124, 124, 58, 8, 150172⟩,
    ⟨297, 404, 130, 130, 61, 9, 372457⟩,
    ⟨287, 390, 128, 128, 61, 2, 1195⟩]
    h0 := ⟨66, 89, 30, 30, 13, 1, 65⟩
    h1 := ⟨66, 89, 30, 30, 13, 1, 65⟩
    mI := 0
    skI := ⟨66, 202, 69, 69, 32, 190, 2⟩
    mT := 0
    skT := ⟨66, 202, 69, 69, 32, 190, 2⟩
    mU := 0
    skU := ⟨66, 202, 69, 69, 32, 190, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052]
private theorem hMF_o4 : cFastB 89 88 41 365 88 89 = 2057 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2057 = 45 := by decide +kernel
private theorem hML_o4 : buildCMid 89 88 41 365 (nmin (276 + 1) 88) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 2057 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 276 89 88 41 = (478297, 76285934, 27501556) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 203 89 88 41 80 197 0 = 1142583 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 203 89 88 41 80 117 1142583 = 9465423 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 203 89 88 41 80 37 9465423 = 26526040 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 203 89 88 41 37 0 26526040 = 28134504 := by decide +kernel
private theorem hTR_o4 : triRankFastB 203 276 89 88 41 = 28134504 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 414 0 0 = (1520001, 10638234) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 374 1520001 10638234 = (10694891, 111318904) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 334 10694891 111318904 = (27857090, 449712868) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 294 27857090 449712868 = (43124287, 1156849698) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 254 43124287 1156849698 = (55237363, 2175396361) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 214 55237363 2175396361 = (64059543, 3266052001) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 174 64059543 3266052001 = (69590668, 4165585666) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 134 69590668 4165585666 = (71986288, 4645041277) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 94 71986288 4645041277 = (72334539, 4726812174) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 54 72334539 4726812174 = (72334539, 4726812174) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 40 14 72334539 4726812174 = (72334539, 4726812174) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 276 89 88 41 365 3 45 cML_o4 rIL_o4 2057 14 0 72334539 4726812174 = (72334539, 4726812174) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 276 89 88 41 365 3 = (72334539, 4726812174) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 89 + 365 = 40 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 414 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 4) = true := by
  change rowCheck 2751 2900 1 ⟨203, 276, 89, 88, 41, 3, 127953⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1402, 1446, 1489, 1531, 1572, 1612, 1651, 1689, 1726, 1762, 1797, 1831, 1864, 1896, 1927, 1957, 1986, 2014, 2041, 2067, 2092, 2116, 2139, 2161, 2182, 2202, 2221, 2239, 2256, 2272, 2287, 2301, 2314, 2326, 2337, 2347, 2356, 2364, 2371, 2377, 2382, 2386, 2389, 2391]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371]
private theorem hMF_o6 : cFastB 96 96 45 394 96 96 = 2392 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2392 = 48 := by decide +kernel
private theorem hML_o6 : buildCMid 96 96 45 394 (nmin (298 + 1) 96) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 4 2392 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 298 96 96 45 = (600392, 103387622, 37297283) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 219 96 96 45 50 249 0 = 301096 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 219 96 96 45 50 199 301096 = 2401924 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 219 96 96 45 50 149 2401924 = 8325660 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 219 96 96 45 50 99 8325660 = 19755335 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 219 96 96 45 50 49 19755335 = 34237101 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 219 96 96 45 49 0 34237101 = 38046361 := by decide +kernel
private theorem hTR_o6 : triRankFastB 219 298 96 96 45 = 38046361 := by
  apply triRankFastB_of_chunk
  rw [show 298 + 1 = 50 + 249 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 249 = 50 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 199 = 50 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 149 = 50 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 99 = 50 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  exact hTR_o6_5
private theorem hPK_o6_0 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 462 0 0 = (601975, 4208076) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 434 601975 4208076 = (4261463, 39844288) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 406 4261463 39844288 = (13346536, 156737177) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 378 13346536 156737177 = (28245456, 419274461) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 350 28245456 419274461 = (42911028, 889468846) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 322 42911028 889468846 = (56061823, 1602531247) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 294 56061823 1602531247 = (67403344, 2521029993) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 266 67403344 2521029993 = (76870620, 3551348009) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 238 76870620 3551348009 = (84462568, 4588616969) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 210 84462568 4588616969 = (90179188, 5527818505) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 182 90179188 5527818505 = (94022551, 6264364792) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 154 94022551 6264364792 = (96098674, 6717999655) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 126 96098674 6717999655 = (96811225, 6892868174) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 98 96811225 6892868174 = (96868390, 6908422797) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 70 96868390 6908422797 = (96868390, 6908422797) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 42 96868390 6908422797 = (96868390, 6908422797) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 28 14 96868390 6908422797 = (96868390, 6908422797) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 298 96 96 45 394 4 48 cML_o6 rIL_o6 2392 14 0 96868390 6908422797 = (96868390, 6908422797) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 298 96 96 45 394 4 = (96868390, 6908422797) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 96 + 394 = 28 + 462 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 462 = 28 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 434 = 28 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 406 = 28 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 378 = 28 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 350 = 28 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 322 = 28 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 294 = 28 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 266 = 28 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 238 = 28 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 210 = 28 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 182 = 28 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 154 = 28 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 126 = 28 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 98 = 28 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 70 = 28 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 42 = 28 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  exact hPK_o6_17
private theorem row_o6_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 6) = true := by
  change rowCheck 2751 2900 1 ⟨219, 298, 96, 96, 45, 4, 82376⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1829, 1888, 1947, 2006, 2065, 2124, 2183, 2242, 2300, 2357, 2413, 2468, 2522, 2575, 2627, 2678, 2728, 2777, 2825, 2872, 2918, 2963, 3007, 3050, 3092, 3133, 3173, 3212, 3250, 3287, 3323, 3358, 3392, 3425, 3457, 3488, 3518, 3547, 3575, 3602, 3628, 3653, 3677, 3700, 3722, 3743, 3763, 3782, 3800, 3817, 3833, 3848, 3862, 3875, 3887, 3898, 3908, 3917, 3925, 3932, 3938, 3943, 3947, 3950, 3952]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924]
private theorem hMF_o7 : cFastB 124 124 58 506 124 124 = 3953 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3953 = 62 := by decide +kernel
private theorem hML_o7 : buildCMid 124 124 58 506 (nmin (382 + 1) 124) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 3953 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 382 124 124 58 = (1268913, 280386290, 101861671) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 281 124 124 58 50 333 0 = 421812 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 281 124 124 58 50 283 421812 = 3118312 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 281 124 124 58 50 233 3118312 = 10677312 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 281 124 124 58 50 183 10677312 = 25696012 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 281 124 124 58 50 133 25696012 = 50113662 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 281 124 124 58 50 83 50113662 = 82085829 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 281 124 124 58 50 33 82085829 = 101385985 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 281 124 124 58 33 0 101385985 = 103068050 := by decide +kernel
private theorem hTR_o7 : triRankFastB 281 382 124 124 58 = 103068050 := by
  apply triRankFastB_of_chunk
  rw [show 382 + 1 = 50 + 333 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 333 = 50 + 283 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 283 = 50 + 233 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 233 = 50 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 183 = 50 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 133 = 50 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 83 = 50 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 602 0 0 = (772775, 8491176) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 574 772775 8491176 = (5528183, 73740300) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 546 5528183 73740300 = (17512376, 275244041) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 518 17512376 275244041 = (39408071, 714068998) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 490 39408071 714068998 = (70994785, 1504271092) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 462 70994785 1504271092 = (102133847, 2745692951) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 434 102133847 2745692951 = (130868064, 4503907600) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 406 130868064 4503907600 = (156732438, 6749700182) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 378 156732438 6749700182 = (179523051, 9358774976) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 350 179523051 9358774976 = (199214513, 12162519948) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 322 199214513 12162519948 = (215806823, 14987382744) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 294 215806823 14987382744 = (229299981, 17659810852) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 266 229299981 17659810852 = (239693987, 20006251760) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 238 239693987 20006251760 = (246995072, 21854827808) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 210 246995072 21854827808 = (251382133, 23084856679) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 182 251382133 23084856679 = (253388774, 23702672941) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 154 253388774 23702672941 = (253860147, 23861335808) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 126 253860147 23861335808 = (253866437, 23863646062) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 98 253866437 23863646062 = (253866437, 23863646062) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 70 253866437 23863646062 = (253866437, 23863646062) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 42 253866437 23863646062 = (253866437, 23863646062) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 28 14 253866437 23863646062 = (253866437, 23863646062) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 382 124 124 58 506 8 62 cML_o7 rIL_o7 3953 14 0 253866437 23863646062 = (253866437, 23863646062) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 382 124 124 58 506 8 = (253866437, 23863646062) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 124 + 506 = 28 + 602 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 602 = 28 + 574 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 574 = 28 + 546 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 546 = 28 + 518 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 518 = 28 + 490 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 490 = 28 + 462 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 462 = 28 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 434 = 28 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 406 = 28 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 378 = 28 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 350 = 28 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 322 = 28 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 294 = 28 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 266 = 28 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 238 = 28 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 210 = 28 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 182 = 28 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 154 = 28 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 126 = 28 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 98 = 28 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 70 = 28 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 42 = 28 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  exact hPK_o7_22
private theorem row_o7_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 7) = true := by
  change rowCheck 2751 2900 1 ⟨281, 382, 124, 124, 58, 8, 150172⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2510, 2570, 2629, 2687, 2744, 2800, 2855, 2909, 2962, 3014, 3065, 3115, 3164, 3212, 3259, 3305, 3350, 3394, 3437, 3479, 3520, 3560, 3599, 3637, 3674, 3710, 3745, 3779, 3812, 3844, 3875, 3905, 3934, 3962, 3989, 4015, 4040, 4064, 4087, 4109, 4130, 4150, 4169, 4187, 4204, 4220, 4235, 4249, 4262, 4274, 4285, 4295, 4304, 4312, 4319, 4325, 4330, 4334, 4337, 4339]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287]
private theorem hMF_o8 : cFastB 130 130 61 534 130 130 = 4340 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4340 = 65 := by decide +kernel
private theorem hML_o8 : buildCMid 130 130 61 534 (nmin (404 + 1) 130) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 4340 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 404 130 130 61 = (1475600, 344447355, 124256370) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 297 130 130 61 50 355 0 = 422155 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 297 130 130 61 50 305 422155 = 3155680 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 297 130 130 61 50 255 3155680 = 10901705 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 297 130 130 61 50 205 10901705 = 26400009 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 297 130 130 61 50 155 26400009 = 51931179 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 297 130 130 61 50 105 51931179 = 87734629 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 297 130 130 61 50 55 87734629 = 119244334 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 297 130 130 61 50 5 119244334 = 126739234 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 297 130 130 61 5 0 126739234 = 126749524 := by decide +kernel
private theorem hTR_o8 : triRankFastB 297 404 130 130 61 = 126749524 := by
  apply triRankFastB_of_chunk
  rw [show 404 + 1 = 50 + 355 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 355 = 50 + 305 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 305 = 50 + 255 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 255 = 50 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 205 = 50 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 155 = 50 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 105 = 50 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 55 = 50 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 636 0 0 = (817610, 9801026) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 608 817610 9801026 = (5860697, 84024164) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 580 5860697 84024164 = (18605909, 310944139) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 552 18605909 310944139 = (41966459, 801993474) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 524 41966459 801993474 = (77300191, 1684765606) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 496 77300191 1684765606 = (114056305, 3075652487) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 468 114056305 3075652487 = (148319049, 5061791264) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 440 148319049 5061791264 = (179539349, 7643292776) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 412 179539349 7643292776 = (207425014, 10710023426) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 384 207425014 10710023426 = (231908830, 14086119954) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 356 231908830 14086119954 = (252990086, 17581168098) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 328 252990086 17581168098 = (270668782, 21004624498) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 300 270668782 21004624498 = (284944918, 24165945794) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 272 284944918 24165945794 = (295818494, 26874588626) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 244 295818494 26874588626 = (303311544, 28946429792) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 216 303311544 28946429792 = (307702126, 30280054949) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 188 307702126 30280054949 = (309625852, 30917882605) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 160 309625852 30917882605 = (310026658, 31062440943) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 132 310026658 31062440943 = (310028769, 31063270570) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 104 310028769 31063270570 = (310028769, 31063270570) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 76 310028769 31063270570 = (310028769, 31063270570) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 48 310028769 31063270570 = (310028769, 31063270570) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 28 20 310028769 31063270570 = (310028769, 31063270570) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 404 130 130 61 534 9 65 cML_o8 rIL_o8 4340 20 0 310028769 31063270570 = (310028769, 31063270570) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 404 130 130 61 534 9 = (310028769, 31063270570) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 130 + 534 = 28 + 636 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 636 = 28 + 608 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 608 = 28 + 580 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 580 = 28 + 552 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 552 = 28 + 524 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 524 = 28 + 496 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 496 = 28 + 468 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 468 = 28 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 440 = 28 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 412 = 28 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 384 = 28 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 356 = 28 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 328 = 28 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 300 = 28 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 272 = 28 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 244 = 28 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 216 = 28 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 188 = 28 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 160 = 28 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 132 = 28 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 104 = 28 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 76 = 28 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 48 = 28 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  exact hPK_o8_23
private theorem row_o8_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 8) = true := by
  change rowCheck 2751 2900 1 ⟨297, 404, 130, 130, 61, 9, 372457⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2386, 2446, 2505, 2563, 2620, 2676, 2731, 2785, 2838, 2890, 2941, 2991, 3040, 3088, 3135, 3181, 3226, 3270, 3313, 3355, 3396, 3436, 3475, 3513, 3550, 3586, 3621, 3655, 3688, 3720, 3751, 3781, 3810, 3838, 3865, 3891, 3916, 3940, 3963, 3985, 4006, 4026, 4045, 4063, 4080, 4096, 4111, 4125, 4138, 4150, 4161, 4171, 4180, 4188, 4195, 4201, 4206, 4210, 4213, 4215]
private def rIL_o9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087, 4151]
private theorem hMF_o9 : cFastB 128 128 61 518 128 128 = 4216 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 4216 = 64 := by decide +kernel
private theorem hML_o9 : buildCMid 128 128 61 518 (nmin (390 + 1) 128) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 2 4216 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 390 128 128 61 = (1378632, 311462270, 114320839) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 287 128 128 61 50 341 0 = 467916 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 287 128 128 61 50 291 467916 = 3341988 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 287 128 128 61 50 241 3341988 = 11296477 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 287 128 128 61 50 191 11296477 = 27023602 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 287 128 128 61 50 141 27023602 = 52653193 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 287 128 128 61 50 91 52653193 = 87096400 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 287 128 128 61 50 41 87096400 = 111025670 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 287 128 128 61 41 0 111025670 = 114197307 := by decide +kernel
private theorem hTR_o9 : triRankFastB 287 390 128 128 61 = 114197307 := by
  apply triRankFastB_of_chunk
  rw [show 390 + 1 = 50 + 341 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 341 = 50 + 291 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 291 = 50 + 241 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 241 = 50 + 191 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 191 = 50 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 141 = 50 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 91 = 50 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  exact hTR_o9_7
private theorem hPK_o9_0 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 618 0 0 = (802665, 4003346) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 590 802665 4003346 = (5749859, 42189924) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 562 5749859 42189924 = (18241398, 177191779) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 534 18241398 177191779 = (41113663, 498025698) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 506 41113663 498025698 = (75312727, 1113388573) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 478 75312727 1113388573 = (110541631, 2133334584) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 450 110541631 2133334584 = (143719610, 3656712674) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 422 143719610 3656712674 = (174209839, 5737590607) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 394 174209839 5737590607 = (201566548, 8323428872) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 366 201566548 8323428872 = (225630084, 11266226632) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 338 225630084 11266226632 = (246388276, 14383185288) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 310 246388276 14383185288 = (263841124, 17489205576) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 282 263841124 17489205576 = (277988628, 20399188232) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 254 277988628 20399188232 = (288830804, 22928037976) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 226 288830804 22928037976 = (296401675, 24900074115) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 198 296401675 24900074115 = (300953950, 26208795270) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 170 300953950 26208795270 = (303047405, 26868122834) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 142 303047405 26868122834 = (303549144, 27040606251) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 114 303549144 27040606251 = (303556814, 27043478323) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 86 303556814 27043478323 = (303556814, 27043478323) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 58 303556814 27043478323 = (303556814, 27043478323) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 30 303556814 27043478323 = (303556814, 27043478323) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 28 2 303556814 27043478323 = (303556814, 27043478323) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 390 128 128 61 518 2 64 cML_o9 rIL_o9 4216 2 0 303556814 27043478323 = (303556814, 27043478323) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 390 128 128 61 518 2 = (303556814, 27043478323) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 128 + 518 = 28 + 618 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 618 = 28 + 590 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 590 = 28 + 562 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 562 = 28 + 534 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 534 = 28 + 506 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 506 = 28 + 478 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 478 = 28 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 450 = 28 + 422 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 422 = 28 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 394 = 28 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 366 = 28 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 338 = 28 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 310 = 28 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 282 = 28 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 254 = 28 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 226 = 28 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 198 = 28 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 170 = 28 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 142 = 28 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 114 = 28 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 86 = 28 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 58 = 28 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 30 = 28 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  exact hPK_o9_23
private theorem row_o9_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 9) = true := by
  change rowCheck 2751 2900 1 ⟨287, 390, 128, 128, 61, 2, 1195⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 30 30 13 119 30 30 = 252 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 13 119 (nmin (89 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 252 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 89 30 30 13 = (18900, 977361, 361347) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 66 30 30 13 80 10 0 = 353251 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 66 30 30 13 10 0 353251 = 366286 := by decide +kernel
private theorem hTR_h0 : triRankFastB 66 89 30 30 13 = 366286 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 89 30 30 13 119 1 15 cML_h0 rIL_h0 252 40 109 0 0 = (365065, 2103819) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 89 30 30 13 119 1 15 cML_h0 rIL_h0 252 40 69 365065 2103819 = (831748, 14192759) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 89 30 30 13 119 1 15 cML_h0 rIL_h0 252 40 29 831748 14192759 = (927053, 19739516) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 89 30 30 13 119 1 15 cML_h0 rIL_h0 252 29 0 927053 19739516 = (927053, 19739516) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 89 30 30 13 119 1 = (927053, 19739516) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 119 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell11.lo cell11.hi 2 (cell11.h0) = true := by
  change rowCheck 2751 2900 2 ⟨66, 89, 30, 30, 13, 1, 65⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window11_ok : windowCheck cell11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_z0 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z0 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 8 896 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 40 257 0 0 = (925001, 11114339) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 40 217 925001 11114339 = (5147416, 93744954) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 40 177 5147416 93744954 = (8788051, 276460243) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 40 137 8788051 276460243 = (10997331, 473703523) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 40 97 10997331 473703523 = (11801381, 575145767) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 40 57 11801381 575145767 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 40 17 11836841 580765517 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 181 58 58 27 239 8 29 cML_z0 rIL_z0 896 17 0 11836841 580765517 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 181 58 58 27 239 8 = (11836841, 580765517) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v0 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v0 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 41 896 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 181 58 58 27 = (137088, 14326816, 5132330) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 133 58 58 27 80 102 0 = 770563 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 133 58 58 27 80 22 770563 = 5057507 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 133 58 58 27 22 0 5057507 = 5294821 := by decide +kernel
private theorem hTR_v0 : triRankFastB 133 181 58 58 27 = 5294821 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 40 257 0 0 = (728651, 32808935) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 40 217 728651 32808935 = (3857752, 202646808) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 40 177 3857752 202646808 = (6117112, 402622448) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 40 137 6117112 402622448 = (6952872, 508036483) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 40 97 6952872 508036483 = (6976721, 511862518) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 40 57 6976721 511862518 = (6976721, 511862518) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 40 17 6976721 511862518 = (6976721, 511862518) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 181 58 58 27 239 41 29 cML_v0 rIL_v0 896 17 0 6976721 511862518 = (6976721, 511862518) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 181 58 58 27 239 41 = (6976721, 511862518) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof11stage0 :
    skewCheck cell11.lo cell11.hi 25000 8 ⟨133, 181, 58, 58, 27, 41, 125⟩ = true := by
  change skewCheck 2751 2900 25000 8 ⟨133, 181, 58, 58, 27, 41, 125⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763]
private theorem hMF_z1 : cFastB 54 54 25 225 54 54 = 780 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_z1 : buildCMid 54 54 25 225 (nmin (171 + 1) 54) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 11 780 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 171 54 54 25 225 11 27 cML_z1 rIL_z1 780 40 239 0 0 = (847651, 12731185) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 171 54 54 25 225 11 27 cML_z1 rIL_z1 780 40 199 847651 12731185 = (4300786, 98189797) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 171 54 54 25 225 11 27 cML_z1 rIL_z1 780 40 159 4300786 98189797 = (6934945, 254108434) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 171 54 54 25 225 11 27 cML_z1 rIL_z1 780 40 119 6934945 254108434 = (8321105, 389879788) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 171 54 54 25 225 11 27 cML_z1 rIL_z1 780 40 79 8321105 389879788 = (8591860, 425650805) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 171 54 54 25 225 11 27 cML_z1 rIL_z1 780 40 39 8591860 425650805 = (8591860, 425650805) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 171 54 54 25 225 11 27 cML_z1 rIL_z1 780 39 0 8591860 425650805 = (8591860, 425650805) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 171 54 54 25 225 11 = (8591860, 425650805) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 54 + 225 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  exact hPK_z1_6
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767]
private theorem hMF_v1 : cFastB 54 54 25 225 54 54 = 780 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_v1 : buildCMid 54 54 25 225 (nmin (171 + 1) 54) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 30 780 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 171 54 54 25 = (113100, 11145745, 3941015) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 126 54 54 25 80 92 0 = 715360 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 126 54 54 25 80 12 715360 = 4123480 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 126 54 54 25 12 0 4123480 = 4166341 := by decide +kernel
private theorem hTR_v1 : triRankFastB 126 171 54 54 25 = 4166341 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 171 54 54 25 225 30 27 cML_v1 rIL_v1 780 40 239 0 0 = (734601, 24995913) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 171 54 54 25 225 30 27 cML_v1 rIL_v1 780 40 199 734601 24995913 = (3603214, 154162229) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 171 54 54 25 225 30 27 cML_v1 rIL_v1 780 40 159 3603214 154162229 = (5553094, 312019389) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 171 54 54 25 225 30 27 cML_v1 rIL_v1 780 40 119 5553094 312019389 = (6263119, 396051040) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 171 54 54 25 225 30 27 cML_v1 rIL_v1 780 40 79 6263119 396051040 = (6279911, 398608475) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 171 54 54 25 225 30 27 cML_v1 rIL_v1 780 40 39 6279911 398608475 = (6279911, 398608475) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 171 54 54 25 225 30 27 cML_v1 rIL_v1 780 39 0 6279911 398608475 = (6279911, 398608475) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 171 54 54 25 225 30 = (6279911, 398608475) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 54 + 225 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  exact hPK_v1_6

theorem proof11stage1 :
    skewCheck cell11.lo cell11.hi 25000 11 ⟨126, 171, 54, 54, 25, 30, 123⟩ = true := by
  change skewCheck 2751 2900 25000 11 ⟨126, 171, 54, 54, 25, 30, 123⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741]
private theorem hMF_z2 : cFastB 53 53 25 219 53 53 = 754 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_z2 : buildCMid 53 53 25 219 (nmin (166 + 1) 53) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 14 754 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 166 53 53 25 219 14 27 cML_z2 rIL_z2 754 40 232 0 0 = (800051, 14418626) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 166 53 53 25 219 14 27 cML_z2 rIL_z2 754 40 192 800051 14418626 = (3928818, 104205438) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 166 53 53 25 219 14 27 cML_z2 rIL_z2 754 40 152 3928818 104205438 = (6182458, 249135298) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 166 53 53 25 219 14 27 cML_z2 rIL_z2 754 40 112 6182458 249135298 = (7229954, 356630411) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 166 53 53 25 219 14 27 cML_z2 rIL_z2 754 40 72 7229954 356630411 = (7341079, 371684963) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 166 53 53 25 219 14 27 cML_z2 rIL_z2 754 40 32 7341079 371684963 = (7341079, 371684963) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 166 53 53 25 219 14 27 cML_z2 rIL_z2 754 32 0 7341079 371684963 = (7341079, 371684963) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 166 53 53 25 219 14 = (7341079, 371684963) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740]
private theorem hMF_v2 : cFastB 53 53 25 219 53 53 = 754 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_v2 : buildCMid 53 53 25 219 (nmin (166 + 1) 53) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 24 754 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 166 53 53 25 = (105937, 10148840, 3625388) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 122 53 53 25 80 87 0 = 710072 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 122 53 53 25 80 7 710072 = 3749090 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 122 53 53 25 7 0 3749090 = 3758960 := by decide +kernel
private theorem hTR_v2 : triRankFastB 122 166 53 53 25 = 3758960 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 166 53 53 25 219 24 27 cML_v2 rIL_v2 754 40 232 0 0 = (740551, 20754746) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 166 53 53 25 219 24 27 cML_v2 rIL_v2 754 40 192 740551 20754746 = (3567018, 132206999) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 166 53 53 25 219 24 27 cML_v2 rIL_v2 754 40 152 3567018 132206999 = (5473938, 276573259) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 166 53 53 25 219 24 27 cML_v2 rIL_v2 754 40 112 5473938 276573259 = (6181019, 356564645) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 166 53 53 25 219 24 27 cML_v2 rIL_v2 754 40 72 6181019 356564645 = (6200038, 359355502) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 166 53 53 25 219 24 27 cML_v2 rIL_v2 754 40 32 6200038 359355502 = (6200038, 359355502) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 166 53 53 25 219 24 27 cML_v2 rIL_v2 754 32 0 6200038 359355502 = (6200038, 359355502) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 166 53 53 25 219 24 = (6200038, 359355502) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof11stage2 :
    skewCheck cell11.lo cell11.hi 25000 14 ⟨122, 166, 53, 53, 25, 24, 124⟩ = true := by
  change skewCheck 2751 2900 25000 14 ⟨122, 166, 53, 53, 25, 24, 124⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697]
private theorem hMF_z3 : cFastB 52 52 24 219 52 52 = 725 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 52 52 24 219 (nmin (167 + 1) 52) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 17 725 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 167 52 52 24 219 17 26 cML_z3 rIL_z3 725 40 231 0 0 = (788151, 16569201) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 167 52 52 24 219 17 26 cML_z3 rIL_z3 725 40 191 788151 16569201 = (3757836, 113369230) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 167 52 52 24 219 17 26 cML_z3 rIL_z3 725 40 151 3757836 113369230 = (5830496, 256510210) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 167 52 52 24 219 17 26 cML_z3 rIL_z3 725 40 111 5830496 256510210 = (6743781, 354417297) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 167 52 52 24 219 17 26 cML_z3 rIL_z3 725 40 71 6743781 354417297 = (6814413, 364299026) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 167 52 52 24 219 17 26 cML_z3 rIL_z3 725 40 31 6814413 364299026 = (6814413, 364299026) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 167 52 52 24 219 17 26 cML_z3 rIL_z3 725 31 0 6814413 364299026 = (6814413, 364299026) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 167 52 52 24 219 17 = (6814413, 364299026) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 52 + 219 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem hMF_v3 : cFastB 52 52 24 219 52 52 = 725 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 52 52 24 219 (nmin (167 + 1) 52) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 20 725 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 167 52 52 24 = (102950, 9890450, 3454450) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 123 52 52 24 80 88 0 = 674849 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 123 52 52 24 80 8 674849 = 3695715 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 123 52 52 24 8 0 3695715 = 3709845 := by decide +kernel
private theorem hTR_v3 : triRankFastB 123 167 52 52 24 = 3709845 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 167 52 52 24 219 20 26 cML_v3 rIL_v3 725 40 231 0 0 = (770301, 18505737) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 167 52 52 24 219 20 26 cML_v3 rIL_v3 725 40 191 770301 18505737 = (3651834, 121715436) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 167 52 52 24 219 20 26 cML_v3 rIL_v3 725 40 151 3651834 121715436 = (5625414, 264694696) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 167 52 52 24 219 20 26 cML_v3 rIL_v3 725 40 111 5625414 264694696 = (6440779, 354658571) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 167 52 52 24 219 20 26 cML_v3 rIL_v3 725 40 71 6440779 354658571 = (6483903, 360832973) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 167 52 52 24 219 20 26 cML_v3 rIL_v3 725 40 31 6483903 360832973 = (6483903, 360832973) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 167 52 52 24 219 20 26 cML_v3 rIL_v3 725 31 0 6483903 360832973 = (6483903, 360832973) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 167 52 52 24 219 20 = (6483903, 360832973) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 52 + 219 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof11stage3 :
    skewCheck cell11.lo cell11.hi 25000 17 ⟨123, 167, 52, 52, 24, 20, 125⟩ = true := by
  change skewCheck 2751 2900 25000 17 ⟨123, 167, 52, 52, 24, 20, 125⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem hMF_z4 : cFastB 46 46 21 196 46 46 = 572 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_z4 : buildCMid 46 46 21 196 (nmin (150 + 1) 46) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 16 572 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 150 46 46 21 196 16 23 cML_z4 rIL_z4 572 40 202 0 0 = (692951, 13879626) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 150 46 46 21 196 16 23 cML_z4 rIL_z4 572 40 162 692951 13879626 = (2762231, 86101737) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 150 46 46 21 196 16 23 cML_z4 rIL_z4 572 40 122 2762231 86101737 = (3972871, 174491057) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 150 46 46 21 196 16 23 cML_z4 rIL_z4 572 40 82 3972871 174491057 = (4296542, 209540292) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 150 46 46 21 196 16 23 cML_z4 rIL_z4 572 40 42 4296542 209540292 = (4296779, 209574543) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 150 46 46 21 196 16 23 cML_z4 rIL_z4 572 40 2 4296779 209574543 = (4296779, 209574543) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 150 46 46 21 196 16 23 cML_z4 rIL_z4 572 2 0 4296779 209574543 = (4296779, 209574543) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 150 46 46 21 196 16 = (4296779, 209574543) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565]
private theorem hMF_v4 : cFastB 46 46 21 196 46 46 = 572 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_v4 : buildCMid 46 46 21 196 (nmin (150 + 1) 46) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 17 572 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 150 46 46 21 = (73216, 6305585, 2170850) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 110 46 46 21 80 71 0 = 583016 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 110 46 46 21 71 0 583016 = 2354137 := by decide +kernel
private theorem hTR_v4 : triRankFastB 110 150 46 46 21 = 2354137 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 150 46 46 21 196 17 23 cML_v4 rIL_v4 572 40 202 0 0 = (687001, 14447788) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 150 46 46 21 196 17 23 cML_v4 rIL_v4 572 40 162 687001 14447788 = (2731573, 88030039) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 150 46 46 21 196 17 23 cML_v4 rIL_v4 572 40 122 2731573 88030039 = (3916213, 175833999) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 150 46 46 21 196 17 23 cML_v4 rIL_v4 572 40 82 3916213 175833999 = (4218538, 208833423) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 150 46 46 21 196 17 23 cML_v4 rIL_v4 572 40 42 4218538 208833423 = (4218591, 208841197) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 150 46 46 21 196 17 23 cML_v4 rIL_v4 572 40 2 4218591 208841197 = (4218591, 208841197) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 150 46 46 21 196 17 23 cML_v4 rIL_v4 572 2 0 4218591 208841197 = (4218591, 208841197) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 150 46 46 21 196 17 = (4218591, 208841197) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof11stage4 :
    skewCheck cell11.lo cell11.hi 25000 16 ⟨110, 150, 46, 46, 21, 17, 125⟩ = true := by
  change skewCheck 2751 2900 25000 16 ⟨110, 150, 46, 46, 21, 17, 125⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 455, 472, 488, 503, 517, 530, 542, 553, 563, 572, 580, 587, 593, 598, 602, 605, 607]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576]
private theorem hMF_z5 : cFastB 49 49 18 210 49 49 = 608 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 608 = 24 := by decide +kernel
private theorem hML_z5 : buildCMid 49 49 18 210 (nmin (161 + 1) 49) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 18 608 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 161 49 49 18 210 18 24 cML_z5 rIL_z5 608 40 219 0 0 = (746110, 16437181) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 161 49 49 18 210 18 24 cML_z5 rIL_z5 608 40 179 746110 16437181 = (3123820, 101737747) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 161 49 49 18 210 18 24 cML_z5 rIL_z5 608 40 139 3123820 101737747 = (4639020, 213227107) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 161 49 49 18 210 18 24 cML_z5 rIL_z5 608 40 99 4639020 213227107 = (5186640, 273906412) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 161 49 49 18 210 18 24 cML_z5 rIL_z5 608 40 59 5186640 273906412 = (5198154, 275567533) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 161 49 49 18 210 18 24 cML_z5 rIL_z5 608 40 19 5198154 275567533 = (5198154, 275567533) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 161 49 49 18 210 18 24 cML_z5 rIL_z5 608 19 0 5198154 275567533 = (5198154, 275567533) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 161 49 49 18 210 18 = (5198154, 275567533) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 49 + 210 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 455, 472, 488, 503, 517, 530, 542, 553, 563, 572, 580, 587, 593, 598, 602, 605, 607]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601]
private theorem hMF_v5 : cFastB 49 49 18 210 49 49 = 608 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 608 = 24 := by decide +kernel
private theorem hML_v5 : buildCMid 49 49 18 210 (nmin (161 + 1) 49) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 15 608 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 161 49 49 18 = (83600, 7718864, 2573778) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 118 49 49 18 80 82 0 = 570088 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 118 49 49 18 80 2 570088 = 2886390 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 118 49 49 18 2 0 2886390 = 2886859 := by decide +kernel
private theorem hTR_v5 : triRankFastB 118 161 49 49 18 = 2886859 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 161 49 49 18 210 15 24 cML_v5 rIL_v5 608 40 219 0 0 = (763951, 14537434) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 161 49 49 18 210 15 24 cML_v5 rIL_v5 608 40 179 763951 14537434 = (3219207, 94602148) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 161 49 49 18 210 15 24 cML_v5 rIL_v5 608 40 139 3219207 94602148 = (4818567, 206812548) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 161 49 49 18 210 15 24 cML_v5 rIL_v5 608 40 99 4818567 206812548 = (5447528, 274589722) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 161 49 49 18 210 15 24 cML_v5 rIL_v5 608 40 59 5447528 274589722 = (5472179, 278053844) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 161 49 49 18 210 15 24 cML_v5 rIL_v5 608 40 19 5472179 278053844 = (5472179, 278053844) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 161 49 49 18 210 15 24 cML_v5 rIL_v5 608 19 0 5472179 278053844 = (5472179, 278053844) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 161 49 49 18 210 15 = (5472179, 278053844) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 49 + 210 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof11stage5 :
    skewCheck cell11.lo cell11.hi 25000 18 ⟨118, 161, 49, 49, 18, 15, 127⟩ = true := by
  change skewCheck 2751 2900 25000 18 ⟨118, 161, 49, 49, 18, 15, 127⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem hMF_z6 : cFastB 43 43 16 186 43 43 = 476 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_z6 : buildCMid 43 43 16 186 (nmin (143 + 1) 43) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 16 476 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 143 43 43 16 186 16 21 cML_z6 rIL_z6 476 40 189 0 0 = (647424, 13002850) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 143 43 43 16 186 16 21 cML_z6 rIL_z6 476 40 149 647424 13002850 = (2236207, 72495362) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 143 43 43 16 186 16 21 cML_z6 rIL_z6 476 40 109 2236207 72495362 = (3075287, 136244602) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 143 43 43 16 186 16 21 cML_z6 rIL_z6 476 40 69 3075287 136244602 = (3222417, 152323371) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 143 43 43 16 186 16 21 cML_z6 rIL_z6 476 40 29 3222417 152323371 = (3222417, 152323371) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 143 43 43 16 186 16 21 cML_z6 rIL_z6 476 29 0 3222417 152323371 = (3222417, 152323371) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 143 43 43 16 186 16 = (3222417, 152323371) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 43 + 186 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem hMF_v6 : cFastB 43 43 16 186 43 43 = 476 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_v6 : buildCMid 43 43 16 186 (nmin (143 + 1) 43) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 13 476 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 143 43 43 16 = (58310, 4774756, 1577702) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 105 43 43 16 80 64 0 = 510692 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 105 43 43 16 64 0 510692 = 1801367 := by decide +kernel
private theorem hTR_v6 : triRankFastB 105 143 43 43 16 = 1801367 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 143 43 43 16 186 13 21 cML_v6 rIL_v6 476 40 189 0 0 = (665172, 11362714) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 143 43 43 16 186 13 21 cML_v6 rIL_v6 476 40 149 665172 11362714 = (2317810, 67761587) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 143 43 43 16 186 13 21 cML_v6 rIL_v6 476 40 109 2317810 67761587 = (3222770, 133494667) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 143 43 43 16 186 13 21 cML_v6 rIL_v6 476 40 69 3222770 133494667 = (3413646, 153844723) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 143 43 43 16 186 13 21 cML_v6 rIL_v6 476 40 29 3413646 153844723 = (3413646, 153844723) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 143 43 43 16 186 13 21 cML_v6 rIL_v6 476 29 0 3413646 153844723 = (3413646, 153844723) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 143 43 43 16 186 13 = (3413646, 153844723) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 43 + 186 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof11stage6 :
    skewCheck cell11.lo cell11.hi 25000 16 ⟨105, 143, 43, 43, 16, 13, 125⟩ = true := by
  change skewCheck 2751 2900 25000 16 ⟨105, 143, 43, 43, 16, 13, 125⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem hMF_z7 : cFastB 40 40 15 172 40 40 = 416 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem hML_z7 : buildCMid 40 40 15 172 (nmin (132 + 1) 40) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 416 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 132 40 40 15 172 15 20 cML_z7 rIL_z7 416 40 172 0 0 = (584531, 11187500) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 132 40 40 15 172 15 20 cML_z7 rIL_z7 416 40 132 584531 11187500 = (1798137, 57964741) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 132 40 40 15 172 15 20 cML_z7 rIL_z7 416 40 92 1798137 57964741 = (2346382, 99995069) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 132 40 40 15 172 15 20 cML_z7 rIL_z7 416 40 52 2346382 99995069 = (2388281, 104532136) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 132 40 40 15 172 15 20 cML_z7 rIL_z7 416 40 12 2388281 104532136 = (2388281, 104532136) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 132 40 40 15 172 15 20 cML_z7 rIL_z7 416 12 0 2388281 104532136 = (2388281, 104532136) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 132 40 40 15 172 15 = (2388281, 104532136) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 40 + 172 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402]
private theorem hMF_v7 : cFastB 40 40 15 172 40 40 = 416 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem hML_v7 : buildCMid 40 40 15 172 (nmin (132 + 1) 40) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 11 416 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 132 40 40 15 = (47008, 3556488, 1183640) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 97 40 40 15 80 53 0 = 488539 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 97 40 40 15 53 0 488539 = 1342067 := by decide +kernel
private theorem hTR_v7 : triRankFastB 97 132 40 40 15 = 1342067 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 132 40 40 15 172 11 20 cML_v7 rIL_v7 416 40 172 0 0 = (608051, 9203892) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 132 40 40 15 172 11 20 cML_v7 rIL_v7 416 40 132 608051 9203892 = (1898570, 53094118) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 132 40 40 15 172 11 20 cML_v7 rIL_v7 416 40 92 1898570 53094118 = (2525210, 98386717) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 132 40 40 15 172 11 20 cML_v7 rIL_v7 416 40 52 2525210 98386717 = (2598661, 106045749) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 132 40 40 15 172 11 20 cML_v7 rIL_v7 416 40 12 2598661 106045749 = (2598661, 106045749) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 132 40 40 15 172 11 20 cML_v7 rIL_v7 416 12 0 2598661 106045749 = (2598661, 106045749) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 132 40 40 15 172 11 = (2598661, 106045749) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 40 + 172 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof11stage7 :
    skewCheck cell11.lo cell11.hi 25000 15 ⟨97, 132, 40, 40, 15, 11, 119⟩ = true := by
  change skewCheck 2751 2900 25000 15 ⟨97, 132, 40, 40, 15, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem hMF_z8 : cFastB 38 37 15 162 37 38 = 383 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 383 = 19 := by decide +kernel
private theorem hML_z8 : buildCMid 38 37 15 162 (nmin (124 + 1) 37) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 15 383 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 124 38 37 15 162 15 19 cML_z8 rIL_z8 383 40 160 0 0 = (535852, 10284041) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 124 38 37 15 162 15 19 cML_z8 rIL_z8 383 40 120 535852 10284041 = (1520044, 49676943) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 124 38 37 15 162 15 19 cML_z8 rIL_z8 383 40 80 1520044 49676943 = (1892379, 78391509) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 124 38 37 15 162 15 19 cML_z8 rIL_z8 383 40 40 1892379 78391509 = (1900758, 79302912) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 124 38 37 15 162 15 19 cML_z8 rIL_z8 383 40 0 1900758 79302912 = (1900758, 79302912) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 124 38 37 15 162 15 = (1900758, 79302912) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 38 + 162 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  exact hPK_z8_4
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364]
private theorem hMF_v8 : cFastB 38 37 15 162 37 38 = 383 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 383 = 19 := by decide +kernel
private theorem hML_v8 : buildCMid 38 37 15 162 (nmin (124 + 1) 37) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 10 383 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 124 38 37 15 = (40617, 2890009, 976710) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 91 38 37 15 80 45 0 = 477611 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 91 38 37 15 45 0 477611 = 1084589 := by decide +kernel
private theorem hTR_v8 : triRankFastB 91 124 38 37 15 = 1084589 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 124 38 37 15 162 10 19 cML_v8 rIL_v8 383 40 160 0 0 = (565224, 8014102) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 124 38 37 15 162 10 19 cML_v8 rIL_v8 383 40 120 565224 8014102 = (1638685, 44855284) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 124 38 37 15 162 10 19 cML_v8 rIL_v8 383 40 80 1638685 44855284 = (2100426, 78086468) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 124 38 37 15 162 10 19 cML_v8 rIL_v8 383 40 40 2100426 78086468 = (2127556, 80882300) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 124 38 37 15 162 10 19 cML_v8 rIL_v8 383 40 0 2127556 80882300 = (2127556, 80882300) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 124 38 37 15 162 10 = (2127556, 80882300) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 38 + 162 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  exact hPK_v8_4

theorem proof11stage8 :
    skewCheck cell11.lo cell11.hi 25000 15 ⟨91, 124, 38, 37, 15, 10, 120⟩ = true := by
  change skewCheck 2751 2900 25000 15 ⟨91, 124, 38, 37, 15, 10, 120⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)


end Koala7039
