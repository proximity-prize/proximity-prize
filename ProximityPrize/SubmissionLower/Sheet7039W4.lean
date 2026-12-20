import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell4 : WindowCert :=
  { lo := 761, hi := 875
    ones := ![
    ⟨208, 283, 91, 91, 42, 12, 36743⟩,
    ⟨208, 283, 91, 91, 42, 12, 36743⟩,
    ⟨208, 283, 91, 91, 42, 12, 36743⟩,
    ⟨208, 283, 91, 91, 42, 12, 36743⟩,
    ⟨208, 283, 91, 91, 42, 12, 36743⟩,
    ⟨208, 283, 91, 91, 42, 12, 36743⟩,
    ⟨179, 243, 79, 79, 36, 5, 50017⟩,
    ⟨216, 293, 95, 95, 43, 14, 38113⟩,
    ⟨241, 328, 106, 106, 49, 22, 212401⟩,
    ⟨229, 312, 101, 101, 47, 17, 5498⟩]
    h0 := ⟨104, 141, 46, 46, 21, 2, 125⟩
    h1 := ⟨104, 141, 46, 46, 21, 2, 125⟩
    mI := 0
    skI := ⟨104, 213, 66, 66, 29, 300, 6⟩
    mT := 0
    skT := ⟨104, 213, 66, 66, 29, 300, 6⟩
    mU := 0
    skU := ⟨104, 213, 66, 66, 29, 300, 6⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1289, 1330, 1370, 1409, 1447, 1484, 1520, 1555, 1589, 1622, 1654, 1685, 1715, 1744, 1772, 1799, 1825, 1850, 1874, 1897, 1919, 1940, 1960, 1979, 1997, 2014, 2030, 2045, 2059, 2072, 2084, 2095, 2105, 2114, 2122, 2129, 2135, 2140, 2144, 2147, 2149]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118]
private theorem hMF_o4 : cFastB 91 91 42 374 91 91 = 2150 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2150 = 46 := by decide +kernel
private theorem hML_o4 : buildCMid 91 91 42 374 (nmin (283 + 1) 91) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 12 2150 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 283 91 91 42 = (512775, 83833875, 30162006) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 208 91 91 42 80 204 0 = 1151972 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 208 91 91 42 80 124 1151972 = 9609288 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 208 91 91 42 80 44 9609288 = 28216959 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 208 91 91 42 44 0 28216959 = 30884679 := by decide +kernel
private theorem hTR_o4 : triRankFastB 208 283 91 91 42 = 30884679 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 80 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 204 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 425 0 0 = (1508101, 24128165) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 385 1508101 24128165 = (10604691, 205832145) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 345 10604691 205832145 = (27995339, 730935896) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 305 27995339 730935896 = (43095713, 1671621788) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 265 43095713 1671621788 = (54785353, 2859986448) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 225 54785353 2859986448 = (63034993, 4025482308) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 185 63034993 4025482308 = (67845043, 4892991311) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 145 67845043 4892991311 = (69500758, 5253803370) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 105 69500758 5253803370 = (69601902, 5279392074) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 65 69601902 5279392074 = (69601902, 5279392074) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 40 25 69601902 5279392074 = (69601902, 5279392074) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 283 91 91 42 374 12 46 cML_o4 rIL_o4 2150 25 0 69601902 5279392074 = (69601902, 5279392074) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 283 91 91 42 374 12 = (69601902, 5279392074) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 91 + 374 = 40 + 425 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 425 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 4) = true := by
  change rowCheck 761 875 1 ⟨208, 283, 91, 91, 42, 12, 36743⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 998, 1033, 1067, 1100, 1132, 1163, 1193, 1222, 1250, 1277, 1303, 1328, 1352, 1375, 1397, 1418, 1438, 1457, 1475, 1492, 1508, 1523, 1537, 1550, 1562, 1573, 1583, 1592, 1600, 1607, 1613, 1618, 1622, 1625, 1627]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595]
private theorem hMF_o6 : cFastB 79 79 36 322 79 79 = 1628 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1628 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 79 36 322 (nmin (243 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1628 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 243 79 79 36 = (332926, 46801744, 16969976) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 179 79 79 36 80 164 0 = 1057404 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 179 79 79 36 80 84 1057404 = 8534007 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 179 79 79 36 80 4 8534007 = 17285042 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 179 79 79 36 4 0 17285042 = 17288577 := by decide +kernel
private theorem hTR_o6 : triRankFastB 179 243 79 79 36 = 17288577 := by
  apply triRankFastB_of_chunk
  rw [show 243 + 1 = 80 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 164 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 361 0 0 = (1311751, 11809621) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 321 1311751 11809621 = (9109415, 113291015) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 281 9109415 113291015 = (20649169, 426148722) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 241 20649169 426148722 = (29937735, 991023241) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 201 29937735 991023241 = (36631855, 1661595081) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 161 36631855 1661595081 = (40721176, 2230823083) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 121 40721176 2230823083 = (42326361, 2514009218) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 81 42326361 2514009218 = (42474908, 2545207286) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 41 42474908 2545207286 = (42474908, 2545207286) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 40 1 42474908 2545207286 = (42474908, 2545207286) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 243 79 79 36 322 5 40 cML_o6 rIL_o6 1628 1 0 42474908 2545207286 = (42474908, 2545207286) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 243 79 79 36 322 5 = (42474908, 2545207286) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 322 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 6) = true := by
  change rowCheck 761 875 1 ⟨179, 243, 79, 79, 36, 5, 50017⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1429, 1471, 1512, 1552, 1591, 1629, 1666, 1702, 1737, 1771, 1804, 1836, 1867, 1897, 1926, 1954, 1981, 2007, 2032, 2056, 2079, 2101, 2122, 2142, 2161, 2179, 2196, 2212, 2227, 2241, 2254, 2266, 2277, 2287, 2296, 2304, 2311, 2317, 2322, 2326, 2329, 2331]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286]
private theorem hMF_o7 : cFastB 95 95 43 388 95 95 = 2332 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2332 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 43 388 (nmin (293 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 14 2332 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 293 95 95 43 = (574838, 97405308, 35244264) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 216 95 95 43 80 214 0 = 1252974 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 216 95 95 43 80 134 1252974 = 10216563 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 216 95 95 43 80 54 10216563 = 31194926 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 216 95 95 43 54 0 31194926 = 36044058 := by decide +kernel
private theorem hTR_o7 : triRankFastB 216 293 95 95 43 = 36044058 := by
  apply triRankFastB_of_chunk
  rw [show 293 + 1 = 80 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 214 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 443 0 0 = (1555701, 27999879) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 403 1555701 27999879 = (10965491, 234726239) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 363 10965491 234726239 = (30063194, 826274567) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 323 30063194 826274567 = (47240325, 1888736839) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 283 47240325 1888736839 = (60729085, 3252667639) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 243 60729085 3252667639 = (70486645, 4626710439) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 203 70486645 4626710439 = (76513005, 5712369233) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 163 76513005 5712369233 = (78964300, 6247561955) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 123 78964300 6247561955 = (79245084, 6318860418) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 83 79245084 6318860418 = (79245084, 6318860418) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 43 79245084 6318860418 = (79245084, 6318860418) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 40 3 79245084 6318860418 = (79245084, 6318860418) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 293 95 95 43 388 14 48 cML_o7 rIL_o7 2332 3 0 79245084 6318860418 = (79245084, 6318860418) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 293 95 95 43 388 14 = (79245084, 6318860418) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 388 = 40 + 443 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 443 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 7) = true := by
  change rowCheck 761 875 1 ⟨216, 293, 95, 95, 43, 14, 38113⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1575, 1625, 1675, 1724, 1772, 1819, 1865, 1910, 1954, 1997, 2039, 2080, 2120, 2159, 2197, 2234, 2270, 2305, 2339, 2372, 2404, 2435, 2465, 2494, 2522, 2549, 2575, 2600, 2624, 2647, 2669, 2690, 2710, 2729, 2747, 2764, 2780, 2795, 2809, 2822, 2834, 2845, 2855, 2864, 2872, 2879, 2885, 2890, 2894, 2897, 2899]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842, 1893, 1945, 1997, 2050, 2103, 2157, 2211, 2266, 2321, 2377, 2433, 2490, 2547, 2605, 2663, 2722, 2781, 2841]
private theorem hMF_o8 : cFastB 106 106 49 434 106 106 = 2900 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2900 = 53 := by decide +kernel
private theorem hML_o8 : buildCMid 106 106 49 434 (nmin (328 + 1) 106) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 22 2900 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 328 106 106 49 = (800400, 151767875, 54866650) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 241 106 106 49 50 279 0 = 338423 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 241 106 106 49 50 229 338423 = 2636998 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 241 106 106 49 50 179 2636998 = 9122470 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 241 106 106 49 50 129 9122470 = 21869310 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 241 106 106 49 50 79 21869310 = 41238613 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 241 106 106 49 50 29 41238613 = 54758935 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 241 106 106 49 29 0 54758935 = 55747835 := by decide +kernel
private theorem hTR_o8 : triRankFastB 241 328 106 106 49 = 55747835 := by
  apply triRankFastB_of_chunk
  rw [show 328 + 1 = 50 + 279 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 279 = 50 + 229 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 229 = 50 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 179 = 50 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 129 = 50 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 79 = 50 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 512 0 0 = (627595, 15683586) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 484 627595 15683586 = (4451471, 121738258) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 456 4451471 121738258 = (13971412, 415491197) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 428 13971412 415491197 = (30885524, 1000025563) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 400 30885524 1000025563 = (49175193, 1931894271) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 372 49175193 1931894271 = (65324555, 3177454284) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 344 65324555 3177454284 = (79205751, 4635605496) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 316 79205751 4635605496 = (90813347, 6179929284) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 288 90813347 6179929284 = (100147343, 7683104048) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 260 100147343 7683104048 = (107207739, 9017808188) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 232 107207739 9017808188 = (111994536, 10056719873) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 204 111994536 10056719873 = (114558230, 10685016601) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 176 114558230 10685016601 = (115388563, 10912174839) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 148 115388563 10912174839 = (115444834, 10929167162) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 120 115444834 10929167162 = (115444834, 10929167162) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 92 115444834 10929167162 = (115444834, 10929167162) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 64 115444834 10929167162 = (115444834, 10929167162) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 36 115444834 10929167162 = (115444834, 10929167162) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 28 8 115444834 10929167162 = (115444834, 10929167162) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 328 106 106 49 434 22 53 cML_o8 rIL_o8 2900 8 0 115444834 10929167162 = (115444834, 10929167162) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 328 106 106 49 434 22 = (115444834, 10929167162) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 106 + 434 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 8) = true := by
  change rowCheck 761 875 1 ⟨241, 328, 106, 106, 49, 22, 212401⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1559, 1605, 1650, 1694, 1737, 1779, 1820, 1860, 1899, 1937, 1974, 2010, 2045, 2079, 2112, 2144, 2175, 2205, 2234, 2262, 2289, 2315, 2340, 2364, 2387, 2409, 2430, 2450, 2469, 2487, 2504, 2520, 2535, 2549, 2562, 2574, 2585, 2595, 2604, 2612, 2619, 2625, 2630, 2634, 2637, 2639]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947, 985, 1023, 1062, 1101, 1141, 1181, 1222, 1263, 1305, 1347, 1390, 1433, 1477, 1521, 1566, 1611, 1657, 1703, 1750, 1797, 1845, 1893, 1942, 1991, 2041, 2091, 2142, 2193, 2245, 2297, 2350, 2403, 2457, 2511, 2566, 2621]
private theorem hMF_o9 : cFastB 101 101 47 413 101 101 = 2640 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2640 = 51 := by decide +kernel
private theorem hML_o9 : buildCMid 101 101 47 413 (nmin (312 + 1) 101) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 17 2640 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 312 101 101 47 = (693000, 125020280, 45273760) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 229 101 101 47 50 263 0 = 319427 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 229 101 101 47 50 213 319427 = 2519241 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 229 101 101 47 50 163 2519241 = 8725559 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 229 101 101 47 50 113 8725559 = 20828090 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 229 101 101 47 50 63 20828090 = 37957400 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 229 101 101 47 50 13 37957400 = 45692710 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 229 101 101 47 13 0 45692710 = 45792810 := by decide +kernel
private theorem hTR_o9 : triRankFastB 229 312 101 101 47 = 45792810 := by
  apply triRankFastB_of_chunk
  rw [show 312 + 1 = 50 + 263 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 263 = 50 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 213 = 50 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 163 = 50 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 113 = 50 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 63 = 50 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 486 0 0 = (604110, 12076406) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 458 604110 12076406 = (4277297, 95596440) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 430 4277297 95596440 = (13398609, 331524811) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 402 13398609 331524811 = (29058435, 807420238) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 374 29058435 807420238 = (44889943, 1573937183) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 346 44889943 1573937183 = (58785838, 2607425677) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 318 58785838 2607425677 = (70617826, 3817225093) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 290 70617826 3817225093 = (80380054, 5088350557) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 262 80380054 5088350557 = (88072522, 6304895509) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 234 88072522 6304895509 = (93695230, 7350953389) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 206 93695230 7350953389 = (97249963, 8111012489) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 178 97249963 8111012489 = (98895326, 8508413488) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 150 98895326 8508413488 = (99268664, 8609028764) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 122 99268664 8609028764 = (99272252, 8610103230) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 94 99272252 8610103230 = (99272252, 8610103230) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 66 99272252 8610103230 = (99272252, 8610103230) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 38 99272252 8610103230 = (99272252, 8610103230) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 28 10 99272252 8610103230 = (99272252, 8610103230) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 312 101 101 47 413 17 51 cML_o9 rIL_o9 2640 10 0 99272252 8610103230 = (99272252, 8610103230) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 312 101 101 47 413 17 = (99272252, 8610103230) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 101 + 413 = 28 + 486 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 486 = 28 + 458 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 458 = 28 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 430 = 28 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 402 = 28 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 374 = 28 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 346 = 28 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 318 = 28 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 290 = 28 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 262 = 28 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 234 = 28 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 206 = 28 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 178 = 28 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 150 = 28 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 122 = 28 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 94 = 28 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 66 = 28 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 38 = 28 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  exact hPK_o9_18
private theorem row_o9_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 9) = true := by
  change rowCheck 761 875 1 ⟨229, 312, 101, 101, 47, 17, 5498⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567]
private theorem hMF_h0 : cFastB 46 46 21 187 46 46 = 572 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_h0 : buildCMid 46 46 21 187 (nmin (141 + 1) 46) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 572 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 141 46 46 21 = (68068, 5553977, 2014331) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 104 46 46 21 80 62 0 = 653308 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 104 46 46 21 62 0 653308 = 2064013 := by decide +kernel
private theorem hTR_h0 : triRankFastB 104 141 46 46 21 = 2064013 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 141 46 46 21 187 2 23 cML_h0 rIL_h0 572 40 193 0 0 = (722701, 4356007) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 141 46 46 21 187 2 23 cML_h0 rIL_h0 572 40 153 722701 4356007 = (3014621, 42110938) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 141 46 46 21 187 2 23 cML_h0 rIL_h0 572 40 113 3014621 42110938 = (4538091, 118666422) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 141 46 46 21 187 2 23 cML_h0 rIL_h0 572 40 73 4538091 118666422 = (5153761, 172391114) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 141 46 46 21 187 2 23 cML_h0 rIL_h0 572 40 33 5153761 172391114 = (5192690, 176985881) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 141 46 46 21 187 2 23 cML_h0 rIL_h0 572 33 0 5192690 176985881 = (5192690, 176985881) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 141 46 46 21 187 2 = (5192690, 176985881) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 46 + 187 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  exact hPK_h0_5
private theorem row_h0_ok : rowCheck cell4.lo cell4.hi 2 (cell4.h0) = true := by
  change rowCheck 761 875 2 ⟨104, 141, 46, 46, 21, 2, 125⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window4_ok : windowCheck cell4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978, 1021, 1064, 1108]
private theorem hMF_z0 : cFastB 66 66 29 279 66 66 = 1140 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 66 66 29 279 (nmin (213 + 1) 66) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 23 1140 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 305 0 0 = (1026151, 27717667) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 265 1026151 27717667 = (6397469, 206678861) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 225 6397469 206678861 = (11717774, 545051833) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 185 11717774 545051833 = (15214094, 905944833) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 145 15214094 905944833 = (16887039, 1143528930) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 105 16887039 1143528930 = (17100626, 1181250620) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 65 17100626 1181250620 = (17100626, 1181250620) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 40 25 17100626 1181250620 = (17100626, 1181250620) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 213 66 66 29 279 23 33 cML_z0 rIL_z0 1140 25 0 17100626 1181250620 = (17100626, 1181250620) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 213 66 66 29 279 23 = (17100626, 1181250620) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 66 + 279 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v0 : cFastB 66 66 29 279 66 66 = 1140 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 66 66 29 279 (nmin (213 + 1) 66) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 53 1140 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 213 66 66 29 = (206340, 25268575, 8765065) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 156 66 66 29 80 134 0 = 777874 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 156 66 66 29 80 54 777874 = 6500499 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 156 66 66 29 54 0 6500499 = 9353091 := by decide +kernel
private theorem hTR_v0 : triRankFastB 156 213 66 66 29 = 9353091 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 305 0 0 = (847651, 48332527) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 265 847651 48332527 = (5143792, 321249852) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 225 5143792 321249852 = (9064632, 690236692) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 185 9064632 690236692 = (11161472, 969786480) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 145 11161472 969786480 = (11594311, 1042939736) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 105 11594311 1042939736 = (11594311, 1042939736) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 65 11594311 1042939736 = (11594311, 1042939736) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 40 25 11594311 1042939736 = (11594311, 1042939736) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 213 66 66 29 279 53 33 cML_v0 rIL_v0 1140 25 0 11594311 1042939736 = (11594311, 1042939736) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 213 66 66 29 279 53 = (11594311, 1042939736) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 66 + 279 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof4stage0 :
    skewCheck cell4.lo cell4.hi 25000 23 ⟨156, 213, 66, 66, 29, 53, 362⟩ = true := by
  change skewCheck 761 875 25000 23 ⟨156, 213, 66, 66, 29, 53, 362⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883, 927, 972, 1017]
private theorem hMF_z1 : cFastB 63 63 26 271 63 63 = 1026 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem hML_z1 : buildCMid 63 63 26 271 (nmin (208 + 1) 63) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 26 1026 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 294 0 0 = (978551, 29369408) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 254 978551 29369408 = (5786183, 209729528) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 214 5786183 209729528 = (10172183, 516095828) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 174 10172183 516095828 = (12916583, 816294128) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 134 12916583 816294128 = (14025944, 980017478) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 94 14025944 980017478 = (14084789, 990725744) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 54 14084789 990725744 = (14084789, 990725744) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 40 14 14084789 990725744 = (14084789, 990725744) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 208 63 63 26 271 26 32 cML_z1 rIL_z1 1026 14 0 14084789 990725744 = (14084789, 990725744) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 208 63 63 26 271 26 = (14084789, 990725744) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 63 + 271 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  exact hPK_z1_8
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v1 : cFastB 63 63 26 271 63 63 = 1026 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem hML_v1 : buildCMid 63 63 26 271 (nmin (208 + 1) 63) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 37 1026 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 208 63 63 26 = (182115, 21715461, 7337007) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 152 63 63 26 80 129 0 = 694020 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 152 63 63 26 80 49 694020 = 5890833 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 152 63 63 26 49 0 5890833 = 8054952 := by decide +kernel
private theorem hTR_v1 : triRankFastB 152 208 63 63 26 = 8054952 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 294 0 0 = (913101, 37451790) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 254 913101 37451790 = (5346280, 252919240) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 214 5346280 252919240 = (9271720, 570898780) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 174 9271720 570898780 = (11555560, 845865520) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 134 11555560 845865520 = (12242005, 953920599) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 94 12242005 953920599 = (12246391, 954774925) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 54 12246391 954774925 = (12246391, 954774925) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 40 14 12246391 954774925 = (12246391, 954774925) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 208 63 63 26 271 37 32 cML_v1 rIL_v1 1026 14 0 12246391 954774925 = (12246391, 954774925) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 208 63 63 26 271 37 = (12246391, 954774925) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 63 + 271 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  exact hPK_v1_8

theorem proof4stage1 :
    skewCheck cell4.lo cell4.hi 25000 26 ⟨152, 208, 63, 63, 26, 37, 358⟩ = true := by
  change skewCheck 761 875 25000 26 ⟨152, 208, 63, 63, 26, 37, 358⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

end Koala7039
