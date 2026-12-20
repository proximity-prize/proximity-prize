import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m203_276_89_89_41_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_m203_276_89_89_41_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027]
private theorem hMF_m203_276_89_89_41_9 : cFastB 89 89 41 365 89 89 = 2058 := by decide +kernel
private theorem hsB_m203_276_89_89_41_9 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem hML_m203_276_89_89_41_9 : buildCMid 89 89 41 365 (nmin (276 + 1) 89) 0 = cML_m203_276_89_89_41_9 := by decide +kernel
private theorem hRL_m203_276_89_89_41_9 : buildRInf 9 2058 200 1 = rIL_m203_276_89_89_41_9 := by decide +kernel
theorem hTS_m203_276_89_89_41_9 : triStatsFast 276 89 89 41 = (478485, 76320244, 27518288) := by decide +kernel
private theorem hTR_m203_276_89_89_41_9_0 : triRankChunk 203 89 89 41 80 197 0 = 1144090 := by decide +kernel
private theorem hTR_m203_276_89_89_41_9_1 : triRankChunk 203 89 89 41 80 117 1144090 = 9471156 := by decide +kernel
private theorem hTR_m203_276_89_89_41_9_2 : triRankChunk 203 89 89 41 80 37 9471156 = 26534587 := by decide +kernel
private theorem hTR_m203_276_89_89_41_9_3 : triRankChunk 203 89 89 41 37 0 26534587 = 28143051 := by decide +kernel
theorem hTR_m203_276_89_89_41_9 : triRankFastB 203 276 89 89 41 = 28143051 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_m203_276_89_89_41_9_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_m203_276_89_89_41_9_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_m203_276_89_89_41_9_2]
  exact hTR_m203_276_89_89_41_9_3
private theorem hPK_m203_276_89_89_41_9_0 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 414 0 0 = (1484301, 19295106) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_1 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 374 1484301 19295106 = (10424291, 171077716) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_2 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 334 10424291 171077716 = (26968444, 623768120) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_3 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 294 26968444 623768120 = (41211661, 1460936636) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_4 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 254 41211661 1460936636 = (52201621, 2537183016) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_5 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 214 52201621 2537183016 = (59898781, 3595338196) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_6 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 174 59898781 3595338196 = (64304921, 4372330394) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_7 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 134 64304921 4372330394 = (65758861, 4682757703) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_8 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 94 65758861 4682757703 = (65833562, 4701305411) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_9 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 54 65833562 4701305411 = (65833562, 4701305411) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_10 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 40 14 65833562 4701305411 = (65833562, 4701305411) := by decide +kernel
private theorem hPK_m203_276_89_89_41_9_11 : pluckerChunk 276 89 89 41 365 9 45 cML_m203_276_89_89_41_9 rIL_m203_276_89_89_41_9 2058 14 0 65833562 4701305411 = (65833562, 4701305411) := by decide +kernel
theorem hPK_m203_276_89_89_41_9 : pluckerUGFast 276 89 89 41 365 9 = (65833562, 4701305411) := by
  apply pluckerUGFast_of_chunk hMF_m203_276_89_89_41_9 hsB_m203_276_89_89_41_9 hML_m203_276_89_89_41_9 hRL_m203_276_89_89_41_9
  rw [show 89 + 365 = 40 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_0]
  rw [show 414 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_1]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_2]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_3]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_4]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_5]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_6]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_7]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_8]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_9]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_89_89_41_9_10]
  exact hPK_m203_276_89_89_41_9_11

private def cML_m194_264_85_85_39_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877, 1879]
private def rIL_m194_264_85_85_39_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836]
private theorem hMF_m194_264_85_85_39_12 : cFastB 85 85 39 349 85 85 = 1880 := by decide +kernel
private theorem hsB_m194_264_85_85_39_12 : Nat.sqrt 1880 = 43 := by decide +kernel
private theorem hML_m194_264_85_85_39_12 : buildCMid 85 85 39 349 (nmin (264 + 1) 85) 0 = cML_m194_264_85_85_39_12 := by decide +kernel
private theorem hRL_m194_264_85_85_39_12 : buildRInf 12 1880 200 1 = rIL_m194_264_85_85_39_12 := by decide +kernel
theorem hTS_m194_264_85_85_39_12 : triStatsFast 264 85 85 39 = (418300, 63806260, 22966320) := by decide +kernel
private theorem hTR_m194_264_85_85_39_12_0 : triRankChunk 194 85 85 39 80 185 0 = 1085335 := by decide +kernel
private theorem hTR_m194_264_85_85_39_12_1 : triRankChunk 194 85 85 39 80 105 1085335 = 9009075 := by decide +kernel
private theorem hTR_m194_264_85_85_39_12_2 : triRankChunk 194 85 85 39 80 25 9009075 = 22980615 := by decide +kernel
private theorem hTR_m194_264_85_85_39_12_3 : triRankChunk 194 85 85 39 25 0 22980615 = 23495415 := by decide +kernel
theorem hTR_m194_264_85_85_39_12 : triRankFastB 194 264 85 85 39 = 23495415 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_m194_264_85_85_39_12_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m194_264_85_85_39_12_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m194_264_85_85_39_12_2]
  exact hTR_m194_264_85_85_39_12_3
private theorem hPK_m194_264_85_85_39_12_0 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 394 0 0 = (1395051, 22322424) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_1 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 354 1395051 22322424 = (9747791, 189294754) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_2 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 314 9747791 189294754 = (23869013, 659107306) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_3 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 274 23869013 659107306 = (35395528, 1448213402) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_4 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 234 35395528 1448213402 = (43919168, 2369549602) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_5 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 194 43919168 2369549602 = (49434808, 3183177002) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_6 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 154 49434808 3183177002 = (51978484, 3655785750) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_7 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 114 51978484 3655785750 = (52383412, 3745333458) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_8 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 74 52383412 3745333458 = (52383412, 3745333458) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_9 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 40 34 52383412 3745333458 = (52383412, 3745333458) := by decide +kernel
private theorem hPK_m194_264_85_85_39_12_10 : pluckerChunk 264 85 85 39 349 12 43 cML_m194_264_85_85_39_12 rIL_m194_264_85_85_39_12 1880 34 0 52383412 3745333458 = (52383412, 3745333458) := by decide +kernel
theorem hPK_m194_264_85_85_39_12 : pluckerUGFast 264 85 85 39 349 12 = (52383412, 3745333458) := by
  apply pluckerUGFast_of_chunk hMF_m194_264_85_85_39_12 hsB_m194_264_85_85_39_12 hML_m194_264_85_85_39_12 hRL_m194_264_85_85_39_12
  rw [show 85 + 349 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_0]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_1]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_2]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_3]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_4]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_5]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_6]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_7]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_8]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_m194_264_85_85_39_12_9]
  exact hPK_m194_264_85_85_39_12_10

private def cML_m186_253_82_82_39_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1019, 1057, 1094, 1130, 1165, 1199, 1232, 1264, 1295, 1325, 1354, 1382, 1409, 1435, 1460, 1484, 1507, 1529, 1550, 1570, 1589, 1607, 1624, 1640, 1655, 1669, 1682, 1694, 1705, 1715, 1724, 1732, 1739, 1745, 1750, 1754, 1757, 1759]
private def rIL_m186_253_82_82_39_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755]
private theorem hMF_m186_253_82_82_39_14 : cFastB 82 82 39 335 82 82 = 1760 := by decide +kernel
private theorem hsB_m186_253_82_82_39_14 : Nat.sqrt 1760 = 41 := by decide +kernel
private theorem hML_m186_253_82_82_39_14 : buildCMid 82 82 39 335 (nmin (253 + 1) 82) 0 = cML_m186_253_82_82_39_14 := by decide +kernel
private theorem hRL_m186_253_82_82_39_14 : buildRInf 14 1760 200 1 = rIL_m186_253_82_82_39_14 := by decide +kernel
theorem hTS_m186_253_82_82_39_14 : triStatsFast 253 82 82 39 = (374880, 54848200, 19891340) := by decide +kernel
private theorem hTR_m186_253_82_82_39_14_0 : triRankChunk 186 82 82 39 80 174 0 = 1077469 := by decide +kernel
private theorem hTR_m186_253_82_82_39_14_1 : triRankChunk 186 82 82 39 80 94 1077469 = 8820755 := by decide +kernel
private theorem hTR_m186_253_82_82_39_14_2 : triRankChunk 186 82 82 39 80 14 8820755 = 20081535 := by decide +kernel
private theorem hTR_m186_253_82_82_39_14_3 : triRankChunk 186 82 82 39 14 0 20081535 = 20180235 := by decide +kernel
theorem hTR_m186_253_82_82_39_14 : triRankFastB 186 253 82 82 39 = 20180235 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_m186_253_82_82_39_14_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_m186_253_82_82_39_14_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_m186_253_82_82_39_14_2]
  exact hTR_m186_253_82_82_39_14_3
private theorem hPK_m186_253_82_82_39_14_0 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 377 0 0 = (1317701, 23722319) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_1 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 337 1317701 23722319 = (9161491, 196302679) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_2 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 297 9161491 196302679 = (21464179, 660431502) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_3 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 257 21464179 660431502 = (31128810, 1384540474) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_4 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 217 31128810 1384540474 = (37977810, 2169357674) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_5 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 177 37977810 2169357674 = (42010810, 2789646853) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_6 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 137 42010810 2789646853 = (43383945, 3052319226) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_7 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 97 43383945 3052319226 = (43451100, 3067501071) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_8 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 57 43451100 3067501071 = (43451100, 3067501071) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_9 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 40 17 43451100 3067501071 = (43451100, 3067501071) := by decide +kernel
private theorem hPK_m186_253_82_82_39_14_10 : pluckerChunk 253 82 82 39 335 14 41 cML_m186_253_82_82_39_14 rIL_m186_253_82_82_39_14 1760 17 0 43451100 3067501071 = (43451100, 3067501071) := by decide +kernel
theorem hPK_m186_253_82_82_39_14 : pluckerUGFast 253 82 82 39 335 14 = (43451100, 3067501071) := by
  apply pluckerUGFast_of_chunk hMF_m186_253_82_82_39_14 hsB_m186_253_82_82_39_14 hML_m186_253_82_82_39_14 hRL_m186_253_82_82_39_14
  rw [show 82 + 335 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_0]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_1]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_2]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_3]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_4]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_5]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_6]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_7]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_8]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_m186_253_82_82_39_14_9]
  exact hPK_m186_253_82_82_39_14_10

private def cML_m167_227_73_73_35_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_m167_227_73_73_35_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_m167_227_73_73_35_5 : cFastB 73 73 35 300 73 73 = 1404 := by decide +kernel
private theorem hsB_m167_227_73_73_35_5 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_m167_227_73_73_35_5 : buildCMid 73 73 35 300 (nmin (227 + 1) 73) 0 = cML_m167_227_73_73_35_5 := by decide +kernel
private theorem hRL_m167_227_73_73_35_5 : buildRInf 5 1404 200 1 = rIL_m167_227_73_73_35_5 := by decide +kernel
theorem hTS_m167_227_73_73_35_5 : triStatsFast 227 73 73 35 = (268866, 35258418, 12701454) := by decide +kernel
private theorem hTR_m167_227_73_73_35_5_0 : triRankChunk 167 73 73 35 80 148 0 = 958140 := by decide +kernel
private theorem hTR_m167_227_73_73_35_5_1 : triRankChunk 167 73 73 35 80 68 958140 = 7767655 := by decide +kernel
private theorem hTR_m167_227_73_73_35_5_2 : triRankChunk 167 73 73 35 68 0 7767655 = 13032809 := by decide +kernel
theorem hTR_m167_227_73_73_35_5 : triRankFastB 167 227 73 73 35 = 13032809 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_73_73_35_5_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_73_73_35_5_1]
  exact hTR_m167_227_73_73_35_5_2
private theorem hPK_m167_227_73_73_35_5_0 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 333 0 0 = (1216551, 10955397) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_1 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 293 1216551 10955397 = (8253137, 104324629) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_2 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 253 8253137 104324629 = (17238974, 383393046) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_3 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 213 17238974 383393046 = (24150935, 847779383) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_4 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 173 24150935 847779383 = (28817455, 1345051983) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_5 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 133 28817455 1345051983 = (31243135, 1696534295) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_6 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 93 31243135 1696534295 = (31802325, 1797252257) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_7 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 53 31802325 1797252257 = (31804547, 1797732793) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_8 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 40 13 31804547 1797732793 = (31804547, 1797732793) := by decide +kernel
private theorem hPK_m167_227_73_73_35_5_9 : pluckerChunk 227 73 73 35 300 5 37 cML_m167_227_73_73_35_5 rIL_m167_227_73_73_35_5 1404 13 0 31804547 1797732793 = (31804547, 1797732793) := by decide +kernel
theorem hPK_m167_227_73_73_35_5 : pluckerUGFast 227 73 73 35 300 5 = (31804547, 1797732793) := by
  apply pluckerUGFast_of_chunk hMF_m167_227_73_73_35_5 hsB_m167_227_73_73_35_5 hML_m167_227_73_73_35_5 hRL_m167_227_73_73_35_5
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_5_8]
  exact hPK_m167_227_73_73_35_5_9

private def cML_m159_216_69_69_32_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_m159_216_69_69_32_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906, 949, 992, 1036, 1080, 1125, 1170, 1216]
private theorem hMF_m159_216_69_69_32_24 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem hsB_m159_216_69_69_32_24 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_m159_216_69_69_32_24 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_m159_216_69_69_32_24 := by decide +kernel
private theorem hRL_m159_216_69_69_32_24 : buildRInf 24 1254 200 1 = rIL_m159_216_69_69_32_24 := by decide +kernel
theorem hTS_m159_216_69_69_32_24 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem hTR_m159_216_69_69_32_24_0 : triRankChunk 159 69 69 32 80 137 0 = 898406 := by decide +kernel
private theorem hTR_m159_216_69_69_32_24_1 : triRankChunk 159 69 69 32 80 57 898406 = 7208325 := by decide +kernel
private theorem hTR_m159_216_69_69_32_24_2 : triRankChunk 159 69 69 32 57 0 7208325 = 10586153 := by decide +kernel
theorem hTR_m159_216_69_69_32_24 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_m159_216_69_69_32_24_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_m159_216_69_69_32_24_1]
  exact hTR_m159_216_69_69_32_24_2
private theorem hPK_m159_216_69_69_32_24_0 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 314 0 0 = (1038051, 29076696) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_1 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 274 1038051 29076696 = (6707121, 218749587) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_2 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 234 6707121 218749587 = (12725978, 590870202) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_3 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 194 12725978 590870202 = (16738618, 998070422) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_4 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 154 16738618 998070422 = (18745114, 1279891002) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_5 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 114 18745114 1279891002 = (19063273, 1335766205) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_6 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 74 19063273 1335766205 = (19063273, 1335766205) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_7 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 40 34 19063273 1335766205 = (19063273, 1335766205) := by decide +kernel
private theorem hPK_m159_216_69_69_32_24_8 : pluckerChunk 216 69 69 32 285 24 35 cML_m159_216_69_69_32_24 rIL_m159_216_69_69_32_24 1254 34 0 19063273 1335766205 = (19063273, 1335766205) := by decide +kernel
theorem hPK_m159_216_69_69_32_24 : pluckerUGFast 216 69 69 32 285 24 = (19063273, 1335766205) := by
  apply pluckerUGFast_of_chunk hMF_m159_216_69_69_32_24 hsB_m159_216_69_69_32_24 hML_m159_216_69_69_32_24 hRL_m159_216_69_69_32_24
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_24_7]
  exact hPK_m159_216_69_69_32_24_8

private def cML_m149_203_64_64_29_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_m149_203_64_64_29_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055]
private theorem hMF_m149_203_64_64_29_9 : cFastB 64 64 29 267 64 64 = 1080 := by decide +kernel
private theorem hsB_m149_203_64_64_29_9 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_m149_203_64_64_29_9 : buildCMid 64 64 29 267 (nmin (203 + 1) 64) 0 = cML_m149_203_64_64_29_9 := by decide +kernel
private theorem hRL_m149_203_64_64_29_9 : buildRInf 9 1080 200 1 = rIL_m149_203_64_64_29_9 := by decide +kernel
theorem hTS_m149_203_64_64_29_9 : triStatsFast 203 64 64 29 = (185760, 21728070, 7667240) := by decide +kernel
private theorem hTR_m149_203_64_64_29_9_0 : triRankChunk 149 64 64 29 80 124 0 = 802985 := by decide +kernel
private theorem hTR_m149_203_64_64_29_9_1 : triRankChunk 149 64 64 29 80 44 802985 = 6344899 := by decide +kernel
private theorem hTR_m149_203_64_64_29_9_2 : triRankChunk 149 64 64 29 44 0 6344899 = 8043054 := by decide +kernel
theorem hTR_m149_203_64_64_29_9 : triRankFastB 149 203 64 64 29 = 8043054 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_64_64_29_9_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_64_64_29_9_1]
  exact hTR_m149_203_64_64_29_9_2
private theorem hPK_m149_203_64_64_29_9_0 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 291 0 0 = (1049951, 13660309) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_1 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 251 1049951 13660309 = (6459487, 116300674) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_2 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 211 6459487 116300674 = (11860794, 365086827) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_3 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 171 11860794 365086827 = (15546394, 679151427) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_4 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 131 15546394 679151427 = (17504075, 921739682) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_5 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 91 17504075 921739682 = (17939620, 990997369) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_6 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 51 17939620 990997369 = (17940209, 991112643) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_7 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 40 11 17940209 991112643 = (17940209, 991112643) := by decide +kernel
private theorem hPK_m149_203_64_64_29_9_8 : pluckerChunk 203 64 64 29 267 9 32 cML_m149_203_64_64_29_9 rIL_m149_203_64_64_29_9 1080 11 0 17940209 991112643 = (17940209, 991112643) := by decide +kernel
theorem hPK_m149_203_64_64_29_9 : pluckerUGFast 203 64 64 29 267 9 = (17940209, 991112643) := by
  apply pluckerUGFast_of_chunk hMF_m149_203_64_64_29_9 hsB_m149_203_64_64_29_9 hML_m149_203_64_64_29_9 hRL_m149_203_64_64_29_9
  rw [show 64 + 267 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_9_7]
  exact hPK_m149_203_64_64_29_9_8

private def cML_m146_199_62_62_27_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_m146_199_62_62_27_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912, 951, 990]
private theorem hMF_m146_199_62_62_27_19 : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem hsB_m146_199_62_62_27_19 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_m146_199_62_62_27_19 : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_m146_199_62_62_27_19 := by decide +kernel
private theorem hRL_m146_199_62_62_27_19 : buildRInf 19 1008 200 1 = rIL_m146_199_62_62_27_19 := by decide +kernel
theorem hTS_m146_199_62_62_27_19 : triStatsFast 199 62 62 27 = (170352, 19503204, 6788586) := by decide +kernel
private theorem hTR_m146_199_62_62_27_19_0 : triRankChunk 146 62 62 27 80 120 0 = 755882 := by decide +kernel
private theorem hTR_m146_199_62_62_27_19_1 : triRankChunk 146 62 62 27 80 40 755882 = 5941783 := by decide +kernel
private theorem hTR_m146_199_62_62_27_19_2 : triRankChunk 146 62 62 27 40 0 5941783 = 7239969 := by decide +kernel
theorem hTR_m146_199_62_62_27_19 : triRankFastB 146 199 62 62 27 = 7239969 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_62_62_27_19_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_62_62_27_19_1]
  exact hTR_m146_199_62_62_27_19_2
private theorem hPK_m146_199_62_62_27_19_0 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 283 0 0 = (966651, 22246173) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_1 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 243 966651 22246173 = (5680081, 165893124) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_2 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 203 5680081 165893124 = (9935836, 432137961) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_3 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 163 9935836 432137961 = (12578796, 701767921) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_4 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 123 12578796 701767921 = (13618956, 847280797) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_5 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 83 13618956 847280797 = (13671921, 856486171) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_6 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 43 13671921 856486171 = (13671921, 856486171) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_7 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 40 3 13671921 856486171 = (13671921, 856486171) := by decide +kernel
private theorem hPK_m146_199_62_62_27_19_8 : pluckerChunk 199 62 62 27 261 19 31 cML_m146_199_62_62_27_19 rIL_m146_199_62_62_27_19 1008 3 0 13671921 856486171 = (13671921, 856486171) := by decide +kernel
theorem hPK_m146_199_62_62_27_19 : pluckerUGFast 199 62 62 27 261 19 = (13671921, 856486171) := by
  apply pluckerUGFast_of_chunk hMF_m146_199_62_62_27_19 hsB_m146_199_62_62_27_19 hML_m146_199_62_62_27_19 hRL_m146_199_62_62_27_19
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_19_7]
  exact hPK_m146_199_62_62_27_19_8

private def cML_m138_188_58_58_26_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_m138_188_58_58_26_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852]
private theorem hMF_m138_188_58_58_26_20 : cFastB 58 58 26 246 58 58 = 891 := by decide +kernel
private theorem hsB_m138_188_58_58_26_20 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_m138_188_58_58_26_20 : buildCMid 58 58 26 246 (nmin (188 + 1) 58) 0 = cML_m138_188_58_58_26_20 := by decide +kernel
private theorem hRL_m138_188_58_58_26_20 : buildRInf 20 891 200 1 = rIL_m138_188_58_58_26_20 := by decide +kernel
theorem hTS_m138_188_58_58_26_20 : triStatsFast 188 58 58 26 = (142560, 15400341, 5328522) := by decide +kernel
private theorem hTR_m138_188_58_58_26_20_0 : triRankChunk 138 58 58 26 80 109 0 = 709104 := by decide +kernel
private theorem hTR_m138_188_58_58_26_20_1 : triRankChunk 138 58 58 26 80 29 709104 = 5216943 := by decide +kernel
private theorem hTR_m138_188_58_58_26_20_2 : triRankChunk 138 58 58 26 29 0 5216943 = 5742417 := by decide +kernel
theorem hTR_m138_188_58_58_26_20 : triRankFastB 138 188 58 58 26 = 5742417 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_26_20_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_26_20_1]
  exact hTR_m138_188_58_58_26_20_2
private theorem hPK_m138_188_58_58_26_20_0 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 40 264 0 0 = (895251, 21501156) := by decide +kernel
private theorem hPK_m138_188_58_58_26_20_1 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 40 224 895251 21501156 = (4894789, 153772852) := by decide +kernel
private theorem hPK_m138_188_58_58_26_20_2 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 40 184 4894789 153772852 = (8160009, 373629512) := by decide +kernel
private theorem hPK_m138_188_58_58_26_20_3 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 40 144 8160009 373629512 = (9999629, 569583772) := by decide +kernel
private theorem hPK_m138_188_58_58_26_20_4 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 40 104 9999629 569583772 = (10478470, 637777082) := by decide +kernel
private theorem hPK_m138_188_58_58_26_20_5 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 40 64 10478470 637777082 = (10479239, 637915521) := by decide +kernel
private theorem hPK_m138_188_58_58_26_20_6 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 40 24 10479239 637915521 = (10479239, 637915521) := by decide +kernel
private theorem hPK_m138_188_58_58_26_20_7 : pluckerChunk 188 58 58 26 246 20 29 cML_m138_188_58_58_26_20 rIL_m138_188_58_58_26_20 891 24 0 10479239 637915521 = (10479239, 637915521) := by decide +kernel
theorem hPK_m138_188_58_58_26_20 : pluckerUGFast 188 58 58 26 246 20 = (10479239, 637915521) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_58_58_26_20 hsB_m138_188_58_58_26_20 hML_m138_188_58_58_26_20 hRL_m138_188_58_58_26_20
  rw [show 58 + 246 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_20_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_20_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_20_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_20_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_20_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_20_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_20_6]
  exact hPK_m138_188_58_58_26_20_7

private def cML_m134_183_57_57_26_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m134_183_57_57_26_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841]
private theorem hMF_m134_183_57_57_26_14 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem hsB_m134_183_57_57_26_14 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m134_183_57_57_26_14 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_m134_183_57_57_26_14 := by decide +kernel
private theorem hRL_m134_183_57_57_26_14 : buildRInf 14 864 200 1 = rIL_m134_183_57_57_26_14 := by decide +kernel
theorem hTS_m134_183_57_57_26_14 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem hTR_m134_183_57_57_26_14_0 : triRankChunk 134 57 57 26 80 104 0 = 705315 := by decide +kernel
private theorem hTR_m134_183_57_57_26_14_1 : triRankChunk 134 57 57 26 80 24 705315 = 4925975 := by decide +kernel
private theorem hTR_m134_183_57_57_26_14_2 : triRankChunk 134 57 57 26 24 0 4925975 = 5229525 := by decide +kernel
theorem hTR_m134_183_57_57_26_14 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_57_57_26_14_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_57_57_26_14_1]
  exact hTR_m134_183_57_57_26_14_2
private theorem hPK_m134_183_57_57_26_14_0 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 40 257 0 0 = (901201, 16236589) := by decide +kernel
private theorem hPK_m134_183_57_57_26_14_1 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 40 217 901201 16236589 = (4870453, 123065646) := by decide +kernel
private theorem hPK_m134_183_57_57_26_14_2 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 40 177 4870453 123065646 = (8107812, 319489251) := by decide +kernel
private theorem hPK_m134_183_57_57_26_14_3 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 40 137 8107812 319489251 = (9962772, 504642371) := by decide +kernel
private theorem hPK_m134_183_57_57_26_14_4 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 40 97 9962772 504642371 = (10489992, 576279551) := by decide +kernel
private theorem hPK_m134_183_57_57_26_14_5 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 40 57 10489992 576279551 = (10493596, 576895103) := by decide +kernel
private theorem hPK_m134_183_57_57_26_14_6 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 40 17 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem hPK_m134_183_57_57_26_14_7 : pluckerChunk 183 57 57 26 240 14 29 cML_m134_183_57_57_26_14 rIL_m134_183_57_57_26_14 864 17 0 10493596 576895103 = (10493596, 576895103) := by decide +kernel
theorem hPK_m134_183_57_57_26_14 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := by
  apply pluckerUGFast_of_chunk hMF_m134_183_57_57_26_14 hsB_m134_183_57_57_26_14 hML_m134_183_57_57_26_14 hRL_m134_183_57_57_26_14
  rw [show 57 + 240 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_14_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_14_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_14_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_14_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_14_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_14_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_14_6]
  exact hPK_m134_183_57_57_26_14_7

private def cML_m131_179_54_54_21_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_m131_179_54_54_21_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem hMF_m131_179_54_54_21_21 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem hsB_m131_179_54_54_21_21 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem hML_m131_179_54_54_21_21 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_m131_179_54_54_21_21 := by decide +kernel
private theorem hRL_m131_179_54_54_21_21 : buildRInf 21 748 200 1 = rIL_m131_179_54_54_21_21 := by decide +kernel
theorem hTS_m131_179_54_54_21_21 : triStatsFast 179 54 54 21 = (114444, 11736681, 3918585) := by decide +kernel
private theorem hTR_m131_179_54_54_21_21_0 : triRankChunk 131 54 54 21 80 100 0 = 610956 := by decide +kernel
private theorem hTR_m131_179_54_54_21_21_1 : triRankChunk 131 54 54 21 80 20 610956 = 4200234 := by decide +kernel
private theorem hTR_m131_179_54_54_21_21_2 : triRankChunk 131 54 54 21 20 0 4200234 = 4380029 := by decide +kernel
theorem hTR_m131_179_54_54_21_21 : triRankFastB 131 179 54 54 21 = 4380029 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_179_54_54_21_21_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_179_54_54_21_21_1]
  exact hTR_m131_179_54_54_21_21_2
private theorem hPK_m131_179_54_54_21_21_0 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 40 247 0 0 = (835751, 20910517) := by decide +kernel
private theorem hPK_m131_179_54_54_21_21_1 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 40 207 835751 20910517 = (4075007, 138343984) := by decide +kernel
private theorem hPK_m131_179_54_54_21_21_2 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 40 167 4075007 138343984 = (6448207, 310360224) := by decide +kernel
private theorem hPK_m131_179_54_54_21_21_3 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 40 127 6448207 310360224 = (7624608, 441249736) := by decide +kernel
private theorem hPK_m131_179_54_54_21_21_4 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 40 87 7624608 441249736 = (7786548, 464722895) := by decide +kernel
private theorem hPK_m131_179_54_54_21_21_5 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 40 47 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem hPK_m131_179_54_54_21_21_6 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 40 7 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem hPK_m131_179_54_54_21_21_7 : pluckerChunk 179 54 54 21 233 21 27 cML_m131_179_54_54_21_21 rIL_m131_179_54_54_21_21 748 7 0 7786548 464722895 = (7786548, 464722895) := by decide +kernel
theorem hPK_m131_179_54_54_21_21 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := by
  apply pluckerUGFast_of_chunk hMF_m131_179_54_54_21_21 hsB_m131_179_54_54_21_21 hML_m131_179_54_54_21_21 hRL_m131_179_54_54_21_21
  rw [show 54 + 233 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_21_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_21_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_21_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_21_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_21_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_21_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_21_6]
  exact hPK_m131_179_54_54_21_21_7

private def cML_m120_164_51_51_24_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_m120_164_51_51_24_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688]
private theorem hMF_m120_164_51_51_24_13 : cFastB 51 51 24 215 51 51 = 700 := by decide +kernel
private theorem hsB_m120_164_51_51_24_13 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_m120_164_51_51_24_13 : buildCMid 51 51 24 215 (nmin (164 + 1) 51) 0 = cML_m120_164_51_51_24_13 := by decide +kernel
private theorem hRL_m120_164_51_51_24_13 : buildRInf 13 700 200 1 = rIL_m120_164_51_51_24_13 := by decide +kernel
theorem hTS_m120_164_51_51_24_13 : triStatsFast 164 51 51 24 = (97650, 9211300, 3217100) := by decide +kernel
private theorem hTR_m120_164_51_51_24_13_0 : triRankChunk 120 51 51 24 80 85 0 = 644109 := by decide +kernel
private theorem hTR_m120_164_51_51_24_13_1 : triRankChunk 120 51 51 24 80 5 644109 = 3399989 := by decide +kernel
private theorem hTR_m120_164_51_51_24_13_2 : triRankChunk 120 51 51 24 5 0 3399989 = 3404084 := by decide +kernel
theorem hTR_m120_164_51_51_24_13 : triRankFastB 120 164 51 51 24 = 3404084 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_51_51_24_13_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_51_51_24_13_1]
  exact hTR_m120_164_51_51_24_13_2
private theorem hPK_m120_164_51_51_24_13_0 : pluckerChunk 164 51 51 24 215 13 26 cML_m120_164_51_51_24_13 rIL_m120_164_51_51_24_13 700 40 226 0 0 = (794101, 13517586) := by decide +kernel
private theorem hPK_m120_164_51_51_24_13_1 : pluckerChunk 164 51 51 24 215 13 26 cML_m120_164_51_51_24_13 rIL_m120_164_51_51_24_13 700 40 186 794101 13517586 = (3723974, 97262125) := by decide +kernel
private theorem hPK_m120_164_51_51_24_13_2 : pluckerChunk 164 51 51 24 215 13 26 cML_m120_164_51_51_24_13 rIL_m120_164_51_51_24_13 700 40 146 3723974 97262125 = (5769334, 230036565) := by decide +kernel
private theorem hPK_m120_164_51_51_24_13_3 : pluckerChunk 164 51 51 24 215 13 26 cML_m120_164_51_51_24_13 rIL_m120_164_51_51_24_13 700 40 106 5769334 230036565 = (6695104, 325447814) := by decide +kernel
private theorem hPK_m120_164_51_51_24_13_4 : pluckerChunk 164 51 51 24 215 13 26 cML_m120_164_51_51_24_13 rIL_m120_164_51_51_24_13 700 40 66 6695104 325447814 = (6780512, 337024967) := by decide +kernel
private theorem hPK_m120_164_51_51_24_13_5 : pluckerChunk 164 51 51 24 215 13 26 cML_m120_164_51_51_24_13 rIL_m120_164_51_51_24_13 700 40 26 6780512 337024967 = (6780512, 337024967) := by decide +kernel
private theorem hPK_m120_164_51_51_24_13_6 : pluckerChunk 164 51 51 24 215 13 26 cML_m120_164_51_51_24_13 rIL_m120_164_51_51_24_13 700 26 0 6780512 337024967 = (6780512, 337024967) := by decide +kernel
theorem hPK_m120_164_51_51_24_13 : pluckerUGFast 164 51 51 24 215 13 = (6780512, 337024967) := by
  apply pluckerUGFast_of_chunk hMF_m120_164_51_51_24_13 hsB_m120_164_51_51_24_13 hML_m120_164_51_51_24_13 hRL_m120_164_51_51_24_13
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_13_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_13_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_13_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_13_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_13_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_13_5]
  exact hPK_m120_164_51_51_24_13_6

private def cML_m112_153_47_47_19_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_m112_153_47_47_19_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem hMF_m112_153_47_47_19_19 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem hsB_m112_153_47_47_19_19 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem hML_m112_153_47_47_19_19 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_m112_153_47_47_19_19 := by decide +kernel
private theorem hRL_m112_153_47_47_19_19 : buildRInf 19 580 200 1 = rIL_m112_153_47_47_19_19 := by decide +kernel
theorem hTS_m112_153_47_47_19_19 : triStatsFast 153 47 47 19 = (75690, 6649700, 2264320) := by decide +kernel
private theorem hTR_m112_153_47_47_19_19_0 : triRankChunk 112 47 47 19 80 74 0 = 574622 := by decide +kernel
private theorem hTR_m112_153_47_47_19_19_1 : triRankChunk 112 47 47 19 74 0 574622 = 2471961 := by decide +kernel
theorem hTR_m112_153_47_47_19_19 : triRankFastB 112 153 47 47 19 = 2471961 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_m112_153_47_47_19_19_0]
  exact hTR_m112_153_47_47_19_19_1
private theorem hPK_m112_153_47_47_19_19_0 : pluckerChunk 153 47 47 19 200 19 24 cML_m112_153_47_47_19_19 rIL_m112_153_47_47_19_19 580 40 207 0 0 = (692951, 15958479) := by decide +kernel
private theorem hPK_m112_153_47_47_19_19_1 : pluckerChunk 153 47 47 19 200 19 24 cML_m112_153_47_47_19_19 rIL_m112_153_47_47_19_19 580 40 167 692951 15958479 = (2777638, 94657984) := by decide +kernel
private theorem hPK_m112_153_47_47_19_19_2 : pluckerChunk 153 47 47 19 200 19 24 cML_m112_153_47_47_19_19 rIL_m112_153_47_47_19_19 580 40 127 2777638 94657984 = (4000878, 187364984) := by decide +kernel
private theorem hPK_m112_153_47_47_19_19_3 : pluckerChunk 153 47 47 19 200 19 24 cML_m112_153_47_47_19_19 rIL_m112_153_47_47_19_19 580 40 87 4000878 187364984 = (4324609, 223347205) := by decide +kernel
private theorem hPK_m112_153_47_47_19_19_4 : pluckerChunk 153 47 47 19 200 19 24 cML_m112_153_47_47_19_19 rIL_m112_153_47_47_19_19 580 40 47 4324609 223347205 = (4324726, 223364588) := by decide +kernel
private theorem hPK_m112_153_47_47_19_19_5 : pluckerChunk 153 47 47 19 200 19 24 cML_m112_153_47_47_19_19 rIL_m112_153_47_47_19_19 580 40 7 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem hPK_m112_153_47_47_19_19_6 : pluckerChunk 153 47 47 19 200 19 24 cML_m112_153_47_47_19_19 rIL_m112_153_47_47_19_19 580 7 0 4324726 223364588 = (4324726, 223364588) := by decide +kernel
theorem hPK_m112_153_47_47_19_19 : pluckerUGFast 153 47 47 19 200 19 = (4324726, 223364588) := by
  apply pluckerUGFast_of_chunk hMF_m112_153_47_47_19_19 hsB_m112_153_47_47_19_19 hML_m112_153_47_47_19_19 hRL_m112_153_47_47_19_19
  rw [show 47 + 200 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_19_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_19_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_19_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_19_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_19_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_19_5]
  exact hPK_m112_153_47_47_19_19_6

private def cML_m97_132_40_40_16_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_m97_132_40_40_16_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_m97_132_40_40_16_16 : cFastB 40 40 16 172 40 40 = 425 := by decide +kernel
private theorem hsB_m97_132_40_40_16_16 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem hML_m97_132_40_40_16_16 : buildCMid 40 40 16 172 (nmin (132 + 1) 40) 0 = cML_m97_132_40_40_16_16 := by decide +kernel
private theorem hRL_m97_132_40_40_16_16 : buildRInf 16 425 200 1 = rIL_m97_132_40_40_16_16 := by decide +kernel
theorem hTS_m97_132_40_40_16_16 : triStatsFast 132 40 40 16 = (48025, 3633750, 1220192) := by decide +kernel
private theorem hTR_m97_132_40_40_16_16_0 : triRankChunk 97 40 40 16 80 53 0 = 498793 := by decide +kernel
private theorem hTR_m97_132_40_40_16_16_1 : triRankChunk 97 40 40 16 53 0 498793 = 1370468 := by decide +kernel
theorem hTR_m97_132_40_40_16_16 : triRankFastB 97 132 40 40 16 = 1370468 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_m97_132_40_40_16_16_0]
  exact hTR_m97_132_40_40_16_16_1
private theorem hPK_m97_132_40_40_16_16_0 : pluckerChunk 132 40 40 16 172 16 20 cML_m97_132_40_40_16_16 rIL_m97_132_40_40_16_16 425 40 172 0 0 = (582348, 11699790) := by decide +kernel
private theorem hPK_m97_132_40_40_16_16_1 : pluckerChunk 132 40 40 16 172 16 20 cML_m97_132_40_40_16_16 rIL_m97_132_40_40_16_16 425 40 132 582348 11699790 = (1806979, 59959000) := by decide +kernel
private theorem hPK_m97_132_40_40_16_16_2 : pluckerChunk 132 40 40 16 172 16 20 cML_m97_132_40_40_16_16 rIL_m97_132_40_40_16_16 425 40 92 1806979 59959000 = (2351735, 102150594) := by decide +kernel
private theorem hPK_m97_132_40_40_16_16_3 : pluckerChunk 132 40 40 16 172 16 20 cML_m97_132_40_40_16_16 rIL_m97_132_40_40_16_16 425 40 52 2351735 102150594 = (2389699, 106287747) := by decide +kernel
private theorem hPK_m97_132_40_40_16_16_4 : pluckerChunk 132 40 40 16 172 16 20 cML_m97_132_40_40_16_16 rIL_m97_132_40_40_16_16 425 40 12 2389699 106287747 = (2389699, 106287747) := by decide +kernel
private theorem hPK_m97_132_40_40_16_16_5 : pluckerChunk 132 40 40 16 172 16 20 cML_m97_132_40_40_16_16 rIL_m97_132_40_40_16_16 425 12 0 2389699 106287747 = (2389699, 106287747) := by decide +kernel
theorem hPK_m97_132_40_40_16_16 : pluckerUGFast 132 40 40 16 172 16 = (2389699, 106287747) := by
  apply pluckerUGFast_of_chunk hMF_m97_132_40_40_16_16 hsB_m97_132_40_40_16_16 hML_m97_132_40_40_16_16 hRL_m97_132_40_40_16_16
  rw [show 40 + 172 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_16_0]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_16_1]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_16_2]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_16_3]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_16_4]
  exact hPK_m97_132_40_40_16_16_5

private def cML_m84_115_35_35_17_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_m84_115_35_35_17_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337]
private theorem hMF_m84_115_35_35_17_6 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem hsB_m84_115_35_35_17_6 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem hML_m84_115_35_35_17_6 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_m84_115_35_35_17_6 := by decide +kernel
private theorem hRL_m84_115_35_35_17_6 : buildRInf 6 342 200 1 = rIL_m84_115_35_35_17_6 := by decide +kernel
theorem hTS_m84_115_35_35_17_6 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem hTR_m84_115_35_35_17_6_0 : triRankChunk 84 35 35 17 80 36 0 = 450803 := by decide +kernel
private theorem hTR_m84_115_35_35_17_6_1 : triRankChunk 84 35 35 17 36 0 450803 = 825920 := by decide +kernel
theorem hTR_m84_115_35_35_17_6 : triRankFastB 84 115 35 35 17 = 825920 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_m84_115_35_35_17_6_0]
  exact hTR_m84_115_35_35_17_6_1
private theorem hPK_m84_115_35_35_17_6_0 : pluckerChunk 115 35 35 17 150 6 18 cML_m84_115_35_35_17_6 rIL_m84_115_35_35_17_6 342 40 145 0 0 = (527208, 5451619) := by decide +kernel
private theorem hPK_m84_115_35_35_17_6_1 : pluckerChunk 115 35 35 17 150 6 18 cML_m84_115_35_35_17_6 rIL_m84_115_35_35_17_6 342 40 105 527208 5451619 = (1425402, 33263984) := by decide +kernel
private theorem hPK_m84_115_35_35_17_6_2 : pluckerChunk 115 35 35 17 150 6 18 cML_m84_115_35_35_17_6 rIL_m84_115_35_35_17_6 342 40 65 1425402 33263984 = (1779182, 57240621) := by decide +kernel
private theorem hPK_m84_115_35_35_17_6_3 : pluckerChunk 115 35 35 17 150 6 18 cML_m84_115_35_35_17_6 rIL_m84_115_35_35_17_6 342 40 25 1779182 57240621 = (1792118, 58508368) := by decide +kernel
private theorem hPK_m84_115_35_35_17_6_4 : pluckerChunk 115 35 35 17 150 6 18 cML_m84_115_35_35_17_6 rIL_m84_115_35_35_17_6 342 25 0 1792118 58508368 = (1792118, 58508368) := by decide +kernel
theorem hPK_m84_115_35_35_17_6 : pluckerUGFast 115 35 35 17 150 6 = (1792118, 58508368) := by
  apply pluckerUGFast_of_chunk hMF_m84_115_35_35_17_6 hsB_m84_115_35_35_17_6 hML_m84_115_35_35_17_6 hRL_m84_115_35_35_17_6
  rw [show 35 + 150 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_6_0]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_6_1]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_6_2]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m84_115_35_35_17_6_3]
  exact hPK_m84_115_35_35_17_6_4

private def cML_m77_105_32_32_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_m77_105_32_32_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem hMF_m77_105_32_32_14_14 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem hsB_m77_105_32_32_14_14 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_m77_105_32_32_14_14 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_m77_105_32_32_14_14 := by decide +kernel
private theorem hRL_m77_105_32_32_14_14 : buildRInf 14 285 200 1 = rIL_m77_105_32_32_14_14 := by decide +kernel
theorem hTS_m77_105_32_32_14_14 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem hTR_m77_105_32_32_14_14_0 : triRankChunk 77 32 32 14 80 26 0 = 409294 := by decide +kernel
private theorem hTR_m77_105_32_32_14_14_1 : triRankChunk 77 32 32 14 26 0 409294 = 580040 := by decide +kernel
theorem hTR_m77_105_32_32_14_14 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_m77_105_32_32_14_14_0]
  exact hTR_m77_105_32_32_14_14_1
private theorem hPK_m77_105_32_32_14_14_0 : pluckerChunk 105 32 32 14 137 14 16 cML_m77_105_32_32_14_14 rIL_m77_105_32_32_14_14 285 40 129 0 0 = (396212, 7607695) := by decide +kernel
private theorem hPK_m77_105_32_32_14_14_1 : pluckerChunk 105 32 32 14 137 14 16 cML_m77_105_32_32_14_14 rIL_m77_105_32_32_14_14 285 40 89 396212 7607695 = (898512, 29313995) := by decide +kernel
private theorem hPK_m77_105_32_32_14_14_2 : pluckerChunk 105 32 32 14 137 14 16 cML_m77_105_32_32_14_14 rIL_m77_105_32_32_14_14 285 40 49 898512 29313995 = (984117, 35781496) := by decide +kernel
private theorem hPK_m77_105_32_32_14_14_3 : pluckerChunk 105 32 32 14 137 14 16 cML_m77_105_32_32_14_14 rIL_m77_105_32_32_14_14 285 40 9 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem hPK_m77_105_32_32_14_14_4 : pluckerChunk 105 32 32 14 137 14 16 cML_m77_105_32_32_14_14 rIL_m77_105_32_32_14_14 285 9 0 984117 35781496 = (984117, 35781496) := by decide +kernel
theorem hPK_m77_105_32_32_14_14 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := by
  apply pluckerUGFast_of_chunk hMF_m77_105_32_32_14_14 hsB_m77_105_32_32_14_14 hML_m77_105_32_32_14_14 hRL_m77_105_32_32_14_14
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_14_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_14_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_14_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_14_3]
  exact hPK_m77_105_32_32_14_14_4

private def cML_m72_98_29_29_13_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_m72_98_29_29_13_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem hMF_m72_98_29_29_13_6 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem hsB_m72_98_29_29_13_6 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem hML_m72_98_29_29_13_6 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_m72_98_29_29_13_6 := by decide +kernel
private theorem hRL_m72_98_29_29_13_6 : buildRInf 6 238 200 1 = rIL_m72_98_29_29_13_6 := by decide +kernel
theorem hTS_m72_98_29_29_13_6 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem hTR_m72_98_29_29_13_6_0 : triRankChunk 72 29 29 13 80 19 0 = 353118 := by decide +kernel
private theorem hTR_m72_98_29_29_13_6_1 : triRankChunk 72 29 29 13 19 0 353118 = 428781 := by decide +kernel
theorem hTR_m72_98_29_29_13_6 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_m72_98_29_29_13_6_0]
  exact hTR_m72_98_29_29_13_6_1
private theorem hPK_m72_98_29_29_13_6_0 : pluckerChunk 98 29 29 13 127 6 15 cML_m72_98_29_29_13_6 rIL_m72_98_29_29_13_6 238 40 116 0 0 = (371601, 4321516) := by decide +kernel
private theorem hPK_m72_98_29_29_13_6_1 : pluckerChunk 98 29 29 13 127 6 15 cML_m72_98_29_29_13_6 rIL_m72_98_29_29_13_6 238 40 76 371601 4321516 = (803866, 20002873) := by decide +kernel
private theorem hPK_m72_98_29_29_13_6_2 : pluckerChunk 98 29 29 13 127 6 15 cML_m72_98_29_29_13_6 rIL_m72_98_29_29_13_6 238 40 36 803866 20002873 = (884161, 25518213) := by decide +kernel
private theorem hPK_m72_98_29_29_13_6_3 : pluckerChunk 98 29 29 13 127 6 15 cML_m72_98_29_29_13_6 rIL_m72_98_29_29_13_6 238 36 0 884161 25518213 = (884161, 25518213) := by decide +kernel
theorem hPK_m72_98_29_29_13_6 : pluckerUGFast 98 29 29 13 127 6 = (884161, 25518213) := by
  apply pluckerUGFast_of_chunk hMF_m72_98_29_29_13_6 hsB_m72_98_29_29_13_6 hML_m72_98_29_29_13_6 hRL_m72_98_29_29_13_6
  rw [show 29 + 127 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_6_0]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_6_1]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_6_2]
  exact hPK_m72_98_29_29_13_6_3

private def cML_m63_86_26_26_12_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_m63_86_26_26_12_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem hMF_m63_86_26_26_12_4 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem hsB_m63_86_26_26_12_4 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_m63_86_26_26_12_4 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_m63_86_26_26_12_4 := by decide +kernel
private theorem hRL_m63_86_26_26_12_4 : buildRInf 4 195 200 1 = rIL_m63_86_26_26_12_4 := by decide +kernel
theorem hTS_m63_86_26_26_12_4 : triStatsFast 86 26 26 12 = (14430, 711100, 240864) := by decide +kernel
private theorem hTR_m63_86_26_26_12_4_0 : triRankChunk 63 26 26 12 80 7 0 = 262726 := by decide +kernel
private theorem hTR_m63_86_26_26_12_4_1 : triRankChunk 63 26 26 12 7 0 262726 = 267640 := by decide +kernel
theorem hTR_m63_86_26_26_12_4 : triRankFastB 63 86 26 26 12 = 267640 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_m63_86_26_26_12_4_0]
  exact hTR_m63_86_26_26_12_4_1
private theorem hPK_m63_86_26_26_12_4_0 : pluckerChunk 86 26 26 12 112 4 13 cML_m63_86_26_26_12_4 rIL_m63_86_26_26_12_4 195 40 98 0 0 = (289604, 2960332) := by decide +kernel
private theorem hPK_m63_86_26_26_12_4_1 : pluckerChunk 86 26 26 12 112 4 13 cML_m63_86_26_26_12_4 rIL_m63_86_26_26_12_4 195 40 58 289604 2960332 = (562103, 12581274) := by decide +kernel
private theorem hPK_m63_86_26_26_12_4_2 : pluckerChunk 86 26 26 12 112 4 13 cML_m63_86_26_26_12_4 rIL_m63_86_26_26_12_4 195 40 18 562103 12581274 = (586608, 14183737) := by decide +kernel
private theorem hPK_m63_86_26_26_12_4_3 : pluckerChunk 86 26 26 12 112 4 13 cML_m63_86_26_26_12_4 rIL_m63_86_26_26_12_4 195 18 0 586608 14183737 = (586608, 14183737) := by decide +kernel
theorem hPK_m63_86_26_26_12_4 : pluckerUGFast 86 26 26 12 112 4 = (586608, 14183737) := by
  apply pluckerUGFast_of_chunk hMF_m63_86_26_26_12_4 hsB_m63_86_26_26_12_4 hML_m63_86_26_26_12_4 hRL_m63_86_26_26_12_4
  rw [show 26 + 112 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_26_26_12_4_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_26_26_12_4_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_26_26_12_4_2]
  exact hPK_m63_86_26_26_12_4_3

private def cML_m49_67_20_20_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_m49_67_20_20_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem hMF_m49_67_20_20_9_2 : cFastB 20 20 9 87 20 20 = 120 := by decide +kernel
private theorem hsB_m49_67_20_20_9_2 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_m49_67_20_20_9_2 : buildCMid 20 20 9 87 (nmin (67 + 1) 20) 0 = cML_m49_67_20_20_9_2 := by decide +kernel
private theorem hRL_m49_67_20_20_9_2 : buildRInf 2 120 200 1 = rIL_m49_67_20_20_9_2 := by decide +kernel
theorem hTS_m49_67_20_20_9_2 : triStatsFast 67 20 20 9 = (6960, 266750, 88930) := by decide +kernel
private theorem hTR_m49_67_20_20_9_2_0 : triRankChunk 49 20 20 9 68 0 0 = 100804 := by decide +kernel
theorem hTR_m49_67_20_20_9_2 : triRankFastB 49 67 20 20 9 = 100804 := by
  apply triRankFastB_of_chunk
  exact hTR_m49_67_20_20_9_2_0
private theorem hPK_m49_67_20_20_9_2_0 : pluckerChunk 67 20 20 9 87 2 10 cML_m49_67_20_20_9_2 rIL_m49_67_20_20_9_2 120 40 67 0 0 = (155705, 1515044) := by decide +kernel
private theorem hPK_m49_67_20_20_9_2_1 : pluckerChunk 67 20 20 9 87 2 10 cML_m49_67_20_20_9_2 rIL_m49_67_20_20_9_2 120 40 27 155705 1515044 = (234628, 4225784) := by decide +kernel
private theorem hPK_m49_67_20_20_9_2_2 : pluckerChunk 67 20 20 9 87 2 10 cML_m49_67_20_20_9_2 rIL_m49_67_20_20_9_2 120 27 0 234628 4225784 = (234663, 4228037) := by decide +kernel
theorem hPK_m49_67_20_20_9_2 : pluckerUGFast 67 20 20 9 87 2 = (234663, 4228037) := by
  apply pluckerUGFast_of_chunk hMF_m49_67_20_20_9_2 hsB_m49_67_20_20_9_2 hML_m49_67_20_20_9_2 hRL_m49_67_20_20_9_2
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_m49_67_20_20_9_2_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_m49_67_20_20_9_2_1]
  exact hPK_m49_67_20_20_9_2_2

end Koala7039
