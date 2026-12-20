import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell4 : WindowCert :=
  { lo := 876, hi := 1180
    ones := ![
    ⟨190, 258, 83, 83, 39, 6, 102418⟩,
    ⟨190, 258, 83, 83, 39, 6, 102418⟩,
    ⟨190, 258, 83, 83, 39, 6, 102418⟩,
    ⟨190, 258, 83, 83, 39, 6, 102418⟩,
    ⟨190, 258, 83, 83, 39, 6, 102418⟩,
    ⟨190, 258, 83, 83, 39, 6, 102418⟩,
    ⟨184, 250, 81, 81, 37, 5, 37869⟩,
    ⟨218, 297, 95, 95, 44, 11, 113272⟩,
    ⟨243, 331, 106, 106, 50, 16, 83223⟩,
    ⟨238, 324, 105, 105, 50, 14, 5545⟩]
    h0 := ⟨98, 133, 43, 43, 20, 2, 118⟩
    h1 := ⟨98, 133, 43, 43, 20, 2, 118⟩
    mI := 0
    skI := ⟨98, 202, 69, 69, 32, 300, 3⟩
    mT := 0
    skT := ⟨98, 202, 69, 69, 32, 300, 3⟩
    mU := 0
    skU := ⟨98, 202, 69, 69, 32, 300, 3⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797, 1799]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o4 : cFastB 83 83 39 341 83 83 = 1800 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1800 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 83 83 39 341 (nmin (258 + 1) 83) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 6 1800 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 258 83 83 39 = (391500, 58355400, 21019500) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 190 83 83 39 80 179 0 = 1080441 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 190 83 83 39 80 99 1080441 = 8887195 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 190 83 83 39 80 19 8887195 = 21370050 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 190 83 83 39 19 0 21370050 = 21604795 := by decide +kernel
private theorem hTR_o4 : triRankFastB 190 258 83 83 39 = 21604795 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 384 0 0 = (1395051, 13952118) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 344 1395051 13952118 = (9747791, 130808008) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 304 9747791 130808008 = (23476686, 490280442) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 264 23476686 490280442 = (34844112, 1157736111) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 224 34844112 1157736111 = (43353912, 1991543111) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 184 43353912 1991543111 = (48983712, 2764534111) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 144 48983712 2764534111 = (51763073, 3252125678) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 104 51763073 3252125678 = (52343983, 3374612800) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 64 52343983 3374612800 = (52345042, 3374876731) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 40 24 52345042 3374876731 = (52345042, 3374876731) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 258 83 83 39 341 6 42 cML_o4 rIL_o4 1800 24 0 52345042 3374876731 = (52345042, 3374876731) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 258 83 83 39 341 6 = (52345042, 3374876731) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 4) = true := by
  change rowCheck 876 1180 1 ⟨190, 258, 83, 83, 39, 6, 102418⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677]
private theorem hMF_o6 : cFastB 81 81 37 331 81 81 = 1710 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 81 81 37 331 (nmin (250 + 1) 81) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1710 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 250 81 81 37 = (359955, 52036440, 18819538) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 184 81 81 37 80 171 0 = 1067219 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 184 81 81 37 80 91 1067219 = 8699114 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 184 81 81 37 80 11 8699114 = 19150315 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 184 81 81 37 11 0 19150315 = 19200794 := by decide +kernel
private theorem hTR_o6 : triRankFastB 184 250 81 81 37 = 19200794 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 372 0 0 = (1353401, 12183344) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 332 1353401 12183344 = (9429336, 117176029) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 292 9429336 117176029 = (22041394, 444019512) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 252 22041394 444019512 = (32358122, 1049561746) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 212 32358122 1049561746 = (39956802, 1794034966) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 172 39956802 1794034966 = (44819482, 2461034586) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 132 44819482 2461034586 = (47008486, 2843878755) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 92 47008486 2843878755 = (47342677, 2913816367) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 52 47342677 2913816367 = (47342677, 2913816367) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 40 12 47342677 2913816367 = (47342677, 2913816367) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 250 81 81 37 331 5 41 cML_o6 rIL_o6 1710 12 0 47342677 2913816367 = (47342677, 2913816367) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 250 81 81 37 331 5 = (47342677, 2913816367) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 81 + 331 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 6) = true := by
  change rowCheck 876 1180 1 ⟨184, 250, 81, 81, 37, 5, 37869⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337, 2339]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302]
private theorem hMF_o7 : cFastB 95 95 44 392 95 95 = 2340 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2340 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 44 392 (nmin (297 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 11 2340 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 297 95 95 44 = (586170, 100506900, 36014460) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 218 95 95 44 50 248 0 = 283983 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 218 95 95 44 50 198 283983 = 2316830 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 218 95 95 44 50 148 2316830 = 8098179 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 218 95 95 44 50 98 8098179 = 19278465 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 218 95 95 44 50 48 19278465 = 33382440 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 218 95 95 44 48 0 33382440 = 36962625 := by decide +kernel
private theorem hTR_o7 : triRankFastB 218 297 95 95 44 = 36962625 := by
  apply triRankFastB_of_chunk
  rw [show 297 + 1 = 50 + 248 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 248 = 50 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 198 = 50 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 148 = 50 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 98 = 50 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  exact hTR_o7_5
private theorem hPK_o7_0 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 447 0 0 = (1597351, 23956399) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 407 1597351 23956399 = (11281191, 207606789) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 367 11281191 207606789 = (31094538, 751266675) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 327 31094538 751266675 = (49194069, 1775997044) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 287 49194069 1775997044 = (63630829, 3153128124) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 247 63630829 3153128124 = (74323589, 4597568004) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 207 74323589 4597568004 = (81272349, 5809796684) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 167 81272349 5809796684 = (84550004, 6507120392) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 127 84550004 6507120392 = (85176654, 6663130100) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 87 85176654 6663130100 = (85177081, 6663254004) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 47 85177081 6663254004 = (85177081, 6663254004) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 40 7 85177081 6663254004 = (85177081, 6663254004) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 297 95 95 44 392 11 48 cML_o7 rIL_o7 2340 7 0 85177081 6663254004 = (85177081, 6663254004) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 297 95 95 44 392 11 = (85177081, 6663254004) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 392 = 40 + 447 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 447 = 40 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 407 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 7) = true := by
  change rowCheck 876 1180 1 ⟨218, 297, 95, 95, 44, 11, 113272⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1682, 1731, 1779, 1826, 1872, 1917, 1961, 2004, 2046, 2087, 2127, 2166, 2204, 2241, 2277, 2312, 2346, 2379, 2411, 2442, 2472, 2501, 2529, 2556, 2582, 2607, 2631, 2654, 2676, 2697, 2717, 2736, 2754, 2771, 2787, 2802, 2816, 2829, 2841, 2852, 2862, 2871, 2879, 2886, 2892, 2897, 2901, 2904, 2906]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232, 1273, 1314, 1356, 1398, 1441, 1484, 1528, 1572, 1617, 1662, 1708, 1754, 1801, 1848, 1896, 1944, 1993, 2042, 2092, 2142, 2193, 2244, 2296, 2348, 2401, 2454, 2508, 2562, 2617, 2672, 2728, 2784, 2841, 2898]
private theorem hMF_o8 : cFastB 106 106 50 437 106 106 = 2907 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2907 = 53 := by decide +kernel
private theorem hML_o8 : buildCMid 106 106 50 437 (nmin (331 + 1) 106) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 16 2907 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 331 106 106 50 = (811053, 155013837, 55679556) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 243 106 106 50 50 282 0 = 320431 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 243 106 106 50 50 232 320431 = 2564681 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 243 106 106 50 50 182 2564681 = 8959929 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 243 106 106 50 50 132 8959929 = 21597444 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 243 106 106 50 50 82 21597444 = 41034069 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 243 106 106 50 50 32 41034069 = 55668402 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 243 106 106 50 32 0 55668402 = 56983386 := by decide +kernel
private theorem hTR_o8 : triRankFastB 243 331 106 106 50 = 56983386 := by
  apply triRankFastB_of_chunk
  rw [show 331 + 1 = 50 + 282 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 282 = 50 + 232 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 232 = 50 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 182 = 50 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 132 = 50 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 82 = 50 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 515 0 0 = (646810, 12282696) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 487 646810 12282696 = (4593977, 98065123) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 459 4593977 98065123 = (14440069, 342738062) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 431 14440069 342738062 = (31995332, 842299567) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 403 31995332 842299567 = (51208690, 1670956184) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 375 51208690 1670956184 = (68406624, 2833460880) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 347 68406624 2833460880 = (83358035, 4255270671) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 319 83358035 4255270671 = (96030373, 5814678115) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 291 96030373 5814678115 = (106423623, 7384056471) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 263 106423623 7384056471 = (114537785, 8835776811) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 235 114537785 8835776811 = (120372859, 10042210207) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 207 120372859 10042210207 = (123940985, 10878684811) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 179 123940985 10878684811 = (125519667, 11292494893) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 151 125519667 11292494893 = (125842773, 11386265230) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 123 125842773 11386265230 = (125844044, 11386673926) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 95 125844044 11386673926 = (125844044, 11386673926) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 67 125844044 11386673926 = (125844044, 11386673926) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 39 125844044 11386673926 = (125844044, 11386673926) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 28 11 125844044 11386673926 = (125844044, 11386673926) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 331 106 106 50 437 16 53 cML_o8 rIL_o8 2907 11 0 125844044 11386673926 = (125844044, 11386673926) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 331 106 106 50 437 16 = (125844044, 11386673926) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 106 + 437 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 8) = true := by
  change rowCheck 876 1180 1 ⟨243, 331, 106, 106, 50, 16, 83223⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1631, 1680, 1728, 1775, 1821, 1866, 1910, 1953, 1995, 2036, 2076, 2115, 2153, 2190, 2226, 2261, 2295, 2328, 2360, 2391, 2421, 2450, 2478, 2505, 2531, 2556, 2580, 2603, 2625, 2646, 2666, 2685, 2703, 2720, 2736, 2751, 2765, 2778, 2790, 2801, 2811, 2820, 2828, 2835, 2841, 2846, 2850, 2853, 2855]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821]
private theorem hMF_o9 : cFastB 105 105 50 429 105 105 = 2856 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2856 = 53 := by decide +kernel
private theorem hML_o9 : buildCMid 105 105 50 429 (nmin (324 + 1) 105) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 14 2856 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 324 105 105 50 = (778260, 145824980, 52927970) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 238 105 105 50 50 275 0 = 338729 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 238 105 105 50 50 225 338729 = 2638415 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 238 105 105 50 50 175 2638415 = 9109631 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 238 105 105 50 50 125 9109631 = 21796991 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 238 105 105 50 50 75 21796991 = 40802271 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 238 105 105 50 50 25 40802271 = 52843191 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 238 105 105 50 25 0 52843191 = 53486691 := by decide +kernel
private theorem hTR_o9 : triRankFastB 238 324 105 105 50 = 53486691 := by
  apply triRankFastB_of_chunk
  rw [show 324 + 1 = 50 + 275 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 275 = 50 + 225 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 225 = 50 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 175 = 50 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 125 = 50 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 75 = 50 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 506 0 0 = (636135, 10807826) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 478 636135 10807826 = (4514807, 87349014) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 450 4514807 87349014 = (14179704, 308225689) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 422 14179704 308225689 = (31317706, 763204614) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 394 31317706 763204614 = (49832125, 1524823048) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 366 49832125 1524823048 = (66399370, 2604310982) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 338 66399370 2604310982 = (80769824, 3933513388) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 310 80769824 3933513388 = (92901244, 5394604404) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 282 92901244 5394604404 = (102793560, 6862204188) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 254 102793560 6862204188 = (110446772, 8210922916) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 226 110446772 8210922916 = (115860880, 9315370764) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 198 115860880 9315370764 = (119063730, 10056893364) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 170 119063730 10056893364 = (120401955, 10403601689) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 142 120401955 10403601689 = (120629840, 10468972748) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 114 120629840 10468972748 = (120629875, 10468983983) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 86 120629875 10468983983 = (120629875, 10468983983) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 58 120629875 10468983983 = (120629875, 10468983983) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 30 120629875 10468983983 = (120629875, 10468983983) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 28 2 120629875 10468983983 = (120629875, 10468983983) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 324 105 105 50 429 14 53 cML_o9 rIL_o9 2856 2 0 120629875 10468983983 = (120629875, 10468983983) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 324 105 105 50 429 14 = (120629875, 10468983983) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 105 + 429 = 28 + 506 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 506 = 28 + 478 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 478 = 28 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 450 = 28 + 422 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 422 = 28 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 394 = 28 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 366 = 28 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 338 = 28 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 310 = 28 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 282 = 28 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 254 = 28 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 226 = 28 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 198 = 28 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 170 = 28 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 142 = 28 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 114 = 28 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 86 = 28 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 58 = 28 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 30 = 28 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  exact hPK_o9_19
private theorem row_o9_ok : rowCheck cell4.lo cell4.hi 1 (cell4.ones 9) = true := by
  change rowCheck 876 1180 1 ⟨238, 324, 105, 105, 50, 14, 5545⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497]
private theorem hMF_h0 : cFastB 43 43 20 176 43 43 = 504 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_h0 : buildCMid 43 43 20 176 (nmin (133 + 1) 43) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 504 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 133 43 43 20 = (56700, 4358760, 1570170) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 98 43 43 20 80 54 0 = 604905 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 98 43 43 20 54 0 604905 = 1621305 := by decide +kernel
private theorem hTR_h0 : triRankFastB 98 133 43 43 20 = 1621305 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 133 43 43 20 176 2 22 cML_h0 rIL_h0 504 40 179 0 0 = (675101, 4071695) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 133 43 43 20 176 2 22 cML_h0 rIL_h0 504 40 139 675101 4071695 = (2552839, 38013579) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 133 43 43 20 176 2 22 cML_h0 rIL_h0 504 40 99 2552839 38013579 = (3695439, 98917019) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 133 43 43 20 176 2 22 cML_h0 rIL_h0 504 40 59 3695439 98917019 = (4055369, 130904198) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 133 43 43 20 176 2 22 cML_h0 rIL_h0 504 40 19 4055369 130904198 = (4060471, 131515470) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 133 43 43 20 176 2 22 cML_h0 rIL_h0 504 19 0 4060471 131515470 = (4060471, 131515470) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 133 43 43 20 176 2 = (4060471, 131515470) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 43 + 176 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  exact hPK_h0_5
private theorem row_h0_ok : rowCheck cell4.lo cell4.hi 2 (cell4.h0) = true := by
  change rowCheck 876 1180 2 ⟨98, 133, 43, 43, 20, 2, 118⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window4_ok : windowCheck cell4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900, 936, 972, 1009, 1046]
private theorem hMF_z0 : cFastB 64 64 29 264 64 64 = 1080 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 29 264 (nmin (200 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 15 1080 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 288 0 0 = (996401, 18944014) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 248 996401 18944014 = (6074315, 148356980) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 208 6074315 148356980 = (10948569, 417739516) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 168 10948569 417739516 = (14096049, 715879836) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 128 14096049 715879836 = (15518693, 905133345) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 88 15518693 905133345 = (15670963, 930534800) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 48 15670963 930534800 = (15670963, 930534800) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 40 8 15670963 930534800 = (15670963, 930534800) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 200 64 64 29 264 15 32 cML_z0 rIL_z0 1080 8 0 15670963 930534800 = (15670963, 930534800) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 200 64 64 29 264 15 = (15670963, 930534800) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v0 : cFastB 64 64 29 264 64 64 = 1080 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 29 264 (nmin (200 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 37 1080 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 200 64 64 29 = (182520, 21073590, 7530065) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 147 64 64 29 80 121 0 = 834480 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 147 64 64 29 80 41 834480 = 6382520 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 147 64 64 29 41 0 6382520 = 7791320 := by decide +kernel
private theorem hTR_v0 : triRankFastB 147 200 64 64 29 = 7791320 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 288 0 0 = (865501, 35501478) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 248 865501 35501478 = (5155948, 241965879) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 208 5155948 241965879 = (8970108, 546263839) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 168 8970108 546263839 = (11056268, 794542578) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 128 11056268 794542578 = (11531563, 868146697) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 88 11531563 868146697 = (11531563, 868146697) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 48 11531563 868146697 = (11531563, 868146697) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 40 8 11531563 868146697 = (11531563, 868146697) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 200 64 64 29 264 37 32 cML_v0 rIL_v0 1080 8 0 11531563 868146697 = (11531563, 868146697) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 200 64 64 29 264 37 = (11531563, 868146697) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof4stage0 :
    skewCheck cell4.lo cell4.hi 25000 15 ⟨147, 200, 64, 64, 29, 37, 151⟩ = true := by
  change skewCheck 876 1180 25000 15 ⟨147, 200, 64, 64, 29, 37, 151⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907]
private theorem hMF_z1 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z1 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 21 924 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 40 264 0 0 = (877401, 21950640) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 40 224 877401 21950640 = (4874826, 156584150) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 40 184 4874826 156584150 = (8162986, 378437750) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 40 144 8162986 378437750 = (9972746, 571360150) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 40 104 9972746 571360150 = (10396530, 631581218) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 40 64 10396530 631581218 = (10396621, 631597773) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 40 24 10396621 631597773 = (10396621, 631597773) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 186 59 59 27 245 21 30 cML_z1 rIL_z1 924 24 0 10396621 631597773 = (10396621, 631597773) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 186 59 59 27 245 21 = (10396621, 631597773) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906]
private theorem hMF_v1 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v1 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 24 924 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 186 59 59 27 = (145530, 15608824, 5538218) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 137 59 59 27 80 107 0 = 775054 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 137 59 59 27 80 27 775054 = 5388670 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 137 59 59 27 27 0 5388670 = 5818015 := by decide +kernel
private theorem hTR_v1 : triRankFastB 137 186 59 59 27 = 5818015 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 40 264 0 0 = (859551, 24083526) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 40 224 859551 24083526 = (4756686, 167542347) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 40 184 4756686 167542347 = (7922326, 391587787) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 40 144 7922326 391587787 = (9609566, 576900406) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 40 104 9609566 576900406 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 40 64 9947337 625797488 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 40 24 9947337 625797488 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 186 59 59 27 245 24 30 cML_v1 rIL_v1 924 24 0 9947337 625797488 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 186 59 59 27 245 24 = (9947337, 625797488) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof4stage1 :
    skewCheck cell4.lo cell4.hi 25000 21 ⟨137, 186, 59, 59, 27, 24, 174⟩ = true := by
  change skewCheck 876 1180 25000 21 ⟨137, 186, 59, 59, 27, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 524, 552, 579, 605, 630, 654, 677, 699, 720, 740, 759, 777, 794, 810, 825, 839, 852, 864, 875, 885, 894, 902, 909, 915, 920, 924, 927, 929]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904]
private theorem hMF_z2 : cFastB 59 59 29 244 59 59 = 930 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 930 = 30 := by decide +kernel
private theorem hML_z2 : buildCMid 59 59 29 244 (nmin (185 + 1) 59) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 29 930 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 40 263 0 0 = (823851, 27204147) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 40 223 823851 27204147 = (4542420, 182906586) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 40 183 4542420 182906586 = (7500140, 407246846) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 40 143 7500140 407246846 = (8969876, 575813611) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 40 103 8969876 575813611 = (9179182, 606952777) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 40 63 9179182 606952777 = (9179182, 606952777) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 40 23 9179182 606952777 = (9179182, 606952777) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 185 59 59 29 244 29 30 cML_z2 rIL_z2 930 23 0 9179182 606952777 = (9179182, 606952777) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 185 59 59 29 244 29 = (9179182, 606952777) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 524, 552, 579, 605, 630, 654, 677, 699, 720, 740, 759, 777, 794, 810, 825, 839, 852, 864, 875, 885, 894, 902, 909, 915, 920, 924, 927, 929]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912]
private theorem hMF_v2 : cFastB 59 59 29 244 59 59 = 930 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 930 = 30 := by decide +kernel
private theorem hML_v2 : buildCMid 59 59 29 244 (nmin (185 + 1) 59) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 19 930 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 185 59 59 29 = (145545, 15537665, 5556440) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 136 59 59 29 80 106 0 = 780349 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 136 59 59 29 80 26 780349 = 5371428 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 136 59 59 29 26 0 5371428 = 5755539 := by decide +kernel
private theorem hTR_v2 : triRankFastB 136 185 59 59 29 = 5755539 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 40 263 0 0 = (883351, 20332527) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 40 223 883351 20332527 = (4935027, 147998718) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 40 183 4935027 147998718 = (8297267, 366646058) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 40 143 8297267 366646058 = (10171507, 561880598) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 40 103 10171507 561880598 = (10639448, 627339382) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 40 63 10639448 627339382 = (10640007, 627438765) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 40 23 10640007 627438765 = (10640007, 627438765) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 185 59 59 29 244 19 30 cML_v2 rIL_v2 930 23 0 10640007 627438765 = (10640007, 627438765) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 185 59 59 29 244 19 = (10640007, 627438765) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof4stage2 :
    skewCheck cell4.lo cell4.hi 25000 29 ⟨136, 185, 59, 59, 29, 19, 199⟩ = true := by
  change skewCheck 876 1180 25000 29 ⟨136, 185, 59, 59, 29, 19, 199⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)


end Koala7039
