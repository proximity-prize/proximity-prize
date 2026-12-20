import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell5 : WindowCert :=
  { lo := 876, hi := 1025
    ones := ![
    ⟨209, 284, 92, 92, 43, 10, 16465⟩,
    ⟨209, 284, 92, 92, 43, 10, 16465⟩,
    ⟨209, 284, 92, 92, 43, 10, 16465⟩,
    ⟨209, 284, 92, 92, 43, 10, 16465⟩,
    ⟨209, 284, 92, 92, 43, 10, 16465⟩,
    ⟨209, 284, 92, 92, 43, 10, 16465⟩,
    ⟨184, 250, 81, 81, 37, 5, 19144⟩,
    ⟨218, 297, 95, 95, 44, 11, 5849⟩,
    ⟨241, 327, 106, 106, 49, 16, 5307⟩,
    ⟨235, 320, 103, 103, 48, 14, 3476⟩]
    h0 := ⟨99, 134, 43, 43, 20, 2, 122⟩
    h1 := ⟨99, 134, 43, 43, 20, 2, 122⟩
    mI := 0
    skI := ⟨99, 227, 72, 72, 33, 300, 2⟩
    mT := 0
    skT := ⟨99, 227, 72, 72, 33, 300, 2⟩
    mU := 0
    skU := ⟨99, 227, 72, 72, 33, 300, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187]
private theorem hMF_o4 : cFastB 92 92 43 376 92 92 = 2200 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem hML_o4 : buildCMid 92 92 43 376 (nmin (284 + 1) 92) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 10 2200 200 1 = rIL_o4 := by decide +kernel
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
private theorem hPK_o4_0 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 428 0 0 = (1525951, 21361380) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 388 1525951 21361380 = (10739991, 186963330) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 348 10739991 186963330 = (28726984, 678498998) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 308 28726984 678498998 = (44632200, 1595325780) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 268 44632200 1595325780 = (57075240, 2797554660) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 228 57075240 2797554660 = (65998280, 4013146740) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 188 65998280 4013146740 = (71401401, 4960518002) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 148 71401401 4960518002 = (73498156, 5407164388) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 108 73498156 5407164388 = (73705296, 5458517609) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 68 73705296 5458517609 = (73705296, 5458517609) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 40 28 73705296 5458517609 = (73705296, 5458517609) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 284 92 92 43 376 10 46 cML_o4 rIL_o4 2200 28 0 73705296 5458517609 = (73705296, 5458517609) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 284 92 92 43 376 10 = (73705296, 5458517609) := by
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
private theorem row_o4_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 4) = true := by
  change rowCheck 876 1025 1 ⟨209, 284, 92, 92, 43, 10, 16465⟩ = true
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
private theorem row_o6_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 6) = true := by
  change rowCheck 876 1025 1 ⟨184, 250, 81, 81, 37, 5, 19144⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337, 2339]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302]
private theorem hMF_o7 : cFastB 95 95 44 392 95 95 = 2340 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2340 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 44 392 (nmin (297 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 11 2340 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 297 95 95 44 = (586170, 100506900, 36014460) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 218 95 95 44 80 218 0 = 1166433 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 218 95 95 44 80 138 1166433 = 9870660 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 218 95 95 44 80 58 9870660 = 31049276 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 218 95 95 44 58 0 31049276 = 36962625 := by decide +kernel
private theorem hTR_o7 : triRankFastB 218 297 95 95 44 = 36962625 := by
  apply triRankFastB_of_chunk
  rw [show 297 + 1 = 80 + 218 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 218 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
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
private theorem row_o7_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 7) = true := by
  change rowCheck 876 1025 1 ⟨218, 297, 95, 95, 44, 11, 5849⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1575, 1625, 1675, 1724, 1772, 1819, 1865, 1910, 1954, 1997, 2039, 2080, 2120, 2159, 2197, 2234, 2270, 2305, 2339, 2372, 2404, 2435, 2465, 2494, 2522, 2549, 2575, 2600, 2624, 2647, 2669, 2690, 2710, 2729, 2747, 2764, 2780, 2795, 2809, 2822, 2834, 2845, 2855, 2864, 2872, 2879, 2885, 2890, 2894, 2897, 2899]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232, 1273, 1314, 1356, 1398, 1441, 1484, 1528, 1572, 1617, 1662, 1708, 1754, 1801, 1848, 1896, 1944, 1993, 2042, 2092, 2142, 2193, 2244, 2296, 2348, 2401, 2454, 2508, 2562, 2617, 2672, 2728, 2784, 2841, 2898]
private theorem hMF_o8 : cFastB 106 106 49 433 106 106 = 2900 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2900 = 53 := by decide +kernel
private theorem hML_o8 : buildCMid 106 106 49 433 (nmin (327 + 1) 106) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 16 2900 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 327 106 106 49 = (797500, 150816675, 54662725) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 241 106 106 49 50 278 0 = 357398 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 241 106 106 49 50 228 357398 = 2717673 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 241 106 106 49 50 178 2717673 = 9309714 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 241 106 106 49 50 128 9309714 = 22196499 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 241 106 106 49 50 78 22196499 = 41644624 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 241 106 106 49 50 28 41644624 = 54851079 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 241 106 106 49 28 0 54851079 = 55747324 := by decide +kernel
private theorem hTR_o8 : triRankFastB 241 327 106 106 49 = 55747324 := by
  apply triRankFastB_of_chunk
  rw [show 327 + 1 = 50 + 278 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 278 = 50 + 228 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 228 = 50 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 178 = 50 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 128 = 50 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 78 = 50 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 511 0 0 = (638270, 12120616) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 483 638270 12120616 = (4530641, 96715927) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 455 4530641 96715927 = (14231777, 337815690) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 427 14231777 337815690 = (31494326, 829595592) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 399 31494326 829595592 = (50331047, 1643454933) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 371 50331047 1643454933 = (67156933, 2782073041) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 343 67156933 2782073041 = (81741311, 4170132679) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 315 81741311 4170132679 = (94052099, 5686015831) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 287 94052099 5686015831 = (104089287, 7202402311) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 259 104089287 7202402311 = (111852875, 8591970519) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 231 111852875 8591970519 = (117342863, 9727398855) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 203 117342863 9727398855 = (120583455, 10487250009) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 175 120583455 10487250009 = (121921379, 10838123345) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 147 121921379 10838123345 = (122140927, 10901834316) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 119 122140927 10901834316 = (122140929, 10901834969) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 91 122140929 10901834969 = (122140929, 10901834969) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 63 122140929 10901834969 = (122140929, 10901834969) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 35 122140929 10901834969 = (122140929, 10901834969) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 28 7 122140929 10901834969 = (122140929, 10901834969) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 327 106 106 49 433 16 53 cML_o8 rIL_o8 2900 7 0 122140929 10901834969 = (122140929, 10901834969) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 327 106 106 49 433 16 = (122140929, 10901834969) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 106 + 433 = 28 + 511 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 511 = 28 + 483 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 483 = 28 + 455 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 455 = 28 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 427 = 28 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 399 = 28 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 371 = 28 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 343 = 28 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 315 = 28 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 287 = 28 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 259 = 28 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 231 = 28 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 203 = 28 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 175 = 28 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 147 = 28 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 119 = 28 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 91 = 28 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 63 = 28 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 35 = 28 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 8) = true := by
  change rowCheck 876 1025 1 ⟨241, 327, 106, 106, 49, 16, 5307⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1616, 1663, 1709, 1754, 1798, 1841, 1883, 1924, 1964, 2003, 2041, 2078, 2114, 2149, 2183, 2216, 2248, 2279, 2309, 2338, 2366, 2393, 2419, 2444, 2468, 2491, 2513, 2534, 2554, 2573, 2591, 2608, 2624, 2639, 2653, 2666, 2678, 2689, 2699, 2708, 2716, 2723, 2729, 2734, 2738, 2741, 2743]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710]
private theorem hMF_o9 : cFastB 103 103 48 423 103 103 = 2744 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2744 = 52 := by decide +kernel
private theorem hML_o9 : buildCMid 103 103 48 423 (nmin (320 + 1) 103) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 14 2744 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 320 103 103 48 = (739508, 136730776, 49284984) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 235 103 103 48 50 271 0 = 319816 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 235 103 103 48 50 221 319816 = 2536716 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 235 103 103 48 50 171 2536716 = 8817067 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 235 103 103 48 50 121 8817067 = 21133686 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 235 103 103 48 50 71 21133686 = 39338086 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 235 103 103 48 50 21 39338086 = 49840070 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 235 103 103 48 21 0 49840070 = 50229690 := by decide +kernel
private theorem hTR_o9 : triRankFastB 235 320 103 103 48 = 50229690 := by
  apply triRankFastB_of_chunk
  rw [show 320 + 1 = 50 + 271 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 271 = 50 + 221 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 221 = 50 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 171 = 50 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 121 = 50 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 71 = 50 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 498 0 0 = (627595, 10662826) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 470 627595 10662826 = (4451471, 86126490) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 442 4451471 86126490 = (13971412, 303719901) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 414 13971412 303719901 = (30620520, 751154394) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 386 30620520 751154394 = (48057977, 1495154597) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 358 48057977 1495154597 = (63585068, 2538885003) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 330 63585068 2538885003 = (76987743, 3808957888) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 302 76987743 3808957888 = (88239123, 5189569932) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 274 88239123 5189569932 = (97339207, 6560248696) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 246 97339207 6560248696 = (104287995, 7800521604) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 218 104287995 7800521604 = (109085488, 8789916295) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 190 109085488 8789916295 = (111779928, 9419694297) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 162 111779928 9419694297 = (112784869, 9682354596) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 134 112784869 9682354596 = (112899787, 9715549224) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 106 112899787 9715549224 = (112899787, 9715549224) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 78 112899787 9715549224 = (112899787, 9715549224) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 50 112899787 9715549224 = (112899787, 9715549224) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 28 22 112899787 9715549224 = (112899787, 9715549224) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 320 103 103 48 423 14 52 cML_o9 rIL_o9 2744 22 0 112899787 9715549224 = (112899787, 9715549224) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 320 103 103 48 423 14 = (112899787, 9715549224) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 103 + 423 = 28 + 498 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 498 = 28 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 470 = 28 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 442 = 28 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 414 = 28 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 386 = 28 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 358 = 28 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 330 = 28 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 302 = 28 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 274 = 28 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 246 = 28 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 218 = 28 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 190 = 28 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 162 = 28 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 134 = 28 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 106 = 28 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 78 = 28 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 50 = 28 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  exact hPK_o9_18
private theorem row_o9_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 9) = true := by
  change rowCheck 876 1025 1 ⟨235, 320, 103, 103, 48, 14, 3476⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497]
private theorem hMF_h0 : cFastB 43 43 20 177 43 43 = 504 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_h0 : buildCMid 43 43 20 177 (nmin (134 + 1) 43) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 504 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 134 43 43 20 = (57204, 4426296, 1584506) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 99 43 43 20 80 55 0 = 604905 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 99 43 43 20 55 0 604905 = 1660365 := by decide +kernel
private theorem hTR_h0 : triRankFastB 99 134 43 43 20 = 1660365 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 134 43 43 20 177 2 22 cML_h0 rIL_h0 504 40 180 0 0 = (681051, 4107234) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 134 43 43 20 177 2 22 cML_h0 rIL_h0 504 40 140 681051 4107234 = (2578823, 38426570) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 134 43 43 20 177 2 22 cML_h0 rIL_h0 504 40 100 2578823 38426570 = (3741583, 100455410) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 134 43 43 20 177 2 22 cML_h0 rIL_h0 504 40 60 3741583 100455410 = (4118809, 134059811) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 134 43 43 20 177 2 22 cML_h0 rIL_h0 504 40 20 4118809 134059811 = (4125352, 134844113) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 134 43 43 20 177 2 22 cML_h0 rIL_h0 504 20 0 4125352 134844113 = (4125352, 134844113) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 134 43 43 20 177 2 = (4125352, 134844113) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 43 + 177 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  exact hPK_h0_5
private theorem row_h0_ok : rowCheck cell5.lo cell5.hi 2 (cell5.h0) = true := by
  change rowCheck 876 1025 2 ⟨99, 134, 43, 43, 20, 2, 122⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window5_ok : windowCheck cell5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356]
private theorem hMF_z0 : cFastB 72 72 33 299 72 72 = 1360 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_z0 : buildCMid 72 72 33 299 (nmin (227 + 1) 72) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 10 1360 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 331 0 0 = (1186801, 16622457) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 291 1186801 16622457 = (7969449, 142233899) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 251 7969449 142233899 = (16193334, 473241521) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 211 16193334 473241521 = (22300734, 953415121) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 171 22300734 953415121 = (26232134, 1417348721) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 131 26232134 1417348721 = (28004023, 1693849611) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 91 28004023 1693849611 = (28233914, 1737545017) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 51 28233914 1737545017 = (28233914, 1737545017) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 40 11 28233914 1737545017 = (28233914, 1737545017) := by decide +kernel
private theorem hPK_z0_9 : pluckerChunk 227 72 72 33 299 10 36 cML_z0 rIL_z0 1360 11 0 28233914 1737545017 = (28233914, 1737545017) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 227 72 72 33 299 10 = (28233914, 1737545017) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 72 + 299 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_8]
  exact hPK_z0_9
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323]
private theorem hMF_v0 : cFastB 72 72 33 299 72 72 = 1360 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_v0 : buildCMid 72 72 33 299 (nmin (227 + 1) 72) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 95 1360 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 227 72 72 33 = (261120, 34181220, 12140040) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 167 72 72 33 80 148 0 = 912296 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 167 72 72 33 80 68 912296 = 7504365 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 167 72 72 33 68 0 7504365 = 12688950 := by decide +kernel
private theorem hTR_v0 : triRankFastB 167 227 72 72 33 = 12688950 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 331 0 0 = (681051, 67444977) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 291 681051 67444977 = (4218963, 435545911) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 251 4218963 435545911 = (7504007, 864146269) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 211 7504007 864146269 = (8651463, 1057492401) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 171 8651463 1057492401 = (8681612, 1063669697) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 131 8681612 1063669697 = (8681612, 1063669697) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 91 8681612 1063669697 = (8681612, 1063669697) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 51 8681612 1063669697 = (8681612, 1063669697) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 40 11 8681612 1063669697 = (8681612, 1063669697) := by decide +kernel
private theorem hPK_v0_9 : pluckerChunk 227 72 72 33 299 95 36 cML_v0 rIL_v0 1360 11 0 8681612 1063669697 = (8681612, 1063669697) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 227 72 72 33 299 95 = (8681612, 1063669697) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 72 + 299 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_8]
  exact hPK_v0_9

theorem proof5stage0 :
    skewCheck cell5.lo cell5.hi 25000 10 ⟨167, 227, 72, 72, 33, 95, 267⟩ = true := by
  change skewCheck 876 1025 25000 10 ⟨167, 227, 72, 72, 33, 95, 267⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 805, 834, 862, 889, 915, 940, 964, 987, 1009, 1030, 1050, 1069, 1087, 1104, 1120, 1135, 1149, 1162, 1174, 1185, 1195, 1204, 1212, 1219, 1225, 1230, 1234, 1237, 1239]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221]
private theorem hMF_z1 : cFastB 69 69 30 286 69 69 = 1240 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1240 = 35 := by decide +kernel
private theorem hML_z1 : buildCMid 69 69 30 286 (nmin (217 + 1) 69) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 22 1240 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 315 0 0 = (1055901, 27464211) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 275 1055901 27464211 = (6805162, 208462733) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 235 6805162 208462733 = (12913286, 573008153) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 195 12913286 573008153 = (17038006, 982760433) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 155 17038006 982760433 = (19178765, 1279070475) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 115 19178765 1279070475 = (19581109, 1349073849) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 75 19581109 1349073849 = (19581109, 1349073849) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 40 35 19581109 1349073849 = (19581109, 1349073849) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 217 69 69 30 286 22 35 cML_z1 rIL_z1 1240 35 0 19581109 1349073849 = (19581109, 1349073849) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 217 69 69 30 286 22 = (19581109, 1349073849) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 69 + 286 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  exact hPK_z1_8
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 805, 834, 862, 889, 915, 940, 964, 987, 1009, 1030, 1050, 1069, 1087, 1104, 1120, 1135, 1149, 1162, 1174, 1185, 1195, 1204, 1212, 1219, 1225, 1230, 1234, 1237, 1239]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem hMF_v1 : cFastB 69 69 30 286 69 69 = 1240 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1240 = 35 := by decide +kernel
private theorem hML_v1 : buildCMid 69 69 30 286 (nmin (217 + 1) 69) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 60 1240 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 217 69 69 30 = (227540, 28480940, 10088640) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 159 69 69 30 80 138 0 = 854531 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 159 69 69 30 80 58 854531 = 7009124 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 159 69 69 30 58 0 7009124 = 10469615 := by decide +kernel
private theorem hTR_v1 : triRankFastB 159 217 69 69 30 = 10469615 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 315 0 0 = (829801, 53124167) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 275 829801 53124167 = (5172112, 355842394) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 235 5172112 355842394 = (9343712, 766873994) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 195 9343712 766873994 = (11531317, 1068208982) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 155 11531317 1068208982 = (11948462, 1140574975) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 115 11948462 1140574975 = (11948462, 1140574975) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 75 11948462 1140574975 = (11948462, 1140574975) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 40 35 11948462 1140574975 = (11948462, 1140574975) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 217 69 69 30 286 60 35 cML_v1 rIL_v1 1240 35 0 11948462 1140574975 = (11948462, 1140574975) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 217 69 69 30 286 60 = (11948462, 1140574975) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 69 + 286 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  exact hPK_v1_8

theorem proof5stage1 :
    skewCheck cell5.lo cell5.hi 25000 22 ⟨159, 217, 69, 69, 30, 60, 351⟩ = true := by
  change skewCheck 876 1025 25000 22 ⟨159, 217, 69, 69, 30, 60, 351⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978, 1021, 1064, 1108]
private theorem hMF_z2 : cFastB 65 65 29 275 65 65 = 1110 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_z2 : buildCMid 65 65 29 275 (nmin (210 + 1) 65) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 23 1110 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 300 0 0 = (1008301, 27236200) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 260 1008301 27236200 = (6208520, 202015477) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 220 6208520 202015477 = (11237836, 526236662) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 180 11237836 526236662 = (14491156, 864747042) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 140 14491156 864747042 = (15970261, 1075733069) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 100 15970261 1075733069 = (16118614, 1101981599) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 60 16118614 1101981599 = (16118614, 1101981599) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 40 20 16118614 1101981599 = (16118614, 1101981599) := by decide +kernel
private theorem hPK_z2_8 : pluckerChunk 210 65 65 29 275 23 33 cML_z2 rIL_z2 1110 20 0 16118614 1101981599 = (16118614, 1101981599) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 210 65 65 29 275 23 = (16118614, 1101981599) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 65 + 275 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_7]
  exact hPK_z2_8
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v2 : cFastB 65 65 29 275 65 65 = 1110 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_v2 : buildCMid 65 65 29 275 (nmin (210 + 1) 65) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 51 1110 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 210 65 65 29 = (198135, 23919020, 8300290) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 154 65 65 29 80 131 0 = 775262 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 154 65 65 29 80 51 775262 = 6407426 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 154 65 65 29 51 0 6407426 = 8883456 := by decide +kernel
private theorem hTR_v2 : triRankFastB 154 210 65 65 29 = 8883456 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 300 0 0 = (841701, 46310136) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 260 841701 46310136 = (5049657, 306421683) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 220 5049657 306421683 = (8807897, 655594023) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 180 8807897 655594023 = (10790137, 917369101) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 140 10790137 917369101 = (11172835, 981448750) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 100 11172835 981448750 = (11172835, 981448750) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 60 11172835 981448750 = (11172835, 981448750) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 40 20 11172835 981448750 = (11172835, 981448750) := by decide +kernel
private theorem hPK_v2_8 : pluckerChunk 210 65 65 29 275 51 33 cML_v2 rIL_v2 1110 20 0 11172835 981448750 = (11172835, 981448750) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 210 65 65 29 275 51 = (11172835, 981448750) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 65 + 275 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_7]
  exact hPK_v2_8

theorem proof5stage2 :
    skewCheck cell5.lo cell5.hi 25000 23 ⟨154, 210, 65, 65, 29, 51, 358⟩ = true := by
  change skewCheck 876 1025 25000 23 ⟨154, 210, 65, 65, 29, 51, 358⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 625, 649, 672, 694, 715, 735, 754, 772, 789, 805, 820, 834, 847, 859, 870, 880, 889, 897, 904, 910, 915, 919, 922, 924]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906]
private theorem hMF_z3 : cFastB 60 60 24 258 60 60 = 925 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 925 = 30 := by decide +kernel
private theorem hML_z3 : buildCMid 60 60 24 258 (nmin (198 + 1) 60) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 24 925 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 40 278 0 0 = (930951, 26080794) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 40 238 930951 26080794 = (5196042, 182443069) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 40 198 5196042 182443069 = (8809622, 436998509) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 40 158 8809622 436998509 = (10943202, 671320349) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 40 118 10943202 671320349 = (11625343, 771534408) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 40 78 11625343 771534408 = (11633188, 772968067) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 40 38 11633188 772968067 = (11633188, 772968067) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 198 60 60 24 258 24 30 cML_z3 rIL_z3 925 38 0 11633188 772968067 = (11633188, 772968067) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 198 60 60 24 258 24 = (11633188, 772968067) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 60 + 258 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 625, 649, 672, 694, 715, 735, 754, 772, 789, 805, 820, 834, 847, 859, 870, 880, 889, 897, 904, 910, 915, 919, 922, 924]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916]
private theorem hMF_v3 : cFastB 60 60 24 258 60 60 = 925 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 925 = 30 := by decide +kernel
private theorem hML_v3 : buildCMid 60 60 24 258 (nmin (198 + 1) 60) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 32 925 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 198 60 60 24 = (156325, 17744275, 5972700) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 145 60 60 24 80 119 0 = 673584 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 145 60 60 24 80 39 673584 = 5437538 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 145 60 60 24 39 0 5437538 = 6617259 := by decide +kernel
private theorem hTR_v3 : triRankFastB 145 198 60 60 24 = 6617259 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 40 278 0 0 = (883351, 31816090) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 40 238 883351 31816090 = (4890098, 211199539) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 40 198 4890098 211199539 = (8198278, 471364739) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 40 158 8198278 471364739 = (10026458, 686864339) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 40 118 10026458 686864339 = (10458159, 753191723) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 40 78 10458159 753191723 = (10458168, 753193492) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 40 38 10458168 753193492 = (10458168, 753193492) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 198 60 60 24 258 32 30 cML_v3 rIL_v3 925 38 0 10458168 753193492 = (10458168, 753193492) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 198 60 60 24 258 32 = (10458168, 753193492) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 60 + 258 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof5stage3 :
    skewCheck cell5.lo cell5.hi 25000 24 ⟨145, 198, 60, 60, 24, 32, 348⟩ = true := by
  change skewCheck 876 1025 25000 24 ⟨145, 198, 60, 60, 24, 32, 348⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

end Koala7039
