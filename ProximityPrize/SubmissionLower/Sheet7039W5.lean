import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell5 : WindowCert :=
  { lo := 1181, hi := 1480
    ones := ![
    ⟨193, 263, 84, 84, 39, 5, 221744⟩,
    ⟨193, 263, 84, 84, 39, 5, 221744⟩,
    ⟨193, 263, 84, 84, 39, 5, 221744⟩,
    ⟨193, 263, 84, 84, 39, 5, 221744⟩,
    ⟨193, 263, 84, 84, 39, 5, 221744⟩,
    ⟨193, 263, 84, 84, 39, 5, 221744⟩,
    ⟨200, 272, 88, 88, 41, 6, 44738⟩,
    ⟨235, 320, 104, 104, 50, 11, 55941⟩,
    ⟨249, 338, 110, 110, 53, 13, 58429⟩,
    ⟨195, 265, 87, 87, 41, 1, 796⟩]
    h0 := ⟨92, 125, 40, 40, 18, 3, 118⟩
    h1 := ⟨92, 125, 40, 40, 18, 3, 118⟩
    mI := 0
    skI := ⟨92, 202, 69, 69, 32, 300, 2⟩
    mT := 0
    skT := ⟨92, 202, 69, 69, 32, 300, 2⟩
    mU := 0
    skU := ⟨92, 202, 69, 69, 32, 300, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804]
private theorem hMF_o4 : cFastB 84 84 39 347 84 84 = 1840 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 84 84 39 347 (nmin (263 + 1) 84) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 5 1840 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 263 84 84 39 = (408480, 62008460, 22185520) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 193 84 84 39 80 184 0 = 1042633 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 193 84 84 39 80 104 1042633 = 8784540 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 193 84 84 39 80 24 8784540 = 22358970 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 193 84 84 39 24 0 22358970 = 22815920 := by decide +kernel
private theorem hTR_o4 : triRankFastB 193 263 84 84 39 = 22815920 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 391 0 0 = (1430751, 12877401) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 351 1430751 12877401 = (10018391, 124388351) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 311 10018391 124388351 = (24496822, 476392454) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 271 24496822 476392454 = (36684456, 1153413693) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 231 36684456 1153413693 = (45964376, 2031474093) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 191 45964376 2031474093 = (52300296, 2880600093) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 151 52300296 2880600093 = (55703797, 3467529020) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 111 55703797 3467529020 = (56639387, 3662752702) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 71 56639387 3662752702 = (56657734, 3667226735) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 40 31 56657734 3667226735 = (56657734, 3667226735) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 263 84 84 39 347 5 42 cML_o4 rIL_o4 1840 31 0 56657734 3667226735 = (56657734, 3667226735) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 263 84 84 39 347 5 = (56657734, 3667226735) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 84 + 347 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 4) = true := by
  change rowCheck 1181 1480 1 ⟨193, 263, 84, 84, 39, 5, 221744⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 41 360 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 360 (nmin (272 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 272 88 88 41 = (461664, 72601368, 26268151) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 200 88 88 41 80 193 0 = 1141962 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 200 88 88 41 80 113 1141962 = 9415356 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 200 88 88 41 80 33 9415356 = 25575668 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 200 88 88 41 33 0 25575668 = 26727588 := by decide +kernel
private theorem hTR_o6 : triRankFastB 200 272 88 88 41 = 26727588 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 80 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 193 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 408 0 0 = (1478351, 14782864) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 368 1478351 14782864 = (10379191, 139205054) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 328 10379191 139205054 = (26646464, 528020516) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 288 26646464 528020516 = (40723722, 1283809791) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 248 40723722 1283809791 = (51639282, 2292895191) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 208 51639282 2292895191 = (59329242, 3307538991) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 168 59329242 3307538991 = (63795877, 4070133471) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 128 63795877 4070133471 = (65351927, 4393420995) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 88 65351927 4393420995 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 48 65452341 4417732819 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 8 65452341 4417732819 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 8 0 65452341 4417732819 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 272 88 88 41 360 6 = (65452341, 4417732819) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 360 = 40 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 408 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 6) = true := by
  change rowCheck 1181 1480 1 ⟨200, 272, 88, 88, 41, 6, 44738⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1580, 1629, 1677, 1724, 1770, 1815, 1859, 1902, 1944, 1985, 2025, 2064, 2102, 2139, 2175, 2210, 2244, 2277, 2309, 2340, 2370, 2399, 2427, 2454, 2480, 2505, 2529, 2552, 2574, 2595, 2615, 2634, 2652, 2669, 2685, 2700, 2714, 2727, 2739, 2750, 2760, 2769, 2777, 2784, 2790, 2795, 2799, 2802, 2804]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772]
private theorem hMF_o7 : cFastB 104 104 50 424 104 104 = 2805 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2805 = 52 := by decide +kernel
private theorem hML_o7 : buildCMid 104 104 50 424 (nmin (320 + 1) 104) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 11 2805 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 320 104 104 50 = (754545, 139688065, 50840455) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 235 104 104 50 50 271 0 = 338698 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 235 104 104 50 50 221 338698 = 2632270 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 235 104 104 50 50 171 2632270 = 9072114 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 235 104 104 50 50 121 9072114 = 21665530 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 235 104 104 50 50 71 21665530 = 40209385 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 235 104 104 50 50 21 40209385 = 50771420 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 235 104 104 50 21 0 50771420 = 51161040 := by decide +kernel
private theorem hTR_o7 : triRankFastB 235 320 104 104 50 = 51161040 := by
  apply triRankFastB_of_chunk
  rw [show 320 + 1 = 50 + 271 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 271 = 50 + 221 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 221 = 50 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 171 = 50 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 121 = 50 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 71 = 50 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 500 0 0 = (634000, 8869576) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 472 634000 8869576 = (4498973, 73546464) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 444 4498973 73546464 = (14127631, 264716349) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 416 14127631 264716349 = (31114624, 665801285) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 388 31114624 665801285 = (49299157, 1349730556) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 360 49299157 1349730556 = (65637246, 2342247473) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 332 65637246 2342247473 = (79842606, 3588214096) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 304 79842606 3588214096 = (91849524, 4976480976) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 276 91849524 4976480976 = (101657322, 6383996624) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 248 101657322 6383996624 = (109266000, 7687610320) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 220 109266000 7687610320 = (114675558, 8764171344) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 192 114675558 8764171344 = (117916831, 9497892766) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 164 117916831 9497892766 = (119320233, 9853880998) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 136 119320233 9853880998 = (119587227, 9928986408) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 108 119587227 9928986408 = (119587641, 9929116080) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 80 119587641 9929116080 = (119587641, 9929116080) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 52 119587641 9929116080 = (119587641, 9929116080) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 28 24 119587641 9929116080 = (119587641, 9929116080) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 320 104 104 50 424 11 52 cML_o7 rIL_o7 2805 24 0 119587641 9929116080 = (119587641, 9929116080) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 320 104 104 50 424 11 = (119587641, 9929116080) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 104 + 424 = 28 + 500 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 500 = 28 + 472 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 472 = 28 + 444 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 444 = 28 + 416 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 416 = 28 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 388 = 28 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 360 = 28 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 332 = 28 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 304 = 28 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 276 = 28 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 248 = 28 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 220 = 28 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 192 = 28 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 164 = 28 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 136 = 28 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 108 = 28 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 80 = 28 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 52 = 28 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  exact hPK_o7_18
private theorem row_o7_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 7) = true := by
  change rowCheck 1181 1480 1 ⟨235, 320, 104, 104, 50, 11, 55941⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1754, 1806, 1857, 1907, 1956, 2004, 2051, 2097, 2142, 2186, 2229, 2271, 2312, 2352, 2391, 2429, 2466, 2502, 2537, 2571, 2604, 2636, 2667, 2697, 2726, 2754, 2781, 2807, 2832, 2856, 2879, 2901, 2922, 2942, 2961, 2979, 2996, 3012, 3027, 3041, 3054, 3066, 3077, 3087, 3096, 3104, 3111, 3117, 3122, 3126, 3129, 3131]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797, 1843, 1889, 1936, 1983, 2031, 2079, 2128, 2177, 2227, 2277, 2328, 2379, 2431, 2483, 2536, 2589, 2643, 2697, 2752, 2807, 2863, 2919, 2976, 3033, 3091]
private theorem hMF_o8 : cFastB 110 110 53 448 110 110 = 3132 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3132 = 55 := by decide +kernel
private theorem hML_o8 : buildCMid 110 110 53 448 (nmin (338 + 1) 110) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 13 3132 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 338 110 110 53 = (889488, 173965113, 63403974) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 249 110 110 53 50 289 0 = 378497 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 249 110 110 53 50 239 378497 = 2847261 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 249 110 110 53 50 189 2847261 = 9720986 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 249 110 110 53 50 139 9720986 = 23207747 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 249 110 110 53 50 89 23207747 = 44152542 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 249 110 110 53 50 39 44152542 = 61797416 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 249 110 110 53 39 0 61797416 = 64147946 := by decide +kernel
private theorem hTR_o8 : triRankFastB 249 338 110 110 53 = 64147946 := by
  apply triRankFastB_of_chunk
  rw [show 338 + 1 = 50 + 289 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 289 = 50 + 239 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 239 = 50 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 189 = 50 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 139 = 50 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 89 = 50 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 530 0 0 = (668160, 10683416) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 502 668160 10683416 = (4752317, 87181162) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 474 4752317 87181162 = (14960799, 310161595) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 446 14960799 310161595 = (33421065, 774002785) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 418 33421065 774002785 = (55154076, 1565904373) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 390 55154076 1565904373 = (74904678, 2724915971) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 362 74904678 2724915971 = (92319361, 4206815501) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 334 92319361 4206815501 = (107282813, 5897367609) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 306 107282813 5897367609 = (119790777, 7659760773) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 278 119790777 7659760773 = (129843253, 9356487665) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 250 129843253 9356487665 = (137440241, 10850040957) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 222 137440241 10850040957 = (142582656, 12003130719) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 194 142582656 12003130719 = (145394793, 12710767711) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 166 145394793 12710767711 = (146416667, 12996272973) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 138 146416667 12996272973 = (146524918, 13029534817) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 110 146524918 13029534817 = (146524918, 13029534817) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 82 146524918 13029534817 = (146524918, 13029534817) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 54 146524918 13029534817 = (146524918, 13029534817) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 28 26 146524918 13029534817 = (146524918, 13029534817) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 338 110 110 53 448 13 55 cML_o8 rIL_o8 3132 26 0 146524918 13029534817 = (146524918, 13029534817) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 338 110 110 53 448 13 = (146524918, 13029534817) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 110 + 448 = 28 + 530 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 530 = 28 + 502 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 502 = 28 + 474 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 474 = 28 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 446 = 28 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 418 = 28 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 390 = 28 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 362 = 28 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 334 = 28 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 306 = 28 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 278 = 28 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 250 = 28 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 222 = 28 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 194 = 28 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 166 = 28 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 138 = 28 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 110 = 28 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 82 = 28 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 54 = 28 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 8) = true := by
  change rowCheck 1181 1480 1 ⟨249, 338, 110, 110, 53, 13, 58429⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1154, 1194, 1233, 1271, 1308, 1344, 1379, 1413, 1446, 1478, 1509, 1539, 1568, 1596, 1623, 1649, 1674, 1698, 1721, 1743, 1764, 1784, 1803, 1821, 1838, 1854, 1869, 1883, 1896, 1908, 1919, 1929, 1938, 1946, 1953, 1959, 1964, 1968, 1971, 1973]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933]
private theorem hMF_o9 : cFastB 87 87 41 352 87 87 = 1974 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1974 = 44 := by decide +kernel
private theorem hML_o9 : buildCMid 87 87 41 352 (nmin (265 + 1) 87) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1974 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 265 87 87 41 = (439215, 67422299, 24710658) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 195 87 87 41 80 186 0 = 1182810 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 195 87 87 41 80 106 1182810 = 9531599 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 195 87 87 41 80 26 9531599 = 24178350 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 195 87 87 41 26 0 24178350 = 24755745 := by decide +kernel
private theorem hTR_o9 : triRankFastB 195 265 87 87 41 = 24755745 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 399 0 0 = (1466451, 7331931) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 359 1466451 7331931 = (10288991, 86560521) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 319 10288991 86560521 = (26257042, 369271452) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 279 26257042 369271452 = (40346324, 980605518) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 239 40346324 980605518 = (51429883, 1876298211) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 199 51429883 1876298211 = (59355523, 2829576551) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 159 59355523 2829576551 = (64125039, 3588240317) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 119 64125039 3588240317 = (65978969, 3951857454) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 79 65978969 3951857454 = (66160779, 3993707497) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 40 39 66160779 3993707497 = (66160779, 3993707497) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 265 87 87 41 352 1 44 cML_o9 rIL_o9 1974 39 0 66160779 3993707497 = (66160779, 3993707497) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 265 87 87 41 352 1 = (66160779, 3993707497) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 87 + 352 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck cell5.lo cell5.hi 1 (cell5.ones 9) = true := by
  change rowCheck 1181 1480 1 ⟨195, 265, 87, 87, 41, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_h0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423]
private theorem hMF_h0 : cFastB 40 40 18 165 40 40 = 437 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem hML_h0 : buildCMid 40 40 18 165 (nmin (125 + 1) 40) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 3 437 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 125 40 40 18 = (46322, 3342176, 1190160) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 92 40 40 18 80 46 0 = 552397 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 92 40 40 18 46 0 552397 = 1244605 := by decide +kernel
private theorem hTR_h0 : triRankFastB 92 125 40 40 18 = 1244605 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 125 40 40 18 165 3 20 cML_h0 rIL_h0 437 40 165 0 0 = (621231, 4373295) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 125 40 40 18 165 3 20 cML_h0 rIL_h0 437 40 125 621231 4373295 = (2071616, 36083159) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 125 40 40 18 165 3 20 cML_h0 rIL_h0 437 40 85 2071616 36083159 = (2847476, 81477779) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 125 40 40 18 165 3 20 cML_h0 rIL_h0 437 40 45 2847476 81477779 = (2995509, 95007030) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 125 40 40 18 165 3 20 cML_h0 rIL_h0 437 40 5 2995509 95007030 = (2995509, 95007030) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 125 40 40 18 165 3 20 cML_h0 rIL_h0 437 5 0 2995509 95007030 = (2995509, 95007030) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 125 40 40 18 165 3 = (2995509, 95007030) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 40 + 165 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  exact hPK_h0_5
private theorem row_h0_ok : rowCheck cell5.lo cell5.hi 2 (cell5.h0) = true := by
  change rowCheck 1181 1480 2 ⟨92, 125, 40, 40, 18, 3, 118⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window5_ok : windowCheck cell5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060]
private theorem hMF_z0 : cFastB 64 64 30 265 64 64 = 1085 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 30 265 (nmin (201 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 10 1085 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 289 0 0 = (1032101, 14460843) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 249 1032101 14460843 = (6348601, 120975285) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 209 6348601 120975285 = (11619372, 371983818) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 169 11619372 371983818 = (15163272, 679766918) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 129 15163272 679766918 = (16971582, 906561411) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 89 16971582 906561411 = (17311982, 961010339) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 49 17311982 961010339 = (17311982, 961010339) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 40 9 17311982 961010339 = (17311982, 961010339) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 201 64 64 30 265 10 32 cML_z0 rIL_z0 1085 9 0 17311982 961010339 = (17311982, 961010339) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 201 64 64 30 265 10 = (17311982, 961010339) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v0 : cFastB 64 64 30 265 64 64 = 1085 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 30 265 (nmin (201 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 47 1085 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 201 64 64 30 = (184450, 21389690, 7628480) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 148 64 64 30 80 122 0 = 838550 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 148 64 64 30 80 42 838550 = 6440452 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 148 64 64 30 42 0 6440452 = 7952880 := by decide +kernel
private theorem hTR_v0 : triRankFastB 148 201 64 64 30 = 7952880 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 289 0 0 = (811951, 41426887) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 249 811951 41426887 = (4800859, 273157317) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 209 4800859 273157317 = (8244599, 581754737) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 169 8244599 581754737 = (9952420, 801299220) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 129 9952420 801299220 = (10198932, 841520811) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 89 10198932 841520811 = (10198932, 841520811) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 49 10198932 841520811 = (10198932, 841520811) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 40 9 10198932 841520811 = (10198932, 841520811) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 201 64 64 30 265 47 32 cML_v0 rIL_v0 1085 9 0 10198932 841520811 = (10198932, 841520811) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 201 64 64 30 265 47 = (10198932, 841520811) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof5stage0 :
    skewCheck cell5.lo cell5.hi 25000 10 ⟨148, 201, 64, 64, 30, 47, 143⟩ = true := by
  change skewCheck 1181 1480 25000 10 ⟨148, 201, 64, 64, 30, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem hMF_z1 : cFastB 62 62 29 257 62 62 = 1020 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_z1 : buildCMid 62 62 29 257 (nmin (195 + 1) 62) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 14 1020 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 40 279 0 0 = (972601, 17519857) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 40 239 972601 17519857 = (5770903, 137492065) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 40 199 5770903 137492065 = (10189068, 383708893) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 40 159 10189068 383708893 = (12975948, 648804413) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 40 119 12975948 648804413 = (14138958, 803500963) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 40 79 14138958 803500963 = (14226669, 818088693) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 40 39 14226669 818088693 = (14226669, 818088693) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 195 62 62 29 257 14 31 cML_z1 rIL_z1 1020 39 0 14226669 818088693 = (14226669, 818088693) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 195 62 62 29 257 14 = (14226669, 818088693) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v1 : cFastB 62 62 29 257 62 62 = 1020 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_v1 : buildCMid 62 62 29 257 (nmin (195 + 1) 62) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 38 1020 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 195 62 62 29 = (168300, 18930605, 6741385) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 143 62 62 29 80 116 0 = 795399 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 143 62 62 29 80 36 795399 = 5997857 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 143 62 62 29 36 0 5997857 = 6976209 := by decide +kernel
private theorem hTR_v1 : triRankFastB 143 195 62 62 29 = 6976209 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 40 279 0 0 = (829801, 34868545) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 40 239 829801 34868545 = (4789958, 232010840) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 40 199 4789958 232010840 = (8118398, 506181600) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 40 159 8118398 506181600 = (9814843, 712067362) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 40 119 9814843 712067362 = (10090787, 755115939) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 40 79 10090787 755115939 = (10090787, 755115939) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 40 39 10090787 755115939 = (10090787, 755115939) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 195 62 62 29 257 38 31 cML_v1 rIL_v1 1020 39 0 10090787 755115939 = (10090787, 755115939) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 195 62 62 29 257 38 = (10090787, 755115939) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof5stage1 :
    skewCheck cell5.lo cell5.hi 25000 14 ⟨143, 195, 62, 62, 29, 38, 155⟩ = true := by
  change skewCheck 1181 1480 25000 14 ⟨143, 195, 62, 62, 29, 38, 155⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852]
private theorem hMF_z2 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_z2 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 20 868 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 40 252 0 0 = (835751, 20074766) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 40 212 835751 20074766 = (4462000, 141306317) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 40 172 4462000 141306317 = (7283880, 333244317) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 40 132 7283880 333244317 = (8716961, 486366194) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 40 92 8716961 486366194 = (8945730, 518603438) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 40 52 8945730 518603438 = (8945730, 518603438) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 40 12 8945730 518603438 = (8945730, 518603438) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 178 57 57 27 235 20 29 cML_z2 rIL_z2 868 12 0 8945730 518603438 = (8945730, 518603438) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 178 57 57 27 235 20 = (8945730, 518603438) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864]
private theorem hMF_v2 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_v2 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 24 868 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 178 57 57 27 = (130634, 13424922, 4810624) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 131 57 57 27 80 99 0 = 765559 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 131 57 57 27 80 19 765559 = 4825002 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 131 57 57 27 19 0 4825002 = 4981277 := by decide +kernel
private theorem hTR_v2 : triRankFastB 131 178 57 57 27 = 4981277 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 40 252 0 0 = (811951, 22752014) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 40 212 811951 22752014 = (4309032, 154306887) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 40 172 4309032 154306887 = (6977792, 347533767) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 40 132 6977792 347533767 = (8257833, 489702898) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 40 92 8257833 489702898 = (8410583, 511803524) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 40 52 8410583 511803524 = (8410583, 511803524) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 40 12 8410583 511803524 = (8410583, 511803524) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 178 57 57 27 235 24 29 cML_v2 rIL_v2 868 12 0 8410583 511803524 = (8410583, 511803524) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 178 57 57 27 235 24 = (8410583, 511803524) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof5stage2 :
    skewCheck cell5.lo cell5.hi 25000 20 ⟨131, 178, 57, 57, 27, 24, 174⟩ = true := by
  change skewCheck 1181 1480 25000 20 ⟨131, 178, 57, 57, 27, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem hMF_z3 : cFastB 56 56 25 236 56 56 = 832 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_z3 : buildCMid 56 56 25 236 (nmin (180 + 1) 56) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 25 832 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 40 252 0 0 = (817901, 23736354) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 40 212 817901 23736354 = (4241574, 157775733) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 40 172 4241574 157775733 = (6814214, 349374653) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 40 132 6814214 349374653 = (8055693, 489866475) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 40 92 8055693 489866475 = (8206593, 512011145) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 40 52 8206593 512011145 = (8206593, 512011145) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 40 12 8206593 512011145 = (8206593, 512011145) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 180 56 56 25 236 25 28 cML_z3 rIL_z3 832 12 0 8206593 512011145 = (8206593, 512011145) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 180 56 56 25 236 25 = (8206593, 512011145) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799]
private theorem hMF_v3 : cFastB 56 56 25 236 56 56 = 832 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_v3 : buildCMid 56 56 25 236 (nmin (180 + 1) 56) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 19 832 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 180 56 56 25 = (127296, 13179920, 4590235) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 132 56 56 25 80 101 0 = 696812 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 132 56 56 25 80 21 696812 = 4685303 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 132 56 56 25 21 0 4685303 = 4892510 := by decide +kernel
private theorem hTR_v3 : triRankFastB 132 180 56 56 25 = 4892510 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 40 252 0 0 = (853601, 19649082) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 40 212 853601 19649082 = (4465383, 138406975) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 40 172 4465383 138406975 = (7256623, 328064895) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 40 132 7256623 328064895 = (8716663, 484100394) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 40 92 8716663 484100394 = (8983932, 521848665) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 40 52 8983932 521848665 = (8983932, 521848665) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 40 12 8983932 521848665 = (8983932, 521848665) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 180 56 56 25 236 19 28 cML_v3 rIL_v3 832 12 0 8983932 521848665 = (8983932, 521848665) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 180 56 56 25 236 19 = (8983932, 521848665) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof5stage3 :
    skewCheck cell5.lo cell5.hi 25000 25 ⟨132, 180, 56, 56, 25, 19, 179⟩ = true := by
  change skewCheck 1181 1480 25000 25 ⟨132, 180, 56, 56, 25, 19, 179⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)


end Koala7039
