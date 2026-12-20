import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell6 : WindowCert :=
  { lo := 1026, hi := 1180
    ones := ![
    ⟨194, 264, 85, 85, 40, 6, 48476⟩,
    ⟨194, 264, 85, 85, 40, 6, 48476⟩,
    ⟨194, 264, 85, 85, 40, 6, 48476⟩,
    ⟨194, 264, 85, 85, 40, 6, 48476⟩,
    ⟨194, 264, 85, 85, 40, 6, 48476⟩,
    ⟨194, 264, 85, 85, 40, 6, 48476⟩,
    ⟨188, 255, 83, 83, 38, 5, 102044⟩,
    ⟨224, 305, 98, 98, 45, 11, 22161⟩,
    ⟨248, 337, 109, 109, 51, 16, 101868⟩,
    ⟨245, 333, 108, 108, 50, 14, 5232⟩]
    h0 := ⟨98, 133, 43, 43, 20, 2, 110⟩
    h1 := ⟨98, 133, 43, 43, 20, 2, 110⟩
    mI := 0
    skI := ⟨98, 204, 65, 65, 30, 300, 3⟩
    mT := 0
    skT := ⟨98, 204, 65, 65, 30, 300, 3⟩
    mU := 0
    skU := ⟨98, 204, 65, 65, 30, 300, 3⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1106, 1145, 1183, 1220, 1256, 1291, 1325, 1358, 1390, 1421, 1451, 1480, 1508, 1535, 1561, 1586, 1610, 1633, 1655, 1676, 1696, 1715, 1733, 1750, 1766, 1781, 1795, 1808, 1820, 1831, 1841, 1850, 1858, 1865, 1871, 1876, 1880, 1883, 1885]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873]
private theorem hMF_o4 : cFastB 85 85 40 349 85 85 = 1886 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1886 = 43 := by decide +kernel
private theorem hML_o4 : buildCMid 85 85 40 349 (nmin (264 + 1) 85) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 6 1886 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 264 85 85 40 = (419635, 64010840, 23076440) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 194 85 85 40 80 185 0 = 1089101 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 194 85 85 40 80 105 1089101 = 9038060 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 194 85 85 40 80 25 9038060 = 23054890 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 194 85 85 40 25 0 23054890 = 23569690 := by decide +kernel
private theorem hTR_o4 : triRankFastB 194 264 85 85 40 = 23569690 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 394 0 0 = (1430751, 14308152) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 354 1430751 14308152 = (10018391, 134406742) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 314 10018391 134406742 = (24795137, 506508155) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 274 24795137 506508155 = (37243229, 1211745726) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 234 37243229 1211745726 = (46708989, 2118182026) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 194 46708989 2118182026 = (53157149, 2989759126) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 154 53157149 2989759126 = (56599970, 3587468793) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 114 56599970 3587468793 = (57529180, 3782481336) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 74 57529180 3782481336 = (57545798, 3786558374) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 40 34 57545798 3786558374 = (57545798, 3786558374) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 264 85 85 40 349 6 43 cML_o4 rIL_o4 1886 34 0 57545798 3786558374 = (57545798, 3786558374) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 264 85 85 40 349 6 = (57545798, 3786558374) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 85 + 349 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 4) = true := by
  change rowCheck 1026 1180 1 ⟨194, 264, 85, 85, 40, 6, 48476⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761]
private theorem hMF_o6 : cFastB 83 83 38 338 83 83 = 1794 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 83 83 38 338 (nmin (255 + 1) 83) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1794 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 255 83 83 38 = (384813, 56776811, 20618494) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 188 83 83 38 80 176 0 = 1117637 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 188 83 83 38 80 96 1117637 = 9022142 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 188 83 83 38 80 16 9022142 = 20857947 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 188 83 83 38 16 0 20857947 = 21002175 := by decide +kernel
private theorem hTR_o6 : triRankFastB 188 255 83 83 38 = 21002175 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 381 0 0 = (1383151, 12450289) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 341 1383151 12450289 = (9656941, 119950524) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 301 9656941 119950524 = (23224364, 457028173) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 261 23224364 457028173 = (34489510, 1094654400) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 221 34489510 1094654400 = (42913310, 1901109780) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 181 42913310 1901109780 = (48466710, 2650952360) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 141 48466710 2650952360 = (51185385, 3121493928) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 101 51185385 3121493928 = (51742215, 3237532407) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 61 51742215 3237532407 = (51742964, 3237717453) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 40 21 51742964 3237717453 = (51742964, 3237717453) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 255 83 83 38 338 5 42 cML_o6 rIL_o6 1794 21 0 51742964 3237717453 = (51742964, 3237717453) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 255 83 83 38 338 5 = (51742964, 3237717453) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 83 + 338 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 6) = true := by
  change rowCheck 1026 1180 1 ⟨188, 255, 83, 83, 38, 5, 102044⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1449, 1494, 1538, 1581, 1623, 1664, 1704, 1743, 1781, 1818, 1854, 1889, 1923, 1956, 1988, 2019, 2049, 2078, 2106, 2133, 2159, 2184, 2208, 2231, 2253, 2274, 2294, 2313, 2331, 2348, 2364, 2379, 2393, 2406, 2418, 2429, 2439, 2448, 2456, 2463, 2469, 2474, 2478, 2481, 2483]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454]
private theorem hMF_o7 : cFastB 98 98 45 403 98 98 = 2484 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2484 = 49 := by decide +kernel
private theorem hML_o7 : buildCMid 98 98 45 403 (nmin (305 + 1) 98) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 11 2484 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 305 98 98 45 = (638388, 112474071, 40436277) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 224 98 98 45 50 256 0 = 301130 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 224 98 98 45 50 206 301130 = 2413044 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 224 98 98 45 50 156 2413044 = 8397368 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 224 98 98 45 50 106 8397368 = 20023653 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 224 98 98 45 50 56 20023653 = 35757112 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 224 98 98 45 50 6 35757112 = 41345360 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 224 98 98 45 6 0 41345360 = 41357694 := by decide +kernel
private theorem hTR_o7 : triRankFastB 224 305 98 98 45 = 41357694 := by
  apply triRankFastB_of_chunk
  rw [show 305 + 1 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 473 0 0 = (601975, 8421901) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 445 601975 8421901 = (4261463, 69674529) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 417 4261463 69674529 = (13346536, 250162929) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 389 13346536 250162929 = (28509271, 626294815) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 361 28509271 626294815 = (43456757, 1255738923) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 333 43456757 1255738923 = (56656179, 2138989376) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 305 56656179 2138989376 = (67925899, 3204484688) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 277 67925899 3204484688 = (77248163, 4346059360) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 249 77248163 4346059360 = (84622971, 5454655856) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 221 84622971 5454655856 = (90050323, 6421216640) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 193 90050323 6421216640 = (93532619, 7137210208) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 165 93532619 7137210208 = (95221180, 7530379289) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 137 95221180 7530379289 = (95660633, 7644763732) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 109 95660633 7644763732 = (95670568, 7647630818) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 81 95670568 7647630818 = (95670568, 7647630818) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 53 95670568 7647630818 = (95670568, 7647630818) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 28 25 95670568 7647630818 = (95670568, 7647630818) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 305 98 98 45 403 11 49 cML_o7 rIL_o7 2484 25 0 95670568 7647630818 = (95670568, 7647630818) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 305 98 98 45 403 11 = (95670568, 7647630818) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 98 + 403 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  exact hPK_o7_17
private theorem row_o7_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 7) = true := by
  change rowCheck 1026 1180 1 ⟨224, 305, 98, 98, 45, 11, 22161⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1793, 1843, 1892, 1940, 1987, 2033, 2078, 2122, 2165, 2207, 2248, 2288, 2327, 2365, 2402, 2438, 2473, 2507, 2540, 2572, 2603, 2633, 2662, 2690, 2717, 2743, 2768, 2792, 2815, 2837, 2858, 2878, 2897, 2915, 2932, 2948, 2963, 2977, 2990, 3002, 3013, 3023, 3032, 3040, 3047, 3053, 3058, 3062, 3065, 3067]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232, 1273, 1314, 1356, 1398, 1441, 1484, 1528, 1572, 1617, 1662, 1708, 1754, 1801, 1848, 1896, 1944, 1993, 2042, 2092, 2142, 2193, 2244, 2296, 2348, 2401, 2454, 2508, 2562, 2617, 2672, 2728, 2784, 2841, 2898, 2956, 3014]
private theorem hMF_o8 : cFastB 109 109 51 446 109 109 = 3068 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3068 = 55 := by decide +kernel
private theorem hML_o8 : buildCMid 109 109 51 446 (nmin (337 + 1) 109) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 16 3068 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 337 109 109 51 = (869778, 169468650, 61360182) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 248 109 109 51 50 288 0 = 358113 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 248 109 109 51 50 238 358113 = 2746863 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 248 109 109 51 50 188 2746863 = 9456046 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 248 109 109 51 50 138 9456046 = 22661846 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 248 109 109 51 50 88 22661846 = 43173041 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 248 109 109 51 50 38 43173041 = 60279270 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 248 109 109 51 38 0 60279270 = 62455340 := by decide +kernel
private theorem hTR_o8 : triRankFastB 248 337 109 109 51 = 62455340 := by
  apply triRankFastB_of_chunk
  rw [show 337 + 1 = 50 + 288 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 288 = 50 + 238 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 238 = 50 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 188 = 50 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 138 = 50 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 88 = 50 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 527 0 0 = (659620, 12525816) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 499 659620 12525816 = (4688981, 100088917) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 471 4688981 100088917 = (14752507, 350121620) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 443 14752507 350121620 = (32891865, 861588277) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 415 32891865 861588277 = (53741607, 1717042990) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 387 53741607 1717042990 = (72529827, 2932851496) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 359 72529827 2932851496 = (88972469, 4443562254) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 331 88972469 4443562254 = (103010129, 6125774002) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 303 103010129 6125774002 = (114642477, 7844840022) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 275 114642477 7844840022 = (123869513, 9466062842) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 247 123869513 9466062842 = (130691237, 10854744990) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 219 130691237 10854744990 = (135110813, 11876951834) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 191 135110813 11876951834 = (137311949, 12446921878) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 163 137311949 12446921878 = (137945477, 12628832297) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 135 137945477 12628832297 = (137971083, 12636918559) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 107 137971083 12636918559 = (137971083, 12636918559) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 79 137971083 12636918559 = (137971083, 12636918559) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 51 137971083 12636918559 = (137971083, 12636918559) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 28 23 137971083 12636918559 = (137971083, 12636918559) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 337 109 109 51 446 16 55 cML_o8 rIL_o8 3068 23 0 137971083 12636918559 = (137971083, 12636918559) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 337 109 109 51 446 16 = (137971083, 12636918559) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 109 + 446 = 28 + 527 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 527 = 28 + 499 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 499 = 28 + 471 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 471 = 28 + 443 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 443 = 28 + 415 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 415 = 28 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 387 = 28 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 359 = 28 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 331 = 28 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 303 = 28 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 275 = 28 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 247 = 28 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 219 = 28 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 191 = 28 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 163 = 28 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 135 = 28 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 107 = 28 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 79 = 28 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 51 = 28 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 8) = true := by
  change rowCheck 1026 1180 1 ⟨248, 337, 109, 109, 51, 16, 101868⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991]
private theorem hMF_o9 : cFastB 108 108 50 441 108 108 = 3009 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem hML_o9 : buildCMid 108 108 50 441 (nmin (333 + 1) 108) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 14 3009 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 333 108 108 50 = (842520, 162265340, 58846520) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 245 108 108 50 50 284 0 = 357784 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 245 108 108 50 50 234 357784 = 2734887 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 245 108 108 50 50 184 2734887 = 9399927 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 245 108 108 50 50 134 9399927 = 22490488 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 245 108 108 50 50 84 22490488 = 42623263 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 245 108 108 50 50 34 42623263 = 58149263 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 245 108 108 50 34 0 58149263 = 59721848 := by decide +kernel
private theorem hTR_o9 : triRankFastB 245 333 108 108 50 = 59721848 := by
  apply triRankFastB_of_chunk
  rw [show 333 + 1 = 50 + 284 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 284 = 50 + 234 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 234 = 50 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 184 = 50 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 134 = 50 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 84 = 50 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 521 0 0 = (655350, 11134076) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 493 655350 11134076 = (4657313, 90099693) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 465 4657313 90099693 = (14648361, 318363712) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 437 14648361 318363712 = (32596276, 789784416) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 409 32596276 789784416 = (52906380, 1585190059) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 381 52906380 1585190059 = (71232367, 2728187708) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 353 71232367 2728187708 = (87272667, 4161052768) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 325 87272667 4161052768 = (100954769, 5765501754) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 297 100954769 5765501754 = (112277815, 7409559204) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 269 112277815 7409559204 = (121241805, 8961117982) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 241 121241805 8961117982 = (127846739, 10288070952) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 213 127846739 10288070952 = (132097836, 11259564065) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 185 132097836 11259564065 = (134199768, 11797736789) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 157 134199768 11797736789 = (134794460, 11966675936) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 129 134794460 11966675936 = (134816426, 11973543741) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 101 134816426 11973543741 = (134816426, 11973543741) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 73 134816426 11973543741 = (134816426, 11973543741) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 45 134816426 11973543741 = (134816426, 11973543741) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 28 17 134816426 11973543741 = (134816426, 11973543741) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 333 108 108 50 441 14 54 cML_o9 rIL_o9 3009 17 0 134816426 11973543741 = (134816426, 11973543741) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 333 108 108 50 441 14 = (134816426, 11973543741) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 108 + 441 = 28 + 521 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 521 = 28 + 493 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 493 = 28 + 465 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 465 = 28 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 437 = 28 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 409 = 28 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 381 = 28 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 353 = 28 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 325 = 28 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 297 = 28 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 269 = 28 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 241 = 28 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 213 = 28 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 185 = 28 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 157 = 28 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 129 = 28 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 101 = 28 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 73 = 28 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 45 = 28 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  exact hPK_o9_19
private theorem row_o9_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 9) = true := by
  change rowCheck 1026 1180 1 ⟨245, 333, 108, 108, 50, 14, 5232⟩ = true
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
private theorem row_h0_ok : rowCheck cell6.lo cell6.hi 2 (cell6.h0) = true := by
  change rowCheck 1026 1180 2 ⟨98, 133, 43, 43, 20, 2, 110⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window6_ok : windowCheck cell6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900, 936, 972, 1009, 1046, 1084]
private theorem hMF_z0 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 15 1116 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 294 0 0 = (1020201, 19395570) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 254 1020201 19395570 = (6322531, 152870296) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 214 6322531 152870296 = (11562300, 437165715) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 174 11562300 437165715 = (15018500, 761142835) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 134 15018500 761142835 = (16690015, 982309212) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 94 16690015 982309212 = (16930006, 1022289890) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 54 16930006 1022289890 = (16930006, 1022289890) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 40 14 16930006 1022289890 = (16930006, 1022289890) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 204 65 65 30 269 15 33 cML_z0 rIL_z0 1116 14 0 16930006 1022289890 = (16930006, 1022289890) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 204 65 65 30 269 15 = (16930006, 1022289890) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v0 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 37 1116 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 204 65 65 30 = (192510, 22659450, 8078910) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 150 65 65 30 80 125 0 = 842564 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 150 65 65 30 80 45 842564 = 6576940 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 150 65 65 30 45 0 6576940 = 8395095 := by decide +kernel
private theorem hTR_v0 : triRankFastB 150 204 65 65 30 = 8395095 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 294 0 0 = (889301, 36476634) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 254 889301 36476634 = (5392890, 251662149) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 214 5392890 251662149 = (9531650, 578268669) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 174 9531650 578268669 = (11884810, 856535989) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 134 11884810 856535989 = (12526490, 955936423) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 94 12526490 955936423 = (12528086, 956246007) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 54 12528086 956246007 = (12528086, 956246007) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 40 14 12528086 956246007 = (12528086, 956246007) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 204 65 65 30 269 37 33 cML_v0 rIL_v0 1116 14 0 12528086 956246007 = (12528086, 956246007) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 204 65 65 30 269 37 = (12528086, 956246007) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof6stage0 :
    skewCheck cell6.lo cell6.hi 25000 15 ⟨150, 204, 65, 65, 30, 37, 149⟩ = true := by
  change skewCheck 1026 1180 25000 15 ⟨150, 204, 65, 65, 30, 37, 149⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907]
private theorem hMF_z1 : cFastB 59 59 27 246 59 59 = 924 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z1 : buildCMid 59 59 27 246 (nmin (187 + 1) 59) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 21 924 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 40 265 0 0 = (883351, 22099229) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 40 225 883351 22099229 = (4912668, 157813506) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 40 185 4912668 157813506 = (8237788, 382200146) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 40 145 8237788 382200146 = (10084508, 579133986) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 40 105 10084508 579133986 = (10535348, 643296913) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 40 65 10535348 643296913 = (10535609, 643344223) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 40 25 10535609 643344223 = (10535609, 643344223) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 187 59 59 27 246 21 30 cML_z1 rIL_z1 924 25 0 10535609 643344223 = (10535609, 643344223) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 187 59 59 27 246 21 = (10535609, 643344223) := by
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
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906]
private theorem hMF_v1 : cFastB 59 59 27 246 59 59 = 924 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v1 : buildCMid 59 59 27 246 (nmin (187 + 1) 59) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 24 924 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 187 59 59 27 = (146454, 15781612, 5574296) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 137 59 59 27 80 108 0 = 745757 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 137 59 59 27 80 28 745757 = 5344082 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 137 59 59 27 28 0 5344082 = 5818087 := by decide +kernel
private theorem hTR_v1 : triRankFastB 137 187 59 59 27 = 5818087 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 40 265 0 0 = (865501, 24249965) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 40 225 865501 24249965 = (4794528, 168889843) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 40 185 4794528 168889843 = (7997128, 395590843) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 40 145 7997128 395590843 = (9721328, 585037437) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 40 105 9721328 585037437 = (10083262, 637508250) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 40 65 10083262 637508250 = (10083262, 637508250) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 40 25 10083262 637508250 = (10083262, 637508250) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 187 59 59 27 246 24 30 cML_v1 rIL_v1 924 25 0 10083262 637508250 = (10083262, 637508250) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 187 59 59 27 246 24 = (10083262, 637508250) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 59 + 246 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof6stage1 :
    skewCheck cell6.lo cell6.hi 25000 21 ⟨137, 187, 59, 59, 27, 24, 174⟩ = true := by
  change skewCheck 1026 1180 25000 21 ⟨137, 187, 59, 59, 27, 24, 174⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 524, 552, 579, 605, 630, 654, 677, 699, 720, 740, 759, 777, 794, 810, 825, 839, 852, 864, 875, 885, 894, 902, 909, 915, 920, 924, 927, 929]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904]
private theorem hMF_z2 : cFastB 59 59 29 245 59 59 = 930 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 930 = 30 := by decide +kernel
private theorem hML_z2 : buildCMid 59 59 29 245 (nmin (186 + 1) 59) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 29 930 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 40 264 0 0 = (829801, 27400336) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 40 224 829801 27400336 = (4580395, 184451326) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 40 184 4580395 184451326 = (7575315, 411655666) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 40 144 7575315 411655666 = (9082240, 584573499) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 40 104 9082240 584573499 = (9310165, 618520893) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 40 64 9310165 618520893 = (9310165, 618520893) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 40 24 9310165 618520893 = (9310165, 618520893) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 186 59 59 29 245 29 30 cML_z2 rIL_z2 930 24 0 9310165 618520893 = (9310165, 618520893) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 186 59 59 29 245 29 = (9310165, 618520893) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 524, 552, 579, 605, 630, 654, 677, 699, 720, 740, 759, 777, 794, 810, 825, 839, 852, 864, 875, 885, 894, 902, 909, 915, 920, 924, 927, 929]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912]
private theorem hMF_v2 : cFastB 59 59 29 245 59 59 = 930 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 930 = 30 := by decide +kernel
private theorem hML_v2 : buildCMid 59 59 29 245 (nmin (186 + 1) 59) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 19 930 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 186 59 59 29 = (146475, 15710645, 5592865) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 137 59 59 29 80 107 0 = 780349 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 137 59 59 29 80 27 780349 = 5426169 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 137 59 59 29 27 0 5426169 = 5855514 := by decide +kernel
private theorem hTR_v2 : triRankFastB 137 186 59 59 29 = 5855514 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 40 264 0 0 = (889301, 20469216) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 40 224 889301 20469216 = (4973002, 149150851) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 40 184 4973002 149150851 = (8372442, 370257751) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 40 144 8372442 370257751 = (10283882, 569439851) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 40 104 10283882 569439851 = (10780077, 638953655) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 40 64 10780077 638953655 = (10781103, 639135649) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 40 24 10781103 639135649 = (10781103, 639135649) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 186 59 59 29 245 19 30 cML_v2 rIL_v2 930 24 0 10781103 639135649 = (10781103, 639135649) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 186 59 59 29 245 19 = (10781103, 639135649) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof6stage2 :
    skewCheck cell6.lo cell6.hi 25000 29 ⟨137, 186, 59, 59, 29, 19, 199⟩ = true := by
  change skewCheck 1026 1180 25000 29 ⟨137, 186, 59, 59, 29, 19, 199⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

end Koala7039
