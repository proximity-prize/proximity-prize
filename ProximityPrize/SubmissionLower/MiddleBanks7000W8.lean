import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570]
private theorem hMF_o4 : cFastB 78 78 36 320 78 78 = 1591 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 78 78 36 320 (nmin (242 + 1) 78) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1591 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 242 78 78 36 = (324564, 45388048, 16352816) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 178 78 78 36 80 163 0 = 1015696 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 178 78 78 36 80 83 1015696 = 8313638 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 178 78 78 36 80 3 8313638 = 16750537 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 178 78 78 36 3 0 16750537 = 16752302 := by decide +kernel
private theorem hTR_o4 : triRankFastB 178 242 78 78 36 = 16752302 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 358 0 0 = (1311751, 10497870) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 318 1311751 10497870 = (9102715, 104171732) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 278 9102715 104171732 = (20410935, 399578472) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 238 20410935 399578472 = (29536115, 942882771) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 198 29536115 942882771 = (36126695, 1594515711) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 158 36126695 1594515711 = (40171676, 2152268811) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 118 40171676 2152268811 = (41783285, 2434429105) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 78 41783285 2434429105 = (41940155, 2467146516) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 40 38 41940155 2467146516 = (41940155, 2467146516) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 242 78 78 36 320 4 39 cML_o4 rIL_o4 1591 38 0 41940155 2467146516 = (41940155, 2467146516) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 242 78 78 36 320 4 = (41940155, 2467146516) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 78 + 320 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 3501 3623 1 ⟨178, 242, 78, 78, 36, 4, 165988⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1065, 1104, 1142, 1179, 1215, 1250, 1284, 1317, 1349, 1380, 1410, 1439, 1467, 1494, 1520, 1545, 1569, 1592, 1614, 1635, 1655, 1674, 1692, 1709, 1725, 1740, 1754, 1767, 1779, 1790, 1800, 1809, 1817, 1824, 1830, 1835, 1839, 1842, 1844]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804]
private theorem hMF_o5 : cFastB 84 84 40 347 84 84 = 1845 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1845 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 84 84 40 347 (nmin (263 + 1) 84) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1845 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 263 84 84 40 = (409590, 62177730, 22276530) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 193 84 84 40 80 184 0 = 1045768 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 193 84 84 40 80 104 1045768 = 8808685 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 193 84 84 40 80 24 8808685 = 22420475 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 193 84 84 40 24 0 22420475 = 22877425 := by decide +kernel
private theorem hTR_o5 : triRankFastB 193 263 84 84 40 = 22877425 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 391 0 0 = (1430751, 12877401) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 351 1430751 12877401 = (10018391, 124388351) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 311 10018391 124388351 = (24538730, 476507359) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 271 24538730 476507359 = (36764951, 1154700264) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 231 36764951 1154700264 = (46075571, 2034912764) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 191 46075571 2034912764 = (52434191, 2886550864) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 151 52434191 2886550864 = (55852392, 3475711159) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 111 55852392 3475711159 = (56794682, 3672237295) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 71 56794682 3672237295 = (56813484, 3676819850) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 40 31 56813484 3676819850 = (56813484, 3676819850) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 263 84 84 40 347 5 42 cML_o5 rIL_o5 1845 31 0 56813484 3676819850 = (56813484, 3676819850) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 263 84 84 40 347 5 = (56813484, 3676819850) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 84 + 347 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 3501 3623 1 ⟨193, 263, 84, 84, 40, 5, 610399⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241]
private theorem hMF_o6 : cFastB 94 94 43 388 94 94 = 2288 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem hML_o6 : buildCMid 94 94 43 388 (nmin (294 + 1) 94) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2288 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 294 94 94 43 = (567424, 96303636, 34465112) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 216 94 94 43 50 245 0 = 283484 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 216 94 94 43 50 195 283484 = 2303334 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 216 94 94 43 50 145 2303334 = 8036227 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 216 94 94 43 50 95 8036227 = 19080777 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 216 94 94 43 50 45 19080777 = 32535152 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 216 94 94 43 45 0 32535152 = 35502325 := by decide +kernel
private theorem hTR_o6 : triRankFastB 216 294 94 94 43 = 35502325 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 50 + 245 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 245 = 50 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 195 = 50 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 145 = 50 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 95 = 50 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  exact hTR_o6_5
private theorem hPK_o6_0 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 442 0 0 = (1609251, 16088322) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 402 1609251 16088322 = (11371391, 152400412) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 362 11371391 152400412 = (31140452, 585271923) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 322 31140452 585271923 = (49379326, 1464252212) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 282 49379326 1464252212 = (64125718, 2730045493) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 242 64125718 2730045493 = (75211998, 4121200213) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 202 75211998 4121200213 = (82637478, 5344946933) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 162 82637478 5344946933 = (86450144, 6119184744) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 122 86450144 6119184744 = (87419174, 6351311740) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 82 87419174 6351311740 = (87432541, 6355004954) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 42 87432541 6355004954 = (87432541, 6355004954) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 40 2 87432541 6355004954 = (87432541, 6355004954) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 294 94 94 43 388 6 47 cML_o6 rIL_o6 2288 2 0 87432541 6355004954 = (87432541, 6355004954) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 294 94 94 43 388 6 = (87432541, 6355004954) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 94 + 388 = 40 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 442 = 40 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 402 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  exact hPK_o6_12
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 3501 3623 1 ⟨216, 294, 94, 94, 43, 6, 8972⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1448, 1492, 1535, 1577, 1618, 1658, 1697, 1735, 1772, 1808, 1843, 1877, 1910, 1942, 1973, 2003, 2032, 2060, 2087, 2113, 2138, 2162, 2185, 2207, 2228, 2248, 2267, 2285, 2302, 2318, 2333, 2347, 2360, 2372, 2383, 2393, 2402, 2410, 2417, 2423, 2428, 2432, 2435, 2437]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416]
private theorem hMF_o7 : cFastB 97 97 45 399 97 97 = 2438 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2438 = 49 := by decide +kernel
private theorem hML_o7 : buildCMid 97 97 45 399 (nmin (302 + 1) 97) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2438 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 302 97 97 45 = (620471, 108237448, 38926534) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 222 97 97 45 50 253 0 = 301119 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 222 97 97 45 50 203 301119 = 2407769 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 222 97 97 45 50 153 2407769 = 8362563 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 222 97 97 45 50 103 8362563 = 19892553 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 222 97 97 45 50 53 19892553 = 35104868 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 222 97 97 45 50 3 35104868 = 39889262 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 222 97 97 45 3 0 39889262 = 39891467 := by decide +kernel
private theorem hTR_o7 : triRankFastB 222 302 97 97 45 = 39891467 := by
  apply triRankFastB_of_chunk
  rw [show 302 + 1 = 50 + 253 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 253 = 50 + 203 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 203 = 50 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 153 = 50 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 103 = 50 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 53 = 50 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 468 0 0 = (604110, 6035306) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 440 604110 6035306 = (4277297, 52823470) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 412 4277297 52823470 = (13398609, 197538721) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 384 13398609 197538721 = (28499569, 510081234) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 356 28499569 510081234 = (43387389, 1052293099) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 328 43387389 1052293099 = (56646395, 1846248761) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 300 56646395 1846248761 = (68035549, 2838021907) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 272 68035549 2838021907 = (77513437, 3927609609) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 244 77513437 3927609609 = (85079933, 5007990799) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 216 85079933 5007990799 = (90735037, 5972127525) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 188 90735037 5972127525 = (94480499, 6713355873) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 160 94480499 6713355873 = (96435319, 7152967637) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 132 96435319 7152967637 = (97053027, 7308633234) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 104 97053027 7308633234 = (97088675, 7318581574) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 76 97088675 7318581574 = (97088675, 7318581574) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 48 97088675 7318581574 = (97088675, 7318581574) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 28 20 97088675 7318581574 = (97088675, 7318581574) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 302 97 97 45 399 7 49 cML_o7 rIL_o7 2438 20 0 97088675 7318581574 = (97088675, 7318581574) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 302 97 97 45 399 7 = (97088675, 7318581574) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 97 + 399 = 28 + 468 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 468 = 28 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 440 = 28 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 412 = 28 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 384 = 28 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 356 = 28 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 328 = 28 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 300 = 28 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 272 = 28 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 244 = 28 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 216 = 28 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 188 = 28 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 160 = 28 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 132 = 28 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 104 = 28 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 76 = 28 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 48 = 28 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  exact hPK_o7_17
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 3501 3623 1 ⟨222, 302, 97, 97, 45, 7, 428472⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1917, 1971, 2025, 2079, 2132, 2184, 2235, 2285, 2334, 2382, 2429, 2475, 2520, 2564, 2607, 2649, 2690, 2730, 2769, 2807, 2844, 2880, 2915, 2949, 2982, 3014, 3045, 3075, 3104, 3132, 3159, 3185, 3210, 3234, 3257, 3279, 3300, 3320, 3339, 3357, 3374, 3390, 3405, 3419, 3432, 3444, 3455, 3465, 3474, 3482, 3489, 3495, 3500, 3504, 3507]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495]
private theorem hMF_o8 : cFastB 117 116 53 477 116 117 = 3509 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3509 = 59 := by decide +kernel
private theorem hML_o8 : buildCMid 117 116 53 477 (nmin (360 + 1) 116) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 3509 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 360 117 116 53 = (1061531, 221074146, 80198082) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 265 117 116 53 50 311 0 = 398387 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 265 117 116 53 50 261 398387 = 2962648 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 265 117 116 53 50 211 2962648 = 10136633 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 265 117 116 53 50 161 10136633 = 24324177 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 265 117 116 53 50 111 24324177 = 47037902 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 265 117 116 53 50 61 47037902 = 72679167 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 265 117 116 53 50 11 72679167 = 81324596 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 265 117 116 53 11 0 81324596 = 81398241 := by decide +kernel
private theorem hTR_o8 : triRankFastB 265 360 117 116 53 = 81398241 := by
  apply triRankFastB_of_chunk
  rw [show 360 + 1 = 50 + 311 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 311 = 50 + 261 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 261 = 50 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 211 = 50 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 161 = 50 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 111 = 50 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 61 = 50 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 566 0 0 = (721535, 9371686) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 538 721535 9371686 = (5148167, 78981586) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 510 5148167 78981586 = (16262624, 288233073) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 482 16262624 288233073 = (36480222, 734510521) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 454 36480222 734510521 = (63152822, 1520329678) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 426 63152822 1520329678 = (88161174, 2721475839) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 398 88161174 2721475839 = (110772223, 4351272510) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 370 110772223 4351272510 = (130697159, 6328841104) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 342 130697159 6328841104 = (147871589, 8512878288) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 314 147871589 8512878288 = (162294963, 10749413680) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 286 162294963 10749413680 = (173967281, 12884388144) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 258 173967281 12884388144 = (182888543, 14763742544) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 230 182888543 14763742544 = (189061145, 16234025206) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 202 189061145 16234025206 = (192631460, 17181878214) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 174 192631460 17181878214 = (194124763, 17619577824) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 146 194124763 17619577824 = (194386206, 17703614832) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 118 194386206 17703614832 = (194386308, 17703651105) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 90 194386308 17703651105 = (194386308, 17703651105) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 62 194386308 17703651105 = (194386308, 17703651105) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 34 194386308 17703651105 = (194386308, 17703651105) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 28 6 194386308 17703651105 = (194386308, 17703651105) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 360 117 116 53 477 10 59 cML_o8 rIL_o8 3509 6 0 194386308 17703651105 = (194386308, 17703651105) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 360 117 116 53 477 10 = (194386308, 17703651105) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 117 + 477 = 28 + 566 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 566 = 28 + 538 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 538 = 28 + 510 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 510 = 28 + 482 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 482 = 28 + 454 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 454 = 28 + 426 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 426 = 28 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 398 = 28 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 370 = 28 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 342 = 28 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 314 = 28 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 286 = 28 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 258 = 28 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 230 = 28 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 202 = 28 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 174 = 28 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 146 = 28 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 118 = 28 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 90 = 28 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 62 = 28 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 34 = 28 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  exact hPK_o8_21
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 3501 3623 1 ⟨265, 360, 117, 116, 53, 10, 206279⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1310, 1354, 1397, 1439, 1480, 1520, 1559, 1597, 1634, 1670, 1705, 1739, 1772, 1804, 1835, 1865, 1894, 1922, 1949, 1975, 2000, 2024, 2047, 2069, 2090, 2110, 2129, 2147, 2164, 2180, 2195, 2209, 2222, 2234, 2245, 2255, 2264, 2272, 2279, 2285, 2290, 2294, 2297, 2299]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206, 2253]
private theorem hMF_o9 : cFastB 94 94 45 379 94 94 = 2300 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2300 = 47 := by decide +kernel
private theorem hML_o9 : buildCMid 94 94 45 379 (nmin (285 + 1) 94) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 2300 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 285 94 94 45 = (549700, 90808025, 33444415) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 210 94 94 45 50 236 0 = 336272 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 210 94 94 45 50 186 336272 = 2536247 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 210 94 94 45 50 136 2536247 = 8583664 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 210 94 94 45 50 86 8583664 = 20014420 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 210 94 94 45 50 36 20014420 = 31837950 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 210 94 94 45 36 0 31837950 = 33388065 := by decide +kernel
private theorem hTR_o9 : triRankFastB 210 285 94 94 45 = 33388065 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 50 + 236 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 236 = 50 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 186 = 50 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 136 = 50 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 86 = 50 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  exact hTR_o9_5
private theorem hPK_o9_0 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 433 0 0 = (1585451, 7923711) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 393 1585451 7923711 = (11190991, 94046301) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 353 11190991 94046301 = (30781485, 405696580) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 313 30781485 405696580 = (49263357, 1102854625) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 273 49263357 1102854625 = (64439936, 2209095152) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 233 64439936 2209095152 = (75946376, 3502103632) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 193 75946376 3502103632 = (83772816, 4688907312) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 153 83772816 4688907312 = (87965327, 5484897690) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 113 87965327 5484897690 = (89187857, 5761648373) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 73 89187857 5761648373 = (89225173, 5771419051) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 40 33 89225173 5771419051 = (89225173, 5771419051) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 285 94 94 45 379 1 47 cML_o9 rIL_o9 2300 33 0 89225173 5771419051 = (89225173, 5771419051) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 285 94 94 45 379 1 = (89225173, 5771419051) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 94 + 379 = 40 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 433 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  exact hPK_o9_11
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 3501 3623 1 ⟨210, 285, 94, 94, 45, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 40 31 0 0 = (47510, 491651) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 31 0 47510 491651 = (51623, 623879) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 3501 3623 2 ⟨33, 45, 13, 13, 6, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597]
private theorem hMF_h1 : cFastB 48 48 23 199 48 48 = 624 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 23 199 (nmin (151 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 624 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 151 48 48 23 = (79872, 6956300, 2476056) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 111 48 48 23 80 72 0 = 648656 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 111 48 48 23 72 0 648656 = 2583267 := by decide +kernel
private theorem hTR_h1 : triRankFastB 111 151 48 48 23 = 2583267 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 151 48 48 23 199 13 24 cML_h1 rIL_h1 624 40 207 0 0 = (716751, 12204729) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 151 48 48 23 199 13 24 cML_h1 rIL_h1 624 40 167 716751 12204729 = (3063870, 83107443) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 151 48 48 23 199 13 24 cML_h1 rIL_h1 624 40 127 3063870 83107443 = (4525790, 181780603) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 151 48 48 23 199 13 24 cML_h1 rIL_h1 624 40 87 4525790 181780603 = (5003741, 231433824) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 151 48 48 23 199 13 24 cML_h1 rIL_h1 624 40 47 5003741 231433824 = (5009881, 232274768) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 151 48 48 23 199 13 24 cML_h1 rIL_h1 624 40 7 5009881 232274768 = (5009881, 232274768) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 151 48 48 23 199 13 24 cML_h1 rIL_h1 624 7 0 5009881 232274768 = (5009881, 232274768) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 151 48 48 23 199 13 = (5009881, 232274768) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 3501 3623 2 ⟨111, 151, 48, 48, 23, 13, 153⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
