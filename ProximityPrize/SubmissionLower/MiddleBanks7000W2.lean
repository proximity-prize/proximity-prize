import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172]
private theorem hMF_o4 : cFastB 67 67 31 277 67 67 = 1184 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 31 277 (nmin (210 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1184 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 210 67 67 31 = (210160, 25469024, 9093488) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 154 67 67 31 80 131 0 = 853855 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 154 67 67 31 80 51 853855 = 6846591 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 154 67 67 31 51 0 6846591 = 9371355 := by decide +kernel
private theorem hTR_o4 : triRankFastB 154 210 67 67 31 = 9371355 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 304 0 0 = (1127301, 7899960) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 264 1127301 7899960 = (7254823, 80389901) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 224 7254823 80389901 = (14109570, 300522698) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 184 14109570 300522698 = (19169864, 650631654) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 144 19169864 650631654 = (22335824, 993531174) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 104 22335824 993531174 = (23650039, 1184811992) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 64 23650039 1184811992 = (23780559, 1208071499) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 40 24 23780559 1208071499 = (23780559, 1208071499) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 210 67 67 31 277 3 34 cML_o4 rIL_o4 1184 24 0 23780559 1208071499 = (23780559, 1208071499) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 210 67 67 31 277 3 = (23780559, 1208071499) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 277 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1461 2040 1 ⟨154, 210, 67, 67, 31, 3, 114607⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1160, 1201, 1241, 1280, 1318, 1355, 1391, 1426, 1460, 1493, 1525, 1556, 1586, 1615, 1643, 1670, 1696, 1721, 1745, 1768, 1790, 1811, 1831, 1850, 1868, 1885, 1901, 1916, 1930, 1943, 1955, 1966, 1976, 1985, 1993, 2000, 2006, 2011, 2015, 2018, 2020]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995]
private theorem hMF_o6 : cFastB 88 88 42 364 88 88 = 2021 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2021 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 42 364 (nmin (276 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 4 2021 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 276 88 88 42 = (470893, 75001331, 26839095) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 203 88 88 42 80 197 0 = 1102583 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 203 88 88 42 80 117 1102583 = 9263473 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 203 88 88 42 80 37 9263473 = 26143118 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 203 88 88 42 37 0 26143118 = 27751582 := by decide +kernel
private theorem hTR_o6 : triRankFastB 203 276 88 88 42 = 27751582 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 412 0 0 = (1514051, 12110796) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 372 1514051 12110796 = (10649791, 121504206) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 332 10649791 121504206 = (27481621, 479324410) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 292 27481621 479324410 = (42273221, 1208801306) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 252 42273221 1208801306 = (53928326, 2229963108) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 212 53928326 2229963108 = (62349866, 3300759068) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 172 62349866 3300759068 = (67538057, 4162552867) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 132 67538057 4162552867 = (69674927, 4597352160) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 92 69674927 4597352160 = (69934177, 4659010558) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 52 69934177 4659010558 = (69934177, 4659010558) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 40 12 69934177 4659010558 = (69934177, 4659010558) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 276 88 88 42 364 4 44 cML_o6 rIL_o6 2021 12 0 69934177 4659010558 = (69934177, 4659010558) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 276 88 88 42 364 4 = (69934177, 4659010558) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 364 = 40 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 412 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1461 2040 1 ⟨203, 276, 88, 88, 42, 4, 938⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701]
private theorem hMF_o7 : cFastB 81 81 37 331 81 81 = 1710 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 81 81 37 331 (nmin (250 + 1) 81) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 6 1710 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 250 81 81 37 = (359955, 52036440, 18819538) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 184 81 81 37 80 171 0 = 1067219 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 184 81 81 37 80 91 1067219 = 8699114 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 184 81 81 37 80 11 8699114 = 19150315 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 184 81 81 37 11 0 19150315 = 19200794 := by decide +kernel
private theorem hTR_o7 : triRankFastB 184 250 81 81 37 = 19200794 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 372 0 0 = (1347451, 13477406) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 332 1347451 13477406 = (9384236, 126008136) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 292 9384236 126008136 = (21893637, 468627183) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 252 21893637 468627183 = (32059645, 1087770469) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 212 32059645 1087770469 = (39502805, 1834101289) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 172 39502805 1834101289 = (44209965, 2490516909) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 132 44209965 2490516909 = (46254636, 2852643011) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 92 46254636 2852643011 = (46529025, 2910624008) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 52 46529025 2910624008 = (46529025, 2910624008) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 40 12 46529025 2910624008 = (46529025, 2910624008) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 250 81 81 37 331 6 41 cML_o7 rIL_o7 1710 12 0 46529025 2910624008 = (46529025, 2910624008) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 250 81 81 37 331 6 = (46529025, 2910624008) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 81 + 331 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1461 2040 1 ⟨184, 250, 81, 81, 37, 6, 7251⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285]
private theorem hMF_o8 : cFastB 94 94 43 388 94 94 = 2288 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 94 94 43 388 (nmin (294 + 1) 94) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 2288 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 294 94 94 43 = (567424, 96303636, 34465112) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 216 94 94 43 50 245 0 = 283484 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 216 94 94 43 50 195 283484 = 2303334 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 216 94 94 43 50 145 2303334 = 8036227 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 216 94 94 43 50 95 8036227 = 19080777 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 216 94 94 43 50 45 19080777 = 32535152 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 216 94 94 43 45 0 32535152 = 35502325 := by decide +kernel
private theorem hTR_o8 : triRankFastB 216 294 94 94 43 = 35502325 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 50 + 245 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 245 = 50 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 195 = 50 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 145 = 50 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 95 = 50 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  exact hTR_o8_5
private theorem hPK_o8_0 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 442 0 0 = (1585451, 22192770) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 402 1585451 22192770 = (11190991, 194765220) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 362 11190991 194765220 = (30543743, 710418515) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 322 30543743 710418515 = (48082740, 1689437498) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 282 48082740 1689437498 = (62043339, 3009326224) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 242 62043339 3009326224 = (72343139, 4391752424) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 202 72343139 4391752424 = (78982139, 5543852224) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 162 78982139 5543852224 = (82047765, 6192870837) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 122 82047765 6192870837 = (82596395, 6328720090) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 82 82596395 6328720090 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 42 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 2 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 2 0 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 294 94 94 43 388 10 = (82596453, 6328736932) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 94 + 388 = 40 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 442 = 40 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 402 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1461 2040 1 ⟨216, 294, 94, 94, 43, 10, 15004⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323]
private theorem hMF_o9 : cFastB 72 72 33 298 72 72 = 1360 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 72 33 298 (nmin (226 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 2 1360 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 226 72 72 33 = (259760, 33872500, 12075185) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 166 72 72 33 80 147 0 = 912296 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 166 72 72 33 80 67 912296 = 7502900 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 166 72 72 33 67 0 7502900 = 12510790 := by decide +kernel
private theorem hTR_o9 : triRankFastB 166 226 72 72 33 = 12510790 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 330 0 0 = (1228451, 7376822) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 290 1228451 7376822 = (8286226, 79990042) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 250 8286226 79990042 = (17212941, 317101008) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 210 17212941 317101008 = (24207608, 744917511) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 170 24207608 744917511 = (29029448, 1229532871) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 130 29029448 1229532871 = (31678019, 1597681601) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 90 31678019 1597681601 = (32418729, 1727094111) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 50 32418729 1727094111 = (32431616, 1729783483) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 40 10 32431616 1729783483 = (32431616, 1729783483) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 226 72 72 33 298 2 36 cML_o9 rIL_o9 1360 10 0 32431616 1729783483 = (32431616, 1729783483) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 226 72 72 33 298 2 = (32431616, 1729783483) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1461 2040 1 ⟨166, 226, 72, 72, 33, 2, 1168⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 29 29 13 120 29 29 = 238 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 29 29 13 120 (nmin (91 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 238 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 91 29 29 13 = (18445, 968184, 342503) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 67 29 29 13 80 12 0 = 341334 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 67 29 29 13 12 0 341334 = 362719 := by decide +kernel
private theorem hTR_h0 : triRankFastB 67 91 29 29 13 = 362719 := by
  apply triRankFastB_of_chunk
  rw [show 91 + 1 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 91 29 29 13 120 1 15 cML_h0 rIL_h0 238 40 109 0 0 = (365709, 2158696) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 91 29 29 13 120 1 15 cML_h0 rIL_h0 238 40 69 365709 2158696 = (820624, 14419040) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 91 29 29 13 120 1 15 cML_h0 rIL_h0 238 40 29 820624 14419040 = (919429, 20313665) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 91 29 29 13 120 1 15 cML_h0 rIL_h0 238 29 0 919429 20313665 = (919429, 20313665) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 91 29 29 13 120 1 = (919429, 20313665) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 29 + 120 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1461 2040 2 ⟨67, 91, 29, 29, 13, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917]
private theorem hMF_zI : cFastB 60 60 27 252 60 60 = 952 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_zI : buildCMid 60 60 27 252 (nmin (192 + 1) 60) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 13 952 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 40 272 0 0 = (960701, 16345278) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 40 232 960701 16345278 = (5509572, 128413297) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 40 192 5509572 128413297 = (9530606, 355084752) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 40 152 9530606 355084752 = (12028766, 594223232) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 40 112 12028766 594223232 = (13015755, 725809073) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 40 72 13015755 725809073 = (13072900, 735317295) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 40 32 13072900 735317295 = (13072900, 735317295) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 192 60 60 27 252 13 30 cML_zI rIL_zI 952 32 0 13072900 735317295 = (13072900, 735317295) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 192 60 60 27 252 13 = (13072900, 735317295) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 60 + 252 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  exact hPK_zI_7
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_vI : cFastB 60 60 27 252 60 60 = 952 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_vI : buildCMid 60 60 27 252 (nmin (192 + 1) 60) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 47 952 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 192 60 60 27 = (155176, 17147662, 6000806) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 141 60 60 27 80 113 0 = 749546 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 141 60 60 27 80 33 749546 = 5613008 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 141 60 60 27 33 0 5613008 = 6374923 := by decide +kernel
private theorem hTR_vI : triRankFastB 141 192 60 60 27 = 6374923 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 40 272 0 0 = (758401, 38697286) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 40 232 758401 38697286 = (4171099, 241868108) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 40 192 4171099 241868108 = (6789059, 485264708) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 40 152 6789059 485264708 = (7886983, 629329032) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 40 112 7886983 629329032 = (7953788, 640357757) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 40 72 7953788 640357757 = (7953788, 640357757) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 40 32 7953788 640357757 = (7953788, 640357757) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 192 60 60 27 252 47 30 cML_vI rIL_vI 952 32 0 7953788 640357757 = (7953788, 640357757) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 192 60 60 27 252 47 = (7953788, 640357757) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 60 + 252 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  exact hPK_vI_7

theorem win2_skewI :
    skewCheck win2.lo win2.hi 25000 win2.mI win2.skI = true := by
  change skewCheck 1461 2040 25000 13 ⟨141, 192, 60, 60, 27, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 298, 319, 339, 358, 376, 393, 409, 424, 438, 451, 463, 474, 484, 493, 501, 508, 514, 519, 523, 526, 528]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501]
private theorem hMF_zT : cFastB 44 44 22 186 44 44 = 529 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 529 = 23 := by decide +kernel
private theorem hML_zT : buildCMid 44 44 22 186 (nmin (142 + 1) 44) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 22 529 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 142 44 44 22 186 22 23 cML_zT rIL_zT 529 40 190 0 0 = (609651, 15873786) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 142 44 44 22 186 22 23 cML_zT rIL_zT 529 40 150 609651 15873786 = (2231473, 84506536) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 142 44 44 22 186 22 23 cML_zT rIL_zT 529 40 110 2231473 84506536 = (3029653, 148667915) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 142 44 44 22 186 22 23 cML_zT rIL_zT 529 40 70 3029653 148667915 = (3123144, 159203850) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 142 44 44 22 186 22 23 cML_zT rIL_zT 529 40 30 3123144 159203850 = (3123144, 159203850) := by decide +kernel
private theorem hPK_zT_5 : pluckerChunk 142 44 44 22 186 22 23 cML_zT rIL_zT 529 30 0 3123144 159203850 = (3123144, 159203850) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 142 44 44 22 186 22 = (3123144, 159203850) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 44 + 186 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_4]
  exact hPK_zT_5
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 298, 319, 339, 358, 376, 393, 409, 424, 438, 451, 463, 474, 484, 493, 501, 508, 514, 519, 523, 526, 528]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem hMF_vT : cFastB 44 44 22 186 44 44 = 529 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 529 = 23 := by decide +kernel
private theorem hML_vT : buildCMid 44 44 22 186 (nmin (142 + 1) 44) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 13 529 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 142 44 44 22 = (64009, 5225462, 1820841) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 104 44 44 22 80 63 0 = 571806 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 104 44 44 22 63 0 571806 = 1939804 := by decide +kernel
private theorem hTR_vT : triRankFastB 104 142 44 44 22 = 1939804 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 142 44 44 22 186 13 23 cML_vT rIL_vT 529 40 190 0 0 = (663201, 11295828) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 142 44 44 22 186 13 23 cML_vT rIL_vT 529 40 150 663201 11295828 = (2488908, 71069683) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 142 44 44 22 186 13 23 cML_vT rIL_vT 529 40 110 2488908 71069683 = (3497168, 142594203) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 142 44 44 22 186 13 23 cML_vT rIL_vT 529 40 70 3497168 142594203 = (3712862, 165222344) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 142 44 44 22 186 13 23 cML_vT rIL_vT 529 40 30 3712862 165222344 = (3712862, 165222344) := by decide +kernel
private theorem hPK_vT_5 : pluckerChunk 142 44 44 22 186 13 23 cML_vT rIL_vT 529 30 0 3712862 165222344 = (3712862, 165222344) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 142 44 44 22 186 13 = (3712862, 165222344) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 44 + 186 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_4]
  exact hPK_vT_5

theorem win2_skewT :
    skewCheck win2.lo win2.hi 25000 win2.mT win2.skT = true := by
  change skewCheck 1461 2040 25000 22 ⟨104, 142, 44, 44, 22, 13, 153⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem hMF_zU : cFastB 50 50 19 215 50 50 = 640 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_zU : buildCMid 50 50 19 215 (nmin (165 + 1) 50) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 19 640 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 165 50 50 19 215 19 25 cML_zU rIL_zU 640 40 225 0 0 = (764351, 17598747) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 165 50 50 19 215 19 25 cML_zU rIL_zU 640 40 185 764351 17598747 = (3327076, 110527587) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 165 50 50 19 215 19 25 cML_zU rIL_zU 640 40 145 3327076 110527587 = (5010476, 234627787) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 165 50 50 19 215 19 25 cML_zU rIL_zU 640 40 105 5010476 234627787 = (5672277, 308350848) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 165 50 50 19 215 19 25 cML_zU rIL_zU 640 40 65 5672277 308350848 = (5697046, 311928451) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 165 50 50 19 215 19 25 cML_zU rIL_zU 640 40 25 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 165 50 50 19 215 19 25 cML_zU rIL_zU 640 25 0 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 165 50 50 19 215 19 = (5697046, 311928451) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  exact hPK_zU_6
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610]
private theorem hMF_vU : cFastB 50 50 19 215 50 50 = 640 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_vU : buildCMid 50 50 19 215 (nmin (165 + 1) 50) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 22 640 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 165 50 50 19 = (90240, 8534880, 2849910) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 121 50 50 19 80 86 0 = 583096 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 121 50 50 19 80 6 583096 = 3192095 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 121 50 50 19 6 0 3192095 = 3198661 := by decide +kernel
private theorem hTR_vU : triRankFastB 121 165 50 50 19 = 3198661 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 165 50 50 19 215 22 25 cML_vU rIL_vU 640 40 225 0 0 = (746501, 19428183) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 165 50 50 19 215 22 25 cML_vU rIL_vU 640 40 185 746501 19428183 = (3232320, 117307882) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 165 50 50 19 215 22 25 cML_vU rIL_vU 640 40 145 3232320 117307882 = (4833760, 240408722) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 165 50 50 19 215 22 25 cML_vU rIL_vU 640 40 105 4833760 240408722 = (5416420, 306939336) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 165 50 50 19 215 22 25 cML_vU rIL_vU 640 40 65 5416420 306939336 = (5428887, 308782448) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 165 50 50 19 215 22 25 cML_vU rIL_vU 640 40 25 5428887 308782448 = (5428887, 308782448) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 165 50 50 19 215 22 25 cML_vU rIL_vU 640 25 0 5428887 308782448 = (5428887, 308782448) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 165 50 50 19 215 22 = (5428887, 308782448) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  exact hPK_vU_6

theorem win2_skewU :
    skewCheck win2.lo win2.hi 25000 win2.mU win2.skU = true := by
  change skewCheck 1461 2040 25000 19 ⟨121, 165, 50, 50, 19, 22, 160⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
