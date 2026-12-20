import ProximityPrize.SubmissionLower.FractionalDimensions7040W16
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704002 : WindowCert :=
  { lo := 501, hi := 650
    ones := ![
    ⟨196,266,86,86,40,13,29206⟩,
    ⟨196,266,86,86,40,13,29206⟩,
    ⟨196,266,86,86,40,13,29206⟩,
    ⟨196,266,86,86,40,13,29206⟩,
    ⟨196,266,86,86,40,13,29206⟩,
    ⟨196,266,86,86,40,13,29206⟩,
    ⟨173,235,77,76,35,5,17339⟩,
    ⟨173,235,77,76,35,5,17339⟩,
    ⟨215,292,95,95,43,21,35270⟩,
    ⟨210,285,93,93,43,18,5799⟩]
    h0 := ⟨123,167,54,54,25,3,135⟩
    h1 := ⟨123,167,54,54,25,3,135⟩
    mI := 0
    skI := ⟨122,196,62,62,29,300,10⟩
    mT := 0
    skT := ⟨122,202,69,69,32,300,10⟩
    mU := 0
    skU := ⟨122,202,69,69,32,300,10⟩
  }

private theorem stats_r0 : triStatsFast 266 86 86 40 = (431648, 66377442, 23997956) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 196 86 86 40 70 197 0 = 758718 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 196 86 86 40 70 127 758718 = 6203750 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 196 86 86 40 70 57 6203750 = 19708011 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 196 86 86 40 57 0 19708011 = 24565802 := by decide +kernel
private theorem rank_r0 : triRankFastB 196 266 86 86 40 = 24565802 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 70 + 197 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 197 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797, 1843, 1889]
private theorem cMF_ug_r0 : cFastB 86 86 40 352 86 86 = 1927 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 86 86 40 352 (nmin (266 + 1) 86) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 13 1927 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 412 0 0 = (418194, 6618072) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 386 418194 6618072 = (2932758, 52842165) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 360 2932758 52842165 = (9127729, 184799181) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 334 9127729 184799181 = (18713809, 450739241) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 308 18713809 450739241 = (27547422, 871294060) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 282 27547422 871294060 = (35123375, 1420819733) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 256 35123375 1420819733 = (41397006, 2038608268) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 230 41397006 2038608268 = (46367985, 2656962615) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 204 46367985 2656962615 = (50036312, 3208144870) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 178 50036312 3208144870 = (52402137, 3624444837) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 152 52402137 3624444837 = (53533145, 3852256706) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 126 53533145 3852256706 = (53804351, 3913785529) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 100 53804351 3913785529 = (53807967, 3914702388) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 74 53807967 3914702388 = (53807967, 3914702388) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 48 53807967 3914702388 = (53807967, 3914702388) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 26 22 53807967 3914702388 = (53807967, 3914702388) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 266 86 86 40 352 13 43 cML_ug_r0 rIL_ug_r0 1927 22 0 53807967 3914702388 = (53807967, 3914702388) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 266 86 86 40 352 13 = (53807967, 3914702388) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 86 + 352 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 501 650 1 ⟨196,266,86,86,40,13,29206⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 235 77 76 35 = (305571, 41581050, 15168615) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 173 77 76 35 70 166 0 = 700978 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 173 77 76 35 70 96 700978 = 5648287 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 173 77 76 35 70 26 5648287 = 14801347 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 173 77 76 35 26 0 14801347 = 15306670 := by decide +kernel
private theorem rank_r6 : triRankFastB 173 235 77 76 35 = 15306670 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 70 + 166 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 166 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  exact rank_r6_3
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem cMF_ug_r6 : cFastB 77 76 35 312 76 77 = 1547 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 1547 = 39 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 77 76 35 312 (nmin (235 + 1) 76) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 5 1547 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 363 0 0 = (378427, 2961790) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 337 378427 2961790 = (2639439, 26455812) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 311 2639439 26455812 = (8158052, 100092739) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 285 8158052 100092739 = (15212148, 257207122) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 259 15212148 257207122 = (21462832, 518463338) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 233 21462832 518463338 = (26710860, 867192273) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 207 26710860 867192273 = (30913539, 1255038771) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 181 30913539 1255038771 = (34070446, 1627668509) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 155 34070446 1627668509 = (36181597, 1930703871) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 129 36181597 1930703871 = (37282619, 2116221427) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 103 37282619 2116221427 = (37610466, 2179530029) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 77 37610466 2179530029 = (37623821, 2182434350) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 51 37623821 2182434350 = (37623821, 2182434350) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 26 25 37623821 2182434350 = (37623821, 2182434350) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 235 77 76 35 312 5 39 cML_ug_r6 rIL_ug_r6 1547 25 0 37623821 2182434350 = (37623821, 2182434350) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 235 77 76 35 312 5 = (37623821, 2182434350) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 77 + 312 = 26 + 363 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 363 = 26 + 337 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 337 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  exact ug_r6_14
private theorem r6 : rowCheck 501 650 1 ⟨173,235,77,76,35,5,17339⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r8 : triStatsFast 292 95 95 43 = (572506, 96722032, 35097546) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 215 95 95 43 70 223 0 = 841983 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 215 95 95 43 70 153 841983 = 6816189 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 215 95 95 43 70 83 6816189 = 22704611 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 215 95 95 43 70 13 22704611 = 35557386 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 215 95 95 43 13 0 35557386 = 35651116 := by decide +kernel
private theorem rank_r8 : triRankFastB 215 292 95 95 43 = 35651116 := by
  apply triRankFastB_of_chunk
  rw [show 292 + 1 = 70 + 223 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 223 = 70 + 153 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 153 = 70 + 83 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 83 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  exact rank_r8_4
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1429, 1471, 1512, 1552, 1591, 1629, 1666, 1702, 1737, 1771, 1804, 1836, 1867, 1897, 1926, 1954, 1981, 2007, 2032, 2056, 2079, 2101, 2122, 2142, 2161, 2179, 2196, 2212, 2227, 2241, 2254, 2266, 2277, 2287, 2296, 2304, 2311, 2317, 2322, 2326, 2329, 2331]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947, 988, 1029, 1071, 1113, 1156, 1199, 1243, 1287, 1332, 1377, 1423, 1469, 1516, 1563, 1611, 1659, 1708, 1757, 1807, 1857, 1908, 1959, 2011, 2063, 2116, 2169, 2223, 2277]
private theorem cMF_ug_r8 : cFastB 95 95 43 387 95 95 = 2332 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 2332 = 48 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 95 95 43 387 (nmin (292 + 1) 95) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 21 2332 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 456 0 0 = (449316, 10704756) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 430 449316 10704756 = (3162312, 82265667) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 404 3162312 82265667 = (9881209, 279018371) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 378 9881209 279018371 = (21482792, 666636224) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 352 21482792 666636224 = (33282284, 1268741491) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 326 33282284 1268741491 = (43557769, 2050169050) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 300 43557769 2050169050 = (52257317, 2937877872) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 274 52257317 2937877872 = (59380433, 3849961902) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 248 59380433 3849961902 = (64927117, 4704446676) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 222 64927117 4704446676 = (68897369, 5419357730) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 196 68897369 5419357730 = (71294353, 5913371012) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 170 71294353 5913371012 = (72279202, 6142220192) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 144 72279202 6142220192 = (72430613, 6181371708) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 118 72430613 6181371708 = (72430613, 6181371708) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 92 72430613 6181371708 = (72430613, 6181371708) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 66 72430613 6181371708 = (72430613, 6181371708) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 40 72430613 6181371708 = (72430613, 6181371708) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 26 14 72430613 6181371708 = (72430613, 6181371708) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 292 95 95 43 387 21 48 cML_ug_r8 rIL_ug_r8 2332 14 0 72430613 6181371708 = (72430613, 6181371708) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 292 95 95 43 387 21 = (72430613, 6181371708) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 95 + 387 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  exact ug_r8_18
private theorem r8 : rowCheck 501 650 1 ⟨215,292,95,95,43,21,35270⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 285 93 93 43 = (537438, 88656326, 32299234) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 210 93 93 43 70 216 0 = 840558 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 210 93 93 43 70 146 840558 = 6761211 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 210 93 93 43 70 76 6761211 = 22276636 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 210 93 93 43 70 6 22276636 = 32695130 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 210 93 93 43 6 0 32695130 = 32706680 := by decide +kernel
private theorem rank_r9 : triRankFastB 210 285 93 93 43 = 32706680 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 70 + 216 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 216 = 70 + 146 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 146 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  exact rank_r9_4
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238, 2241, 2243]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087, 1127, 1168, 1209, 1251, 1293, 1336, 1379, 1423, 1467, 1512, 1557, 1603, 1649, 1696, 1743, 1791, 1839, 1888, 1937, 1987, 2037, 2088, 2139, 2191, 2243]
private theorem cMF_ug_r9 : cFastB 93 93 43 378 93 93 = 2244 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 2244 = 47 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 93 93 43 378 (nmin (285 + 1) 93) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 18 2244 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 445 0 0 = (442400, 9212860) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 419 442400 9212860 = (3111300, 71607003) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 393 3111300 71607003 = (9713769, 245166540) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 367 9713769 245166540 = (20926038, 590237052) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 341 20926038 590237052 = (32062706, 1132614431) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 315 32062706 1132614431 = (41745044, 1844022171) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 289 41745044 1844022171 = (49911436, 2656079157) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 263 49911436 2656079157 = (56560884, 3490039895) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 237 56560884 3490039895 = (61693388, 4267023297) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 211 61693388 4267023297 = (65308948, 4908148275) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 185 65308948 4908148275 = (67415709, 5336220476) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 159 67415709 5336220476 = (68225050, 5521729046) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 133 68225050 5521729046 = (68325734, 5547398412) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 107 68325734 5547398412 = (68325734, 5547398412) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 81 68325734 5547398412 = (68325734, 5547398412) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 55 68325734 5547398412 = (68325734, 5547398412) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 29 68325734 5547398412 = (68325734, 5547398412) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 26 3 68325734 5547398412 = (68325734, 5547398412) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 285 93 93 43 378 18 47 cML_ug_r9 rIL_ug_r9 2244 3 0 68325734 5547398412 = (68325734, 5547398412) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 285 93 93 43 378 18 = (68325734, 5547398412) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 93 + 378 = 26 + 445 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 445 = 26 + 419 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 419 = 26 + 393 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 393 = 26 + 367 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 367 = 26 + 341 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 341 = 26 + 315 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 315 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  exact ug_r9_18
private theorem r9 : rowCheck 501 650 1 ⟨210,285,93,93,43,18,5799⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 167 54 54 25 = (109980, 10616905, 3829475) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 123 54 54 25 70 98 0 = 495682 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 123 54 54 25 70 28 495682 = 3520169 := by decide +kernel
private theorem rank_r10_2 : triRankChunk 123 54 54 25 28 0 3520169 = 3936949 := by decide +kernel
private theorem rank_r10 : triRankFastB 123 167 54 54 25 = 3936949 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 70 + 98 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  rw [show 98 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, rank_r10_1]
  exact rank_r10_2
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766]
private theorem cMF_ug_r10 : cFastB 54 54 25 221 54 54 = 780 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 54 54 25 221 (nmin (167 + 1) 54) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 3 780 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 249 0 0 = (264313, 1541504) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 223 264313 1541504 = (1797741, 14468892) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 197 1797741 14468892 = (4324938, 54762491) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 171 4324938 54762491 = (6436064, 131435474) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 145 6436064 131435474 = (8026224, 229556094) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 119 8026224 229556094 = (9089104, 322309274) := by decide +kernel
private theorem ug_r10_6 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 93 9089104 322309274 = (9629445, 382875103) := by decide +kernel
private theorem ug_r10_7 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 67 9629445 382875103 = (9755350, 399911364) := by decide +kernel
private theorem ug_r10_8 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 41 9755350 399911364 = (9756109, 400032248) := by decide +kernel
private theorem ug_r10_9 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 26 15 9756109 400032248 = (9756109, 400032248) := by decide +kernel
private theorem ug_r10_10 : pluckerChunk 167 54 54 25 221 3 27 cML_ug_r10 rIL_ug_r10 780 15 0 9756109 400032248 = (9756109, 400032248) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 167 54 54 25 221 3 = (9756109, 400032248) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 54 + 221 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_9]
  exact ug_r10_10
private theorem r10 : rowCheck 501 650 2 ⟨123,167,54,54,25,3,135⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w2_stage0 : triStatsFast 196 62 62 29 = (169320, 19130525, 6783300) := by decide +kernel
private theorem rank_w2_stage0_0 : triRankChunk 144 62 62 29 70 127 0 = 526446 := by decide +kernel
private theorem rank_w2_stage0_1 : triRankChunk 144 62 62 29 70 57 526446 = 4335904 := by decide +kernel
private theorem rank_w2_stage0_2 : triRankChunk 144 62 62 29 57 0 4335904 = 7091469 := by decide +kernel
private theorem rank_w2_stage0 : triRankFastB 144 196 62 62 29 = 7091469 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, rank_w2_stage0_0]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, rank_w2_stage0_1]
  exact rank_w2_stage0_2
private def cML_ug_w2_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_ug_w2_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008]
private theorem cMF_ug_w2_stage0 : cFastB 62 62 29 258 62 62 = 1020 := by decide +kernel
private theorem root_ug_w2_stage0 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem cm_ug_w2_stage0 : buildCMid 62 62 29 258 (nmin (196 + 1) 62) 0 = cML_ug_w2_stage0 := by decide +kernel
private theorem rl_ug_w2_stage0 : buildRInf 18 1020 200 1 = rIL_ug_w2_stage0 := by decide +kernel
private theorem ug_w2_stage0_0 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 294 0 0 = (288519, 6010017) := by decide +kernel
private theorem ug_w2_stage0_1 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 268 288519 6010017 = (1976283, 45536055) := by decide +kernel
private theorem ug_w2_stage0_2 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 242 1976283 45536055 = (5385392, 147862716) := by decide +kernel
private theorem ug_w2_stage0_3 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 216 5385392 147862716 = (8381076, 306213380) := by decide +kernel
private theorem ug_w2_stage0_4 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 190 8381076 306213380 = (10687354, 487946672) := by decide +kernel
private theorem ug_w2_stage0_5 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 164 10687354 487946672 = (12304112, 657218580) := by decide +kernel
private theorem ug_w2_stage0_6 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 138 12304112 657218580 = (13231366, 778175576) := by decide +kernel
private theorem ug_w2_stage0_7 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 112 13231366 778175576 = (13518978, 822924675) := by decide +kernel
private theorem ug_w2_stage0_8 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 86 13518978 822924675 = (13528055, 824560394) := by decide +kernel
private theorem ug_w2_stage0_9 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 60 13528055 824560394 = (13528055, 824560394) := by decide +kernel
private theorem ug_w2_stage0_10 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 34 13528055 824560394 = (13528055, 824560394) := by decide +kernel
private theorem ug_w2_stage0_11 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 26 8 13528055 824560394 = (13528055, 824560394) := by decide +kernel
private theorem ug_w2_stage0_12 : pluckerChunk 196 62 62 29 258 18 31 cML_ug_w2_stage0 rIL_ug_w2_stage0 1020 8 0 13528055 824560394 = (13528055, 824560394) := by decide +kernel
private theorem ug_w2_stage0 : pluckerUGFast 196 62 62 29 258 18 = (13528055, 824560394) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_stage0 root_ug_w2_stage0 cm_ug_w2_stage0 rl_ug_w2_stage0
  rw [show 62 + 258 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_0]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_1]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_2]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_3]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_4]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_5]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_6]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_7]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_8]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_9]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_10]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_stage0_11]
  exact ug_w2_stage0_12
private def cML_other_w2_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_other_w2_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913, 962, 1012]
private theorem cMF_other_w2_stage0 : cFastB 62 62 29 258 62 62 = 1020 := by decide +kernel
private theorem root_other_w2_stage0 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem cm_other_w2_stage0 : buildCMid 62 62 29 258 (nmin (196 + 1) 62) 0 = cML_other_w2_stage0 := by decide +kernel
private theorem rl_other_w2_stage0 : buildRInf 31 1020 200 1 = rIL_other_w2_stage0 := by decide +kernel
private theorem other_w2_stage0_0 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 294 0 0 = (266042, 9000732) := by decide +kernel
private theorem other_w2_stage0_1 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 268 266042 9000732 = (1810494, 65264361) := by decide +kernel
private theorem other_w2_stage0_2 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 242 1810494 65264361 = (4882334, 199080723) := by decide +kernel
private theorem other_w2_stage0_3 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 216 4882334 199080723 = (7497388, 375082757) := by decide +kernel
private theorem other_w2_stage0_4 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 190 7497388 375082757 = (9422922, 554679759) := by decide +kernel
private theorem other_w2_stage0_5 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 164 9422922 554679759 = (10658936, 702016689) := by decide +kernel
private theorem other_w2_stage0_6 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 138 10658936 702016689 = (11210650, 781988967) := by decide +kernel
private theorem other_w2_stage0_7 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 112 11210650 781988967 = (11273710, 792675354) := by decide +kernel
private theorem other_w2_stage0_8 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 86 11273710 792675354 = (11273710, 792675354) := by decide +kernel
private theorem other_w2_stage0_9 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 60 11273710 792675354 = (11273710, 792675354) := by decide +kernel
private theorem other_w2_stage0_10 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 34 11273710 792675354 = (11273710, 792675354) := by decide +kernel
private theorem other_w2_stage0_11 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 26 8 11273710 792675354 = (11273710, 792675354) := by decide +kernel
private theorem other_w2_stage0_12 : pluckerChunk 196 62 62 29 258 31 31 cML_other_w2_stage0 rIL_other_w2_stage0 1020 8 0 11273710 792675354 = (11273710, 792675354) := by decide +kernel
private theorem other_w2_stage0 : pluckerUGFast 196 62 62 29 258 31 = (11273710, 792675354) := by
  apply pluckerUGFast_of_chunk cMF_other_w2_stage0 root_other_w2_stage0 cm_other_w2_stage0 rl_other_w2_stage0
  rw [show 62 + 258 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_0]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_1]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_2]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_3]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_4]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_5]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_6]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_7]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_8]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_9]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_10]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, other_w2_stage0_11]
  exact other_w2_stage0_12
theorem w2_stage0 : skewCheck 501 650 25000 31 ⟨144,196,62,62,29,18,206⟩ = true :=
  skewCheck_of_vals stats_w2_stage0 rank_w2_stage0 other_w2_stage0 ug_w2_stage0 (by decide +kernel)

theorem w2_window_dimensions : windowCheck win704002 = true :=
  windowCheck_of_rows (W := win704002) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r6 r8 r9 r10 r10

#print axioms w2_window_dimensions

end Koala7000.MiddleBanks
