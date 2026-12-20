import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell3 : WindowCert :=
  { lo := 651, hi := 875
    ones := ![
    ⟨195, 265, 86, 86, 40, 10, 40477⟩,
    ⟨195, 265, 86, 86, 40, 10, 40477⟩,
    ⟨195, 265, 86, 86, 40, 10, 40477⟩,
    ⟨195, 265, 86, 86, 40, 10, 40477⟩,
    ⟨195, 265, 86, 86, 40, 10, 40477⟩,
    ⟨195, 265, 86, 86, 40, 10, 40477⟩,
    ⟨175, 238, 77, 77, 35, 5, 48127⟩,
    ⟨212, 288, 93, 93, 42, 14, 12595⟩,
    ⟨235, 320, 104, 104, 48, 22, 68572⟩,
    ⟨224, 305, 98, 98, 45, 17, 6124⟩]
    h0 := ⟨107, 145, 47, 47, 22, 3, 144⟩
    h1 := ⟨107, 145, 47, 47, 22, 3, 144⟩
    mI := 0
    skI := ⟨107, 202, 69, 69, 32, 300, 7⟩
    mT := 0
    skT := ⟨107, 202, 69, 69, 32, 300, 7⟩
    mU := 0
    skU := ⟨107, 202, 69, 69, 32, 300, 7⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905]
private theorem hMF_o4 : cFastB 86 86 40 351 86 86 = 1927 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o4 : buildCMid 86 86 40 351 (nmin (265 + 1) 86) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 10 1927 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 265 86 86 40 = (429721, 65864860, 23888035) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 195 86 86 40 80 186 0 = 1133471 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 195 86 86 40 80 106 1133471 = 9269276 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 195 86 86 40 80 26 9269276 = 23693576 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 195 86 86 40 26 0 23693576 = 24270971 := by decide +kernel
private theorem hTR_o4 : triRankFastB 195 265 86 86 40 = 24270971 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 397 0 0 = (1412901, 19781739) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 357 1412901 19781739 = (9883091, 172139739) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 317 9883091 172139739 = (24602751, 614710241) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 277 24602751 614710241 = (36821766, 1392940661) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 237 36821766 1392940661 = (45972306, 2336882941) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 197 45972306 2336882941 = (52039646, 3201986821) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 157 52039646 3201986821 = (55046380, 3746124747) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 117 55046380 3746124747 = (55673100, 3882058937) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 77 55673100 3882058937 = (55674326, 3882372586) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 40 37 55674326 3882372586 = (55674326, 3882372586) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 265 86 86 40 351 10 43 cML_o4 rIL_o4 1927 37 0 55674326 3882372586 = (55674326, 3882372586) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 265 86 86 40 351 10 = (55674326, 3882372586) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 86 + 351 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 4) = true := by
  change rowCheck 651 875 1 ⟨195, 265, 86, 86, 40, 10, 40477⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o6 : cFastB 77 77 35 315 77 77 = 1548 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 77 77 35 315 (nmin (238 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1548 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 238 77 77 35 = (310374, 42706482, 15417612) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 175 77 77 35 80 159 0 = 1008493 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 175 77 77 35 80 79 1008493 = 8211852 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 175 77 77 35 79 0 8211852 = 15734100 := by decide +kernel
private theorem hTR_o6 : triRankFastB 175 238 77 77 35 = 15734100 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 352 0 0 = (1282001, 11542676) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 312 1282001 11542676 = (8857619, 110501965) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 272 8857619 110501965 = (19497915, 412711456) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 232 19497915 412711456 = (27944767, 944684242) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 192 27944767 944684242 = (33920247, 1556497922) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 152 33920247 1556497922 = (37419077, 2050704201) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 112 37419077 2050704201 = (38622377, 2264884497) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 72 38622377 2264884497 = (38686760, 2278500282) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 40 32 38686760 2278500282 = (38686760, 2278500282) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 238 77 77 35 315 5 39 cML_o6 rIL_o6 1548 32 0 38686760 2278500282 = (38686760, 2278500282) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 238 77 77 35 315 5 = (38686760, 2278500282) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 77 + 315 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 6) = true := by
  change rowCheck 651 875 1 ⟨175, 238, 77, 77, 35, 5, 48127⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1375, 1416, 1456, 1495, 1533, 1570, 1606, 1641, 1675, 1708, 1740, 1771, 1801, 1830, 1858, 1885, 1911, 1936, 1960, 1983, 2005, 2026, 2046, 2065, 2083, 2100, 2116, 2131, 2145, 2158, 2170, 2181, 2191, 2200, 2208, 2215, 2221, 2226, 2230, 2233, 2235]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235]
private theorem hMF_o7 : cFastB 93 93 42 381 93 93 = 2236 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2236 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 93 93 42 381 (nmin (288 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 14 2236 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 288 93 93 42 = (542230, 90263966, 32540852) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 212 93 93 42 50 239 0 = 299398 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 212 93 93 42 50 189 299398 = 2359826 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 212 93 93 42 50 139 2359826 = 8134862 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 212 93 93 42 50 89 8134862 = 19147643 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 212 93 93 42 50 39 19147643 = 31373572 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 212 93 93 42 39 0 31373572 = 33329682 := by decide +kernel
private theorem hTR_o7 : triRankFastB 212 288 93 93 42 = 33329682 := by
  apply triRankFastB_of_chunk
  rw [show 288 + 1 = 50 + 239 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 239 = 50 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 189 = 50 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 139 = 50 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 89 = 50 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  exact hTR_o7_5
private theorem hPK_o7_0 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 434 0 0 = (1525951, 27465184) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 394 1525951 27465184 = (10739991, 229923294) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 354 10739991 229923294 = (28857364, 805671824) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 314 28857364 805671824 = (44788629, 1822602649) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 274 44788629 1822602649 = (57169789, 3101145489) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 234 57169789 3101145489 = (65973349, 4359509129) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 194 65973349 4359509129 = (71199390, 5311501631) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 154 71199390 5311501631 = (73086590, 5726814517) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 114 73086590 5726814517 = (73225105, 5762194574) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 74 73225105 5762194574 = (73225105, 5762194574) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 40 34 73225105 5762194574 = (73225105, 5762194574) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 288 93 93 42 381 14 47 cML_o7 rIL_o7 2236 34 0 73225105 5762194574 = (73225105, 5762194574) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 288 93 93 42 381 14 = (73225105, 5762194574) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 93 + 381 = 40 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 434 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 7) = true := by
  change rowCheck 651 875 1 ⟨212, 288, 93, 93, 42, 14, 12595⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1617, 1665, 1712, 1758, 1803, 1847, 1890, 1932, 1973, 2013, 2052, 2090, 2127, 2163, 2198, 2232, 2265, 2297, 2328, 2358, 2387, 2415, 2442, 2468, 2493, 2517, 2540, 2562, 2583, 2603, 2622, 2640, 2657, 2673, 2688, 2702, 2715, 2727, 2738, 2748, 2757, 2765, 2772, 2778, 2783, 2787, 2790, 2792]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842, 1893, 1945, 1997, 2050, 2103, 2157, 2211, 2266, 2321, 2377, 2433, 2490, 2547, 2605, 2663, 2722, 2781]
private theorem hMF_o8 : cFastB 104 104 48 424 104 104 = 2793 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2793 = 52 := by decide +kernel
private theorem hML_o8 : buildCMid 104 104 48 424 (nmin (320 + 1) 104) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 22 2793 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 320 104 104 48 = (751317, 139087676, 50513120) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 235 104 104 48 50 271 0 = 338037 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 235 104 104 48 50 221 338037 = 2619784 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 235 104 104 48 50 171 2619784 = 9032128 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 235 104 104 48 50 121 9032128 = 21571844 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 235 104 104 48 50 71 21571844 = 40031999 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 235 104 104 48 50 21 40031999 = 50554343 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 235 104 104 48 21 0 50554343 = 50943963 := by decide +kernel
private theorem hTR_o8 : triRankFastB 235 320 104 104 48 = 50943963 := by
  apply triRankFastB_of_chunk
  rw [show 320 + 1 = 50 + 271 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 271 = 50 + 221 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 221 = 50 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 171 = 50 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 121 = 50 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 71 = 50 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 500 0 0 = (610515, 15256946) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 472 610515 15256946 = (4324799, 118279834) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 444 4324799 118279834 = (13554828, 403146949) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 416 13554828 403146949 = (29742792, 968154766) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 388 29742792 968154766 = (46677869, 1859148420) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 360 46677869 1859148420 = (61524321, 3034405472) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 332 61524321 3034405472 = (74183527, 4390470700) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 304 74183527 4390470700 = (84653021, 5805107000) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 276 84653021 5805107000 = (92932803, 7155690500) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 248 92932803 7155690500 = (99022873, 8319597328) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 220 99022873 8319597328 = (102923856, 9174337609) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 192 102923856 9174337609 = (104761818, 9628725215) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 164 104761818 9628725215 = (105191737, 9747279961) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 136 105191737 9747279961 = (105197079, 9748914475) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 108 105197079 9748914475 = (105197079, 9748914475) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 80 105197079 9748914475 = (105197079, 9748914475) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 52 105197079 9748914475 = (105197079, 9748914475) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 28 24 105197079 9748914475 = (105197079, 9748914475) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 320 104 104 48 424 22 52 cML_o8 rIL_o8 2793 24 0 105197079 9748914475 = (105197079, 9748914475) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 320 104 104 48 424 22 = (105197079, 9748914475) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 104 + 424 = 28 + 500 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 500 = 28 + 472 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 472 = 28 + 444 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 444 = 28 + 416 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 416 = 28 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 388 = 28 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 360 = 28 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 332 = 28 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 304 = 28 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 276 = 28 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 248 = 28 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 220 = 28 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 192 = 28 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 164 = 28 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 136 = 28 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 108 = 28 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 80 = 28 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 52 = 28 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  exact hPK_o8_18
private theorem row_o8_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 8) = true := by
  change rowCheck 651 875 1 ⟨235, 320, 104, 104, 48, 22, 68572⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1449, 1494, 1538, 1581, 1623, 1664, 1704, 1743, 1781, 1818, 1854, 1889, 1923, 1956, 1988, 2019, 2049, 2078, 2106, 2133, 2159, 2184, 2208, 2231, 2253, 2274, 2294, 2313, 2331, 2348, 2364, 2379, 2393, 2406, 2418, 2429, 2439, 2448, 2456, 2463, 2469, 2474, 2478, 2481, 2483]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947, 985, 1023, 1062, 1101, 1141, 1181, 1222, 1263, 1305, 1347, 1390, 1433, 1477, 1521, 1566, 1611, 1657, 1703, 1750, 1797, 1845, 1893, 1942, 1991, 2041, 2091, 2142, 2193, 2245, 2297, 2350, 2403, 2457]
private theorem hMF_o9 : cFastB 98 98 45 403 98 98 = 2484 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2484 = 49 := by decide +kernel
private theorem hML_o9 : buildCMid 98 98 45 403 (nmin (305 + 1) 98) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 17 2484 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 305 98 98 45 = (638388, 112474071, 40436277) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 224 98 98 45 50 256 0 = 301130 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 224 98 98 45 50 206 301130 = 2413044 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 224 98 98 45 50 156 2413044 = 8397368 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 224 98 98 45 50 106 8397368 = 20023653 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 224 98 98 45 50 56 20023653 = 35757112 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 224 98 98 45 50 6 35757112 = 41345360 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 224 98 98 45 6 0 41345360 = 41357694 := by decide +kernel
private theorem hTR_o9 : triRankFastB 224 305 98 98 45 = 41357694 := by
  apply triRankFastB_of_chunk
  rw [show 305 + 1 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 473 0 0 = (589165, 11777821) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 445 589165 11777821 = (4166459, 93124509) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 417 4166459 93124509 = (13034098, 322546149) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 389 13034098 322546149 = (27781208, 782971443) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 361 27781208 782971443 = (42111799, 1513747787) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 333 42111799 1513747787 = (54581925, 2480891753) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 305 54581925 2480891753 = (65106201, 3591189641) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 277 65106201 3591189641 = (73683021, 4735822025) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 249 73683021 4735822025 = (80312385, 5805731369) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 221 80312385 5805731369 = (84994293, 6691860137) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 193 84994293 6691860137 = (87738744, 7287389831) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 165 87738744 7287389831 = (88811557, 7549978427) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 137 88811557 7549978427 = (88952646, 7588382120) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 109 88952646 7588382120 = (88952646, 7588382120) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 81 88952646 7588382120 = (88952646, 7588382120) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 53 88952646 7588382120 = (88952646, 7588382120) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 28 25 88952646 7588382120 = (88952646, 7588382120) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 305 98 98 45 403 17 49 cML_o9 rIL_o9 2484 25 0 88952646 7588382120 = (88952646, 7588382120) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 305 98 98 45 403 17 = (88952646, 7588382120) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 98 + 403 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  exact hPK_o9_17
private theorem row_o9_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 9) = true := by
  change rowCheck 651 875 1 ⟨224, 305, 98, 98, 45, 17, 6124⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_h0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582]
private theorem hMF_h0 : cFastB 47 47 22 192 47 47 = 598 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem hML_h0 : buildCMid 47 47 22 192 (nmin (145 + 1) 47) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 3 598 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 145 47 47 22 = (73255, 6141759, 2219408) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 107 47 47 22 80 66 0 = 663927 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 107 47 47 22 66 0 663927 = 2288732 := by decide +kernel
private theorem hTR_h0 : triRankFastB 107 145 47 47 22 = 2288732 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 145 47 47 22 192 3 24 cML_h0 rIL_h0 598 40 199 0 0 = (740551, 5203175) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 145 47 47 22 192 3 24 cML_h0 rIL_h0 598 40 159 740551 5203175 = (3180109, 47885683) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 145 47 47 22 192 3 24 cML_h0 rIL_h0 598 40 119 3180109 47885683 = (4828723, 132820771) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 145 47 47 22 192 3 24 cML_h0 rIL_h0 598 40 79 4828723 132820771 = (5525344, 194696031) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 145 47 47 22 192 3 24 cML_h0 rIL_h0 598 40 39 5525344 194696031 = (5579558, 201195148) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 145 47 47 22 192 3 24 cML_h0 rIL_h0 598 39 0 5579558 201195148 = (5579558, 201195148) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 145 47 47 22 192 3 = (5579558, 201195148) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 47 + 192 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  exact hPK_h0_5
private theorem row_h0_ok : rowCheck cell3.lo cell3.hi 2 (cell3.h0) = true := by
  change rowCheck 651 875 2 ⟨107, 145, 47, 47, 22, 3, 144⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window3_ok : windowCheck cell3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916, 966, 1017, 1068]
private theorem hMF_z0 : cFastB 64 64 32 265 64 64 = 1089 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 32 265 (nmin (201 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 32 1089 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 289 0 0 = (901201, 32458207) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 249 901201 32458207 = (5422048, 227134205) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 209 5422048 227134205 = (9535388, 534350705) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 169 9535388 534350705 = (11906328, 804730405) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 129 11906328 804730405 = (12592588, 908254740) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 89 12592588 908254740 = (12596008, 908900027) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 49 12596008 908900027 = (12596008, 908900027) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 40 9 12596008 908900027 = (12596008, 908900027) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 201 64 64 32 265 32 33 cML_z0 rIL_z0 1089 9 0 12596008 908900027 = (12596008, 908900027) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 201 64 64 32 265 32 = (12596008, 908900027) := by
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
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978, 1021, 1064]
private theorem hMF_v0 : cFastB 64 64 32 265 64 64 = 1089 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 32 265 (nmin (201 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 23 1089 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 201 64 64 32 = (185130, 21468909, 7671488) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 148 64 64 32 80 122 0 = 841945 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 148 64 64 32 80 42 841945 = 6465156 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 148 64 64 32 42 0 6465156 = 7982045 := by decide +kernel
private theorem hTR_v0 : triRankFastB 148 201 64 64 32 = 7982045 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 289 0 0 = (954751, 25791799) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 249 954751 25791799 = (5796644, 189774010) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 209 5796644 189774010 = (10326744, 484902590) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 169 10326744 484902590 = (13114444, 776535170) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 129 13114444 776535170 = (14174385, 927532219) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 89 14174385 927532219 = (14218611, 935354969) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 49 14218611 935354969 = (14218611, 935354969) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 40 9 14218611 935354969 = (14218611, 935354969) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 201 64 64 32 265 23 33 cML_v0 rIL_v0 1089 9 0 14218611 935354969 = (14218611, 935354969) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 201 64 64 32 265 23 = (14218611, 935354969) := by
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

theorem proof3stage0 :
    skewCheck cell3.lo cell3.hi 25000 32 ⟨148, 201, 64, 64, 32, 23, 191⟩ = true := by
  change skewCheck 651 875 25000 32 ⟨148, 201, 64, 64, 32, 23, 191⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)


end Koala7039
