import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell3 : WindowCert :=
  { lo := 651, hi := 760
    ones := ![
    ⟨195, 265, 86, 86, 40, 10, 7060⟩,
    ⟨195, 265, 86, 86, 40, 10, 7060⟩,
    ⟨195, 265, 86, 86, 40, 10, 7060⟩,
    ⟨195, 265, 86, 86, 40, 10, 7060⟩,
    ⟨195, 265, 86, 86, 40, 10, 7060⟩,
    ⟨195, 265, 86, 86, 40, 10, 7060⟩,
    ⟨176, 239, 77, 77, 35, 5, 181450⟩,
    ⟨212, 288, 93, 93, 42, 14, 3618⟩,
    ⟨232, 316, 102, 102, 47, 22, 6195⟩,
    ⟨221, 301, 97, 97, 45, 17, 3258⟩]
    h0 := ⟨108, 147, 48, 48, 22, 3, 147⟩
    h1 := ⟨108, 147, 48, 48, 22, 3, 147⟩
    mI := 0
    skI := ⟨108, 206, 66, 66, 32, 300, 7⟩
    mT := 0
    skT := ⟨108, 206, 66, 66, 32, 300, 7⟩
    mU := 0
    skU := ⟨108, 206, 66, 66, 32, 300, 7⟩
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
  change rowCheck 651 760 1 ⟨195, 265, 86, 86, 40, 10, 7060⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o6 : cFastB 77 77 35 316 77 77 = 1548 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 77 77 35 316 (nmin (239 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1548 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 239 77 77 35 = (311922, 43076454, 15496530) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 176 77 77 35 80 160 0 = 1008493 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 176 77 77 35 80 80 1008493 = 8211852 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 176 77 77 35 80 0 8211852 = 15946950 := by decide +kernel
private theorem hTR_o6 : triRankFastB 176 239 77 77 35 = 15946950 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 353 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 313 1287951 11596065 = (8902541, 111056654) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 273 8902541 111056654 = (19604757, 415040809) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 233 19604757 415040809 = (28113529, 950981703) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 193 28113529 950981703 = (34150929, 1569234863) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 153 34150929 1569234863 = (37711610, 2072346107) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 113 37711610 2072346107 = (38963240, 2295280627) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 73 38963240 2295280627 = (39036643, 2310809723) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 40 33 39036643 2310809723 = (39036643, 2310809723) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 239 77 77 35 316 5 39 cML_o6 rIL_o6 1548 33 0 39036643 2310809723 = (39036643, 2310809723) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 239 77 77 35 316 5 = (39036643, 2310809723) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 77 + 316 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 6) = true := by
  change rowCheck 651 760 1 ⟨176, 239, 77, 77, 35, 5, 181450⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1375, 1416, 1456, 1495, 1533, 1570, 1606, 1641, 1675, 1708, 1740, 1771, 1801, 1830, 1858, 1885, 1911, 1936, 1960, 1983, 2005, 2026, 2046, 2065, 2083, 2100, 2116, 2131, 2145, 2158, 2170, 2181, 2191, 2200, 2208, 2215, 2221, 2226, 2230, 2233, 2235]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235]
private theorem hMF_o7 : cFastB 93 93 42 381 93 93 = 2236 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2236 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 93 93 42 381 (nmin (288 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 14 2236 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 288 93 93 42 = (542230, 90263966, 32540852) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 212 93 93 42 80 209 0 = 1199463 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 212 93 93 42 80 129 1199463 = 9892817 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 212 93 93 42 80 49 9892817 = 29673736 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 212 93 93 42 49 0 29673736 = 33329682 := by decide +kernel
private theorem hTR_o7 : triRankFastB 212 288 93 93 42 = 33329682 := by
  apply triRankFastB_of_chunk
  rw [show 288 + 1 = 80 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 209 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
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
  change rowCheck 651 760 1 ⟨212, 288, 93, 93, 42, 14, 3618⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1560, 1607, 1653, 1698, 1742, 1785, 1827, 1868, 1908, 1947, 1985, 2022, 2058, 2093, 2127, 2160, 2192, 2223, 2253, 2282, 2310, 2337, 2363, 2388, 2412, 2435, 2457, 2478, 2498, 2517, 2535, 2552, 2568, 2583, 2597, 2610, 2622, 2633, 2643, 2652, 2660, 2667, 2673, 2678, 2682, 2685, 2687]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842, 1893, 1945, 1997, 2050, 2103, 2157, 2211, 2266, 2321, 2377, 2433, 2490, 2547, 2605, 2663]
private theorem hMF_o8 : cFastB 102 102 47 418 102 102 = 2688 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2688 = 51 := by decide +kernel
private theorem hML_o8 : buildCMid 102 102 47 418 (nmin (316 + 1) 102) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 22 2688 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 316 102 102 47 = (715008, 130594912, 47149200) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 232 102 102 47 50 267 0 = 319434 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 232 102 102 47 50 217 319434 = 2524245 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 232 102 102 47 50 167 2524245 = 8759197 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 232 102 102 47 50 117 8759197 = 20952778 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 232 102 102 47 50 67 20952778 = 38619973 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 232 102 102 47 50 17 38619973 = 47693742 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 232 102 102 47 17 0 47693742 = 47906922 := by decide +kernel
private theorem hTR_o8 : triRankFastB 232 316 102 102 47 = 47906922 := by
  apply triRankFastB_of_chunk
  rw [show 316 + 1 = 50 + 267 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 267 = 50 + 217 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 217 = 50 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 167 = 50 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 117 = 50 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 67 = 50 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 492 0 0 = (601975, 15043626) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 464 601975 15043626 = (4261463, 116550622) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 436 4261463 116550622 = (13346536, 396974825) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 408 13346536 396974825 = (29041655, 951593317) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 380 29041655 951593317 = (44983090, 1817583343) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 352 44983090 1817583343 = (58891222, 2947016003) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 324 58891222 2947016003 = (70692858, 4235645191) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 296 70692858 4235645191 = (80387102, 5565592747) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 268 80387102 5565592747 = (87973954, 6818844719) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 240 87973954 6818844719 = (93453414, 7877387155) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 212 93453414 7877387155 = (96827883, 8623736554) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 184 96827883 8623736554 = (98278654, 8985479071) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 156 98278654 8985479071 = (98536191, 9056975787) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 128 98536191 9056975787 = (98536324, 9057017179) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 100 98536324 9057017179 = (98536324, 9057017179) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 72 98536324 9057017179 = (98536324, 9057017179) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 44 98536324 9057017179 = (98536324, 9057017179) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 28 16 98536324 9057017179 = (98536324, 9057017179) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 316 102 102 47 418 22 51 cML_o8 rIL_o8 2688 16 0 98536324 9057017179 = (98536324, 9057017179) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 316 102 102 47 418 22 = (98536324, 9057017179) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 102 + 418 = 28 + 492 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 492 = 28 + 464 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 464 = 28 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 436 = 28 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 408 = 28 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 380 = 28 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 352 = 28 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 324 = 28 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 296 = 28 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 268 = 28 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 240 = 28 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 212 = 28 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 184 = 28 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 156 = 28 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 128 = 28 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 100 = 28 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 72 = 28 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 44 = 28 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  exact hPK_o8_18
private theorem row_o8_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 8) = true := by
  change rowCheck 651 760 1 ⟨232, 316, 102, 102, 47, 22, 6195⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1448, 1492, 1535, 1577, 1618, 1658, 1697, 1735, 1772, 1808, 1843, 1877, 1910, 1942, 1973, 2003, 2032, 2060, 2087, 2113, 2138, 2162, 2185, 2207, 2228, 2248, 2267, 2285, 2302, 2318, 2333, 2347, 2360, 2372, 2383, 2393, 2402, 2410, 2417, 2423, 2428, 2432, 2435, 2437]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947, 985, 1023, 1062, 1101, 1141, 1181, 1222, 1263, 1305, 1347, 1390, 1433, 1477, 1521, 1566, 1611, 1657, 1703, 1750, 1797, 1845, 1893, 1942, 1991, 2041, 2091, 2142, 2193, 2245, 2297, 2350, 2403]
private theorem hMF_o9 : cFastB 97 97 45 398 97 97 = 2438 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2438 = 49 := by decide +kernel
private theorem hML_o9 : buildCMid 97 97 45 398 (nmin (301 + 1) 97) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 17 2438 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 301 97 97 45 = (618033, 107501172, 38769651) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 221 97 97 45 50 252 0 = 301119 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 221 97 97 45 50 202 301119 = 2407769 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 221 97 97 45 50 152 2407769 = 8362563 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 221 97 97 45 50 102 8362563 = 19892553 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 221 97 97 45 50 52 19892553 = 34945133 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 221 97 97 45 50 2 34945133 = 39467593 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 221 97 97 45 2 0 39467593 = 39468474 := by decide +kernel
private theorem hTR_o9 : triRankFastB 221 301 97 97 45 = 39468474 := by
  apply triRankFastB_of_chunk
  rw [show 301 + 1 = 50 + 252 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 252 = 50 + 202 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 202 = 50 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 152 = 50 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 102 = 50 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 52 = 50 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 467 0 0 = (580625, 11607201) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 439 580625 11607201 = (4103123, 91711977) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 411 4103123 91711977 = (12825806, 317415485) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 383 12825806 317415485 = (27168303, 769425340) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 355 27168303 769425340 = (40936363, 1482980367) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 327 40936363 1482980367 = (52867372, 2420321987) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 299 52867372 2420321987 = (62887928, 3487660917) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 271 62887928 3487660917 = (70997092, 4578094135) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 243 70997092 4578094135 = (77194864, 5584583689) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 215 77194864 5584583689 = (81481244, 6400091627) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 187 81481244 6400091627 = (83876898, 6922225264) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 159 83876898 6922225264 = (84717899, 7128897222) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 131 84717899 7128897222 = (84793054, 7149422444) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 103 84793054 7149422444 = (84793054, 7149422444) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 75 84793054 7149422444 = (84793054, 7149422444) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 47 84793054 7149422444 = (84793054, 7149422444) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 28 19 84793054 7149422444 = (84793054, 7149422444) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 301 97 97 45 398 17 49 cML_o9 rIL_o9 2438 19 0 84793054 7149422444 = (84793054, 7149422444) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 301 97 97 45 398 17 = (84793054, 7149422444) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 97 + 398 = 28 + 467 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 467 = 28 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 439 = 28 + 411 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 411 = 28 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 383 = 28 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 355 = 28 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 327 = 28 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 299 = 28 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 271 = 28 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 243 = 28 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 215 = 28 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 187 = 28 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 159 = 28 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 131 = 28 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 103 = 28 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 75 = 28 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 47 = 28 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  exact hPK_o9_17
private theorem row_o9_ok : rowCheck cell3.lo cell3.hi 1 (cell3.ones 9) = true := by
  change rowCheck 651 760 1 ⟨221, 301, 97, 97, 45, 17, 3258⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607]
private theorem hMF_h0 : cFastB 48 48 22 195 48 48 = 621 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h0 : buildCMid 48 48 22 195 (nmin (147 + 1) 48) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 3 621 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 147 48 48 22 = (77004, 6551343, 2379166) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 108 48 48 22 80 68 0 = 670324 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 108 48 48 22 68 0 670324 = 2410678 := by decide +kernel
private theorem hTR_h0 : triRankFastB 108 147 48 48 22 = 2410678 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 147 48 48 22 195 3 24 cML_h0 rIL_h0 621 40 203 0 0 = (752451, 5286153) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 147 48 48 22 195 3 24 cML_h0 rIL_h0 621 40 163 752451 5286153 = (3319565, 49028571) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 147 48 48 22 195 3 24 cML_h0 rIL_h0 621 40 123 3319565 49028571 = (5096044, 138737921) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 147 48 48 22 195 3 24 cML_h0 rIL_h0 621 40 83 5096044 138737921 = (5882199, 207960738) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 147 48 48 22 195 3 24 cML_h0 rIL_h0 621 40 43 5882199 207960738 = (5958380, 217061018) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 147 48 48 22 195 3 24 cML_h0 rIL_h0 621 40 3 5958380 217061018 = (5958380, 217061018) := by decide +kernel
private theorem hPK_h0_6 : pluckerChunk 147 48 48 22 195 3 24 cML_h0 rIL_h0 621 3 0 5958380 217061018 = (5958380, 217061018) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 147 48 48 22 195 3 = (5958380, 217061018) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 48 + 195 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_5]
  exact hPK_h0_6
private theorem row_h0_ok : rowCheck cell3.lo cell3.hi 2 (cell3.h0) = true := by
  change rowCheck 651 760 2 ⟨108, 147, 48, 48, 22, 3, 147⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window3_ok : windowCheck cell3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 659, 690, 720, 749, 777, 804, 830, 855, 879, 902, 924, 945, 965, 984, 1002, 1019, 1035, 1050, 1064, 1077, 1089, 1100, 1110, 1119, 1127, 1134, 1140, 1145, 1149, 1152, 1154]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916, 966, 1017, 1068, 1120]
private theorem hMF_z0 : cFastB 66 66 32 272 66 66 = 1155 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1155 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 66 66 32 272 (nmin (206 + 1) 66) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 32 1155 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 298 0 0 = (930951, 33528402) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 258 930951 33528402 = (5761012, 238435697) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 218 5761012 238435697 = (10390552, 576349637) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 178 10390552 576349637 = (13172092, 889154777) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 138 13172092 889154777 = (14134193, 1033585136) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 98 14134193 1033585136 = (14155655, 1037574590) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 58 14155655 1037574590 = (14155655, 1037574590) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 40 18 14155655 1037574590 = (14155655, 1037574590) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 206 66 66 32 272 32 33 cML_z0 rIL_z0 1155 18 0 14155655 1037574590 = (14155655, 1037574590) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 206 66 66 32 272 32 = (14155655, 1037574590) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 66 + 272 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 659, 690, 720, 749, 777, 804, 830, 855, 879, 902, 924, 945, 965, 984, 1002, 1019, 1035, 1050, 1064, 1077, 1089, 1100, 1110, 1119, 1127, 1134, 1140, 1145, 1149, 1152, 1154]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978, 1021, 1064, 1108, 1152]
private theorem hMF_v0 : cFastB 66 66 32 272 66 66 = 1155 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1155 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 66 66 32 272 (nmin (206 + 1) 66) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 23 1155 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 206 66 66 32 = (200970, 23904650, 8583784) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 151 66 66 32 80 127 0 = 852504 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 151 66 66 32 80 47 852504 = 6729404 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 151 66 66 32 47 0 6729404 = 8775959 := by decide +kernel
private theorem hTR_v0 : triRankFastB 151 206 66 66 32 = 8775959 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 298 0 0 = (984501, 26594244) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 258 984501 26594244 = (6144036, 198072508) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 218 6144036 198072508 = (11219951, 519587571) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 178 11219951 519587571 = (14447891, 851703391) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 138 14447891 851703391 = (15833051, 1047368911) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 98 15833051 1047368911 = (15941492, 1066403658) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 58 15941492 1066403658 = (15941492, 1066403658) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 40 18 15941492 1066403658 = (15941492, 1066403658) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 206 66 66 32 272 23 33 cML_v0 rIL_v0 1155 18 0 15941492 1066403658 = (15941492, 1066403658) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 206 66 66 32 272 23 = (15941492, 1066403658) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 66 + 272 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof3stage0 :
    skewCheck cell3.lo cell3.hi 25000 32 ⟨151, 206, 66, 66, 32, 23, 183⟩ = true := by
  change skewCheck 651 760 25000 32 ⟨151, 206, 66, 66, 32, 23, 183⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

end Koala7039
