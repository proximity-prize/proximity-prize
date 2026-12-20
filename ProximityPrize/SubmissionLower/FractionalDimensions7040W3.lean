import ProximityPrize.SubmissionLower.FractionalDimensions7040W2
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704003 : WindowCert :=
  { lo := 651, hi := 875
    ones := ![
    ⟨200,272,88,88,40,10,53725⟩,
    ⟨200,272,88,88,40,10,53725⟩,
    ⟨200,272,88,88,40,10,53725⟩,
    ⟨200,272,88,88,40,10,53725⟩,
    ⟨200,272,88,88,40,10,53725⟩,
    ⟨200,272,88,88,40,10,53725⟩,
    ⟨180,245,78,78,36,5,139568⟩,
    ⟨216,293,96,96,43,14,32674⟩,
    ⟨241,327,108,108,51,22,91380⟩,
    ⟨229,311,101,101,46,17,6574⟩]
    h0 := ⟨109,148,47,47,22,3,147⟩
    h1 := ⟨109,148,47,47,22,3,147⟩
    mI := 0
    skI := ⟨107,204,65,65,31,300,7⟩
    mT := 0
    skT := ⟨107,202,69,69,32,300,7⟩
    mU := 0
    skU := ⟨107,202,69,69,32,300,7⟩
  }

private theorem stats_r0 : triStatsFast 272 88 88 40 = (460061, 72348108, 26131924) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 200 88 88 40 70 203 0 = 760624 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 200 88 88 40 70 133 760624 = 6265013 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 200 88 88 40 70 63 6265013 = 20299927 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 200 88 88 40 63 0 20299927 = 26635769 := by decide +kernel
private theorem rank_r0 : triRankFastB 200 272 88 88 40 = 26635769 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 70 + 203 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 203 = 70 + 133 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 133 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1229, 1268, 1306, 1343, 1379, 1414, 1448, 1481, 1513, 1544, 1574, 1603, 1631, 1658, 1684, 1709, 1733, 1756, 1778, 1799, 1819, 1838, 1856, 1873, 1889, 1904, 1918, 1931, 1943, 1954, 1964, 1973, 1981, 1988, 1994, 1999, 2003, 2006, 2008]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997]
private theorem cMF_ug_r0 : cFastB 88 88 40 360 88 88 = 2009 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 2009 = 44 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 88 88 40 360 (nmin (272 + 1) 88) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 10 2009 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 422 0 0 = (433755, 5562885) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 396 433755 5562885 = (3047535, 45762063) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 370 3047535 45762063 = (9504469, 163870533) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 344 9504469 163870533 = (19826608, 408651628) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 318 19826608 408651628 = (29632544, 812909844) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 292 29632544 812909844 = (38185243, 1368302764) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 266 38185243 1368302764 = (45385332, 2021649484) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 240 45385332 2021649484 = (51227337, 2703089412) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 214 51227337 2703089412 = (55711258, 3342002180) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 188 55711258 3342002180 = (58837095, 3867767420) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 162 58837095 3867767420 = (60624219, 4213728152) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 136 60624219 4213728152 = (61303872, 4362483115) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 110 61303872 4362483115 = (61384359, 4382102395) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 84 61384359 4382102395 = (61384359, 4382102395) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 58 61384359 4382102395 = (61384359, 4382102395) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 32 61384359 4382102395 = (61384359, 4382102395) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 26 6 61384359 4382102395 = (61384359, 4382102395) := by decide +kernel
private theorem ug_r0_17 : pluckerChunk 272 88 88 40 360 10 44 cML_ug_r0 rIL_ug_r0 2009 6 0 61384359 4382102395 = (61384359, 4382102395) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 272 88 88 40 360 10 = (61384359, 4382102395) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 88 + 360 = 26 + 422 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 422 = 26 + 396 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 396 = 26 + 370 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 370 = 26 + 344 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 344 = 26 + 318 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 318 = 26 + 292 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 292 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_16]
  exact ug_r0_17
private theorem r0 : rowCheck 651 875 1 ⟨200,272,88,88,40,10,53725⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 245 78 78 36 = (329337, 46552660, 16599569) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 180 78 78 36 70 176 0 = 648488 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 180 78 78 36 70 106 648488 = 5473878 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 180 78 78 36 70 36 5473878 = 15902523 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 180 78 78 36 36 0 15902523 = 17199558 := by decide +kernel
private theorem rank_r6 : triRankFastB 180 245 78 78 36 = 17199558 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 70 + 176 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 176 = 70 + 106 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 106 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  exact rank_r6_3
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555]
private theorem cMF_ug_r6 : cFastB 78 78 36 323 78 78 = 1591 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 78 78 36 323 (nmin (245 + 1) 78) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 5 1591 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 375 0 0 = (395717, 3096890) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 349 395717 3096890 = (2766969, 27727242) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 323 2766969 27727242 = (8580846, 105173675) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 297 8580846 105173675 = (16252728, 271503852) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 271 16252728 271503852 = (23115604, 551566327) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 245 23115604 551566327 = (28955641, 932693704) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 219 28955641 932693704 = (33721064, 1366847710) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 193 33721064 1366847710 = (37410971, 1798208484) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 167 37410971 1798208484 = (40025362, 2170849194) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 141 40025362 2170849194 = (41572417, 2430330291) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 115 41572417 2430330291 = (42195507, 2550240541) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 89 42195507 2550240541 = (42280617, 2568664450) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 63 42280617 2568664450 = (42280617, 2568664450) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 37 42280617 2568664450 = (42280617, 2568664450) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 26 11 42280617 2568664450 = (42280617, 2568664450) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 245 78 78 36 323 5 39 cML_ug_r6 rIL_ug_r6 1591 11 0 42280617 2568664450 = (42280617, 2568664450) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 245 78 78 36 323 5 = (42280617, 2568664450) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 78 + 323 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  exact ug_r6_15
private theorem r6 : rowCheck 651 875 1 ⟨180,245,78,78,36,5,139568⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 293 96 96 43 = (584496, 99176418, 36171432) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 216 96 96 43 70 224 0 = 878249 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 216 96 96 43 70 154 878249 = 6990648 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 216 96 96 43 70 84 6990648 = 23181746 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 216 96 96 43 70 14 23181746 = 36466611 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 216 96 96 43 14 0 36466611 = 36582111 := by decide +kernel
private theorem rank_r7 : triRankFastB 216 293 96 96 43 = 36582111 := by
  apply triRankFastB_of_chunk
  rw [show 293 + 1 = 70 + 224 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 224 = 70 + 154 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 154 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  exact rank_r7_4
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1430, 1473, 1515, 1556, 1596, 1635, 1673, 1710, 1746, 1781, 1815, 1848, 1880, 1911, 1941, 1970, 1998, 2025, 2051, 2076, 2100, 2123, 2145, 2166, 2186, 2205, 2223, 2240, 2256, 2271, 2285, 2298, 2310, 2321, 2331, 2340, 2348, 2355, 2361, 2366, 2370, 2373, 2375]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337]
private theorem cMF_ug_r7 : cFastB 96 96 43 389 96 96 = 2376 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 2376 = 48 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 96 96 43 389 (nmin (293 + 1) 96) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 14 2376 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 459 0 0 = (463148, 7792112) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 433 463148 7792112 = (3264336, 62064843) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 407 3264336 62064843 = (10216089, 216926796) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 381 10216089 216926796 = (22337229, 532679679) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 355 22337229 532679679 = (35013699, 1051610545) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 329 35013699 1051610545 = (46249393, 1770469803) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 303 46249393 1770469803 = (55894977, 2635053003) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 277 55894977 2635053003 = (63934385, 3564326699) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 251 63934385 3564326699 = (70367617, 4474769739) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 225 70367617 4474769739 = (75194673, 5282860971) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 199 75194673 5282860971 = (78415703, 5905109501) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 173 78415703 5905109501 = (80099532, 6273542536) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 147 80099532 6273542536 = (80632935, 6404080407) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 121 80632935 6404080407 = (80665391, 6412862669) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 95 80665391 6412862669 = (80665391, 6412862669) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 69 80665391 6412862669 = (80665391, 6412862669) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 43 80665391 6412862669 = (80665391, 6412862669) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 26 17 80665391 6412862669 = (80665391, 6412862669) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 293 96 96 43 389 14 48 cML_ug_r7 rIL_ug_r7 2376 17 0 80665391 6412862669 = (80665391, 6412862669) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 293 96 96 43 389 14 = (80665391, 6412862669) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 96 + 389 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  exact ug_r7_18
private theorem r7 : rowCheck 651 875 1 ⟨216,293,96,96,43,14,32674⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 327 108 108 51 = (826384, 156663858, 57754216) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 241 108 108 51 70 258 0 = 1023110 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 241 108 108 51 70 188 1023110 = 7969275 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 241 108 108 51 70 118 7969275 = 26794638 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 241 108 108 51 70 48 26794638 = 53539464 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 241 108 108 51 48 0 53539464 = 57572164 := by decide +kernel
private theorem rank_r8 : triRankFastB 241 327 108 108 51 = 57572164 := by
  apply triRankFastB_of_chunk
  rw [show 327 + 1 = 70 + 258 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 258 = 70 + 188 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 188 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  exact rank_r8_4
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1741, 1791, 1840, 1888, 1935, 1981, 2026, 2070, 2113, 2155, 2196, 2236, 2275, 2313, 2350, 2386, 2421, 2455, 2488, 2520, 2551, 2581, 2610, 2638, 2665, 2691, 2716, 2740, 2763, 2785, 2806, 2826, 2845, 2863, 2880, 2896, 2911, 2925, 2938, 2950, 2961, 2971, 2980, 2988, 2995, 3001, 3006, 3010, 3013, 3015]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842, 1893, 1945, 1997, 2050, 2103, 2157, 2211, 2266, 2321, 2377, 2433, 2490, 2547, 2605, 2663, 2722, 2781, 2841, 2901, 2962]
private theorem cMF_ug_r8 : cFastB 108 108 51 435 108 108 = 3016 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 3016 = 54 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 108 108 51 435 (nmin (327 + 1) 108) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 22 3016 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 517 0 0 = (508102, 12612774) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 491 508102 12612774 = (3595914, 97122075) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 465 3595914 97122075 = (11304449, 330362274) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 439 11304449 330362274 = (25255825, 794710726) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 413 25255825 794710726 = (43354566, 1558211382) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 387 43354566 1558211382 = (59790199, 2618620924) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 361 59790199 2618620924 = (74226833, 3916986504) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 335 74226833 3916986504 = (86624777, 5354400534) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 309 86624777 5354400534 = (96983905, 6824862852) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 283 96983905 6824862852 = (105304217, 8222355026) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 257 105304217 8222355026 = (111585713, 9440858624) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 231 111585713 9440858624 = (115828543, 10374385796) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 205 115828543 10374385796 = (118105882, 10935042821) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 179 118105882 10935042821 = (118880825, 11146571363) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 153 118880825 11146571363 = (118947008, 11166416240) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 127 118947008 11166416240 = (118947008, 11166416240) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 101 118947008 11166416240 = (118947008, 11166416240) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 75 118947008 11166416240 = (118947008, 11166416240) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 49 118947008 11166416240 = (118947008, 11166416240) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 26 23 118947008 11166416240 = (118947008, 11166416240) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 327 108 108 51 435 22 54 cML_ug_r8 rIL_ug_r8 3016 23 0 118947008 11166416240 = (118947008, 11166416240) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 327 108 108 51 435 22 = (118947008, 11166416240) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 108 + 435 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  exact ug_r8_20
private theorem r8 : rowCheck 651 875 1 ⟨241,327,108,108,51,22,91380⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 311 101 101 46 = (688268, 123818492, 44892896) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 229 101 101 46 70 242 0 = 889878 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 229 101 101 46 70 172 889878 = 7194857 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 229 101 101 46 70 102 7194857 = 24296397 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 229 101 101 46 70 32 24296397 = 44423869 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 229 101 101 46 32 0 44423869 = 45655077 := by decide +kernel
private theorem rank_r9 : triRankFastB 229 311 101 101 46 = 45655077 := by
  apply triRankFastB_of_chunk
  rw [show 311 + 1 = 70 + 242 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 242 = 70 + 172 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 172 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  exact rank_r9_4
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1316, 1363, 1410, 1457, 1504, 1551, 1597, 1642, 1686, 1729, 1771, 1812, 1852, 1891, 1929, 1966, 2002, 2037, 2071, 2104, 2136, 2167, 2197, 2226, 2254, 2281, 2307, 2332, 2356, 2379, 2401, 2422, 2442, 2461, 2479, 2496, 2512, 2527, 2541, 2554, 2566, 2577, 2587, 2596, 2604, 2611, 2617, 2622, 2626, 2629, 2631]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947, 985, 1023, 1062, 1101, 1141, 1181, 1222, 1263, 1305, 1347, 1390, 1433, 1477, 1521, 1566, 1611, 1657, 1703, 1750, 1797, 1845, 1893, 1942, 1991, 2041, 2091, 2142, 2193, 2245, 2297, 2350, 2403, 2457, 2511, 2566, 2621]
private theorem cMF_ug_r9 : cFastB 101 101 46 412 101 101 = 2632 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 2632 = 51 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 101 101 46 412 (nmin (311 + 1) 101) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 17 2632 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 487 0 0 = (489083, 9695426) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 461 489083 9695426 = (3455631, 76060536) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 435 3455631 76060536 = (10843989, 262727928) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 409 10843989 262727928 = (24114383, 639946672) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 383 24114383 639946672 = (39212609, 1260416597) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 357 39212609 1260416597 = (52734786, 2124041876) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 331 52734786 2124041876 = (64503385, 3176291146) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 305 64503385 3176291146 = (74492767, 4328977122) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 279 74492767 4328977122 = (82702917, 5489581762) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 253 82702917 5489581762 = (89133835, 6565585002) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 227 89133835 6565585002 = (93785521, 7464466778) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 201 93785521 7464466778 = (96664536, 8095182609) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 175 96664536 8095182609 = (97964978, 8413805901) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 149 97964978 8413805901 = (98249561, 8491048185) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 123 98249561 8491048185 = (98251706, 8491691907) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 97 98251706 8491691907 = (98251706, 8491691907) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 71 98251706 8491691907 = (98251706, 8491691907) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 45 98251706 8491691907 = (98251706, 8491691907) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 26 19 98251706 8491691907 = (98251706, 8491691907) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 311 101 101 46 412 17 51 cML_ug_r9 rIL_ug_r9 2632 19 0 98251706 8491691907 = (98251706, 8491691907) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 311 101 101 46 412 17 = (98251706, 8491691907) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 101 + 412 = 26 + 487 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 487 = 26 + 461 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 461 = 26 + 435 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 435 = 26 + 409 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 409 = 26 + 383 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 383 = 26 + 357 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 357 = 26 + 331 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 331 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  exact ug_r9_19
private theorem r9 : rowCheck 651 875 1 ⟨229,311,101,101,46,17,6574⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 148 47 47 22 = (75049, 6405477, 2275229) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 109 47 47 22 70 79 0 = 425616 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 109 47 47 22 70 9 425616 = 2373451 := by decide +kernel
private theorem rank_r10_2 : triRankChunk 109 47 47 22 9 0 2373451 = 2390446 := by decide +kernel
private theorem rank_r10 : triRankFastB 109 148 47 47 22 = 2390446 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_r10_1]
  exact rank_r10_2
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582]
private theorem cMF_ug_r10 : cFastB 47 47 22 195 47 47 = 598 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 47 47 22 195 (nmin (148 + 1) 47) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 3 598 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 216 0 0 = (231462, 1350516) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 190 231462 1350516 = (1525682, 12525004) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 164 1525682 12525004 = (3156787, 45650199) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 138 3156787 45650199 = (4414822, 100737434) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 112 4414822 100737434 = (5268792, 159995243) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 86 5268792 159995243 = (5719303, 202501969) := by decide +kernel
private theorem ug_r10_6 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 60 5719303 202501969 = (5828763, 215348979) := by decide +kernel
private theorem ug_r10_7 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 34 5828763 215348979 = (5829479, 215449541) := by decide +kernel
private theorem ug_r10_8 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 26 8 5829479 215449541 = (5829479, 215449541) := by decide +kernel
private theorem ug_r10_9 : pluckerChunk 148 47 47 22 195 3 24 cML_ug_r10 rIL_ug_r10 598 8 0 5829479 215449541 = (5829479, 215449541) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 148 47 47 22 195 3 = (5829479, 215449541) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 47 + 195 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_5]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_6]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_7]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_8]
  exact ug_r10_9
private theorem r10 : rowCheck 651 875 2 ⟨109,148,47,47,22,3,147⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w3_stage0 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w3_stage0_0 : triRankChunk 150 65 65 31 70 135 0 = 561312 := by decide +kernel
private theorem rank_w3_stage0_1 : triRankChunk 150 65 65 31 70 65 561312 = 4616379 := by decide +kernel
private theorem rank_w3_stage0_2 : triRankChunk 150 65 65 31 65 0 4616379 = 8424939 := by decide +kernel
private theorem rank_w3_stage0 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_w3_stage0_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w3_stage0_1]
  exact rank_w3_stage0_2
private def cML_ug_w3_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_ug_w3_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906, 949, 992, 1036, 1080]
private theorem cMF_ug_w3_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_ug_w3_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_ug_w3_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_ug_w3_stage0 := by decide +kernel
private theorem rl_ug_w3_stage0 : buildRInf 24 1120 200 1 = rIL_ug_w3_stage0 := by decide +kernel
private theorem ug_w3_stage0_0 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 308 0 0 = (291977, 7833853) := by decide +kernel
private theorem ug_w3_stage0_1 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 282 291977 7833853 = (2001789, 58132653) := by decide +kernel
private theorem ug_w3_stage0_2 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 256 2001789 58132653 = (5659924, 186265947) := by decide +kernel
private theorem ug_w3_stage0_3 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 230 5659924 186265947 = (9016779, 378082469) := by decide +kernel
private theorem ug_w3_stage0_4 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 204 9016779 378082469 = (11616519, 594166909) := by decide +kernel
private theorem ug_w3_stage0_5 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 178 11616519 594166909 = (13459139, 795149509) := by decide +kernel
private theorem ug_w3_stage0_6 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 152 13459139 795149509 = (14544640, 941659715) := by decide +kernel
private theorem ug_w3_stage0_7 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 126 14544640 941659715 = (14911430, 1000546385) := by decide +kernel
private theorem ug_w3_stage0_8 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 100 14911430 1000546385 = (14926839, 1003407654) := by decide +kernel
private theorem ug_w3_stage0_9 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 74 14926839 1003407654 = (14926839, 1003407654) := by decide +kernel
private theorem ug_w3_stage0_10 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 48 14926839 1003407654 = (14926839, 1003407654) := by decide +kernel
private theorem ug_w3_stage0_11 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 26 22 14926839 1003407654 = (14926839, 1003407654) := by decide +kernel
private theorem ug_w3_stage0_12 : pluckerChunk 204 65 65 31 269 24 33 cML_ug_w3_stage0 rIL_ug_w3_stage0 1120 22 0 14926839 1003407654 = (14926839, 1003407654) := by decide +kernel
private theorem ug_w3_stage0 : pluckerUGFast 204 65 65 31 269 24 = (14926839, 1003407654) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_stage0 root_ug_w3_stage0 cm_ug_w3_stage0 rl_ug_w3_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_stage0_11]
  exact ug_w3_stage0_12
private def cML_other_w3_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_other_w3_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916, 966, 1017, 1068]
private theorem cMF_other_w3_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_other_w3_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_other_w3_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_other_w3_stage0 := by decide +kernel
private theorem rl_other_w3_stage0 : buildRInf 32 1120 200 1 = rIL_other_w3_stage0 := by decide +kernel
private theorem other_w3_stage0_0 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 308 0 0 = (278145, 9688125) := by decide +kernel
private theorem other_w3_stage0_1 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 282 278145 9688125 = (1899765, 70375173) := by decide +kernel
private theorem other_w3_stage0_2 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 256 1899765 70375173 = (5342784, 219157283) := by decide +kernel
private theorem other_w3_stage0_3 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 230 5342784 219157283 = (8452540, 423361179) := by decide +kernel
private theorem other_w3_stage0_4 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 204 8452540 423361179 = (10805176, 638984067) := by decide +kernel
private theorem other_w3_stage0_5 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 178 10805176 638984067 = (12400692, 826655707) := by decide +kernel
private theorem other_w3_stage0_6 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 152 12400692 826655707 = (13239713, 947088480) := by decide +kernel
private theorem other_w3_stage0_7 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 126 13239713 947088480 = (13425335, 978427792) := by decide +kernel
private theorem other_w3_stage0_8 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 100 13425335 978427792 = (13425542, 978468868) := by decide +kernel
private theorem other_w3_stage0_9 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 74 13425542 978468868 = (13425542, 978468868) := by decide +kernel
private theorem other_w3_stage0_10 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 48 13425542 978468868 = (13425542, 978468868) := by decide +kernel
private theorem other_w3_stage0_11 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 26 22 13425542 978468868 = (13425542, 978468868) := by decide +kernel
private theorem other_w3_stage0_12 : pluckerChunk 204 65 65 31 269 32 33 cML_other_w3_stage0 rIL_other_w3_stage0 1120 22 0 13425542 978468868 = (13425542, 978468868) := by decide +kernel
private theorem other_w3_stage0 : pluckerUGFast 204 65 65 31 269 32 = (13425542, 978468868) := by
  apply pluckerUGFast_of_chunk cMF_other_w3_stage0 root_other_w3_stage0 cm_other_w3_stage0 rl_other_w3_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w3_stage0_11]
  exact other_w3_stage0_12
theorem w3_stage0 : skewCheck 651 875 25000 32 ⟨150,204,65,65,31,24,199⟩ = true :=
  skewCheck_of_vals stats_w3_stage0 rank_w3_stage0 other_w3_stage0 ug_w3_stage0 (by decide +kernel)

theorem w3_window_dimensions : windowCheck win704003 = true :=
  windowCheck_of_rows (W := win704003) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w3_window_dimensions

end Koala7000.MiddleBanks
