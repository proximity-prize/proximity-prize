import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell2 : WindowCert :=
  { lo := 501, hi := 650
    ones := ![
    ⟨196, 267, 86, 86, 39, 13, 40156⟩,
    ⟨196, 267, 86, 86, 39, 13, 40156⟩,
    ⟨196, 267, 86, 86, 39, 13, 40156⟩,
    ⟨196, 267, 86, 86, 39, 13, 40156⟩,
    ⟨196, 267, 86, 86, 39, 13, 40156⟩,
    ⟨196, 267, 86, 86, 39, 13, 40156⟩,
    ⟨173, 235, 76, 76, 35, 5, 10920⟩,
    ⟨173, 235, 76, 76, 35, 5, 10920⟩,
    ⟨215, 292, 94, 94, 44, 21, 64335⟩,
    ⟨210, 286, 92, 92, 43, 18, 6273⟩]
    h0 := ⟨124, 168, 54, 54, 24, 3, 137⟩
    h1 := ⟨124, 168, 54, 54, 24, 3, 137⟩
    mI := 0
    skI := ⟨124, 195, 63, 63, 31, 300, 10⟩
    mT := 0
    skT := ⟨124, 195, 63, 63, 31, 300, 10⟩
    mU := 0
    skU := ⟨124, 195, 63, 63, 31, 300, 10⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1179, 1217, 1254, 1290, 1325, 1359, 1392, 1424, 1455, 1485, 1514, 1542, 1569, 1595, 1620, 1644, 1667, 1689, 1710, 1730, 1749, 1767, 1784, 1800, 1815, 1829, 1842, 1854, 1865, 1875, 1884, 1892, 1899, 1905, 1910, 1914, 1917, 1919]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797, 1843, 1889]
private theorem hMF_o4 : cFastB 86 86 39 353 86 86 = 1920 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1920 = 43 := by decide +kernel
private theorem hML_o4 : buildCMid 86 86 39 353 (nmin (267 + 1) 86) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 13 1920 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 267 86 86 39 = (432000, 66647840, 23977180) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 196 86 86 39 80 188 0 = 1087316 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 196 86 86 39 80 108 1087316 = 9064835 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 196 86 86 39 80 28 9064835 = 23764250 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 196 86 86 39 28 0 23764250 = 24477795 := by decide +kernel
private theorem hTR_o4 : triRankFastB 196 267 86 86 39 = 24477795 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 80 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 188 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 399 0 0 = (1406951, 23919453) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 359 1406951 23919453 = (9837991, 200873523) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 319 9837991 200873523 = (24357422, 694627976) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 279 24357422 694627976 = (36266079, 1518979756) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 239 36266079 1518979756 = (45107679, 2481658556) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 199 45107679 2481658556 = (50877279, 3337585356) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 159 50877279 3337585356 = (53602439, 3846617845) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 119 53602439 3846617845 = (54070149, 3950682591) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 79 54070149 3950682591 = (54070149, 3950682591) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 40 39 54070149 3950682591 = (54070149, 3950682591) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 267 86 86 39 353 13 43 cML_o4 rIL_o4 1920 39 0 54070149 3950682591 = (54070149, 3950682591) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 267 86 86 39 353 13 = (54070149, 3950682591) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 86 + 353 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 4) = true := by
  change rowCheck 501 650 1 ⟨196, 267, 86, 86, 39, 13, 40156⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476]
private theorem hMF_o6 : cFastB 76 76 35 311 76 76 = 1512 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 76 76 35 311 (nmin (235 + 1) 76) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1512 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 235 76 76 35 = (299376, 40672170, 14691600) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 173 76 76 35 80 156 0 = 1005705 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 173 76 76 35 80 76 1005705 = 8142852 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 173 76 76 35 76 0 8142852 = 15029130 := by decide +kernel
private theorem hTR_o6 : triRankFastB 173 235 76 76 35 = 15029130 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 347 0 0 = (1264151, 11382509) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 307 1264151 11382509 = (8703791, 108825669) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 267 8703791 108825669 = (18905106, 404917957) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 227 18905106 404917957 = (26939740, 919219635) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 187 26939740 919219635 = (32558940, 1500371235) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 147 32558940 1500371235 = (35759550, 1955389829) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 107 35759550 1955389829 = (36767180, 2135334479) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 67 36767180 2135334479 = (36802796, 2142895539) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 40 27 36802796 2142895539 = (36802796, 2142895539) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 235 76 76 35 311 5 38 cML_o6 rIL_o6 1512 27 0 36802796 2142895539 = (36802796, 2142895539) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 235 76 76 35 311 5 = (36802796, 2142895539) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 76 + 311 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 6) = true := by
  change rowCheck 501 650 1 ⟨173, 235, 76, 76, 35, 5, 10920⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947, 988, 1029, 1071, 1113, 1156, 1199, 1243, 1287, 1332, 1377, 1423, 1469, 1516, 1563, 1611, 1659, 1708, 1757, 1807, 1857, 1908, 1959, 2011, 2063, 2116, 2169, 2223, 2277]
private theorem hMF_o8 : cFastB 94 94 44 386 94 94 = 2295 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 94 94 44 386 (nmin (292 + 1) 94) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 21 2295 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 292 94 94 44 = (564570, 95252445, 34336710) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 215 94 94 44 80 213 0 = 1209523 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 215 94 94 44 80 133 1209523 = 10009154 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 215 94 94 44 80 53 10009154 = 30624767 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 215 94 94 44 53 0 30624767 = 35221704 := by decide +kernel
private theorem hTR_o8 : triRankFastB 215 292 94 94 44 = 35221704 := by
  apply triRankFastB_of_chunk
  rw [show 292 + 1 = 80 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 213 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 440 0 0 = (1508101, 37701074) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 400 1508101 37701074 = (10604691, 301274364) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 360 10604691 301274364 = (28724384, 1012222798) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 320 28724384 1012222798 = (44516362, 2173702302) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 280 44516362 2173702302 = (56641102, 3548011242) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 240 56641102 3548011242 = (65093842, 4842107382) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 200 65093842 4842107382 = (69874992, 5762309894) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 160 69874992 5762309894 = (71319871, 6095475550) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 120 71319871 6095475550 = (71365345, 6107639087) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 80 71365345 6107639087 = (71365345, 6107639087) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 40 71365345 6107639087 = (71365345, 6107639087) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 292 94 94 44 386 21 47 cML_o8 rIL_o8 2295 40 0 71365345 6107639087 = (71365345, 6107639087) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 292 94 94 44 386 21 = (71365345, 6107639087) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 94 + 386 = 40 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 440 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 8) = true := by
  change rowCheck 501 650 1 ⟨215, 292, 94, 94, 44, 21, 64335⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087, 1127, 1168, 1209, 1251, 1293, 1336, 1379, 1423, 1467, 1512, 1557, 1603, 1649, 1696, 1743, 1791, 1839, 1888, 1937, 1987, 2037, 2088, 2139, 2191]
private theorem hMF_o9 : cFastB 92 92 43 378 92 92 = 2200 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem hML_o9 : buildCMid 92 92 43 378 (nmin (286 + 1) 92) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 18 2200 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 286 92 92 43 = (530200, 87606750, 31555810) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 210 92 92 43 80 207 0 = 1157572 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 210 92 92 43 80 127 1157572 = 9690886 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 210 92 92 43 80 47 9690886 = 28962528 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 210 92 92 43 47 0 28962528 = 32194295 := by decide +kernel
private theorem hTR_o9 : triRankFastB 210 286 92 92 43 = 32194295 := by
  apply triRankFastB_of_chunk
  rw [show 286 + 1 = 80 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 207 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 430 0 0 = (1490251, 32784554) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 390 1490251 32784554 = (10469391, 266037324) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 350 10469391 266037324 = (27820247, 904124211) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 310 27820247 904124211 = (42725956, 1964025059) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 270 42725956 1964025059 = (54118316, 3226801779) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 230 54118316 3226801779 = (61990676, 4411847299) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 190 61990676 4411847299 = (66344332, 5237820867) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 150 66344332 5237820867 = (67580012, 5518833438) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 110 67580012 5518833438 = (67609176, 5526538597) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 70 67609176 5526538597 = (67609176, 5526538597) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 40 30 67609176 5526538597 = (67609176, 5526538597) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 286 92 92 43 378 18 46 cML_o9 rIL_o9 2200 30 0 67609176 5526538597 = (67609176, 5526538597) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 286 92 92 43 378 18 = (67609176, 5526538597) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 92 + 378 = 40 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 430 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  exact hPK_o9_11
private theorem row_o9_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 9) = true := by
  change rowCheck 501 650 1 ⟨210, 286, 92, 92, 43, 18, 6273⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_h0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766]
private theorem hMF_h0 : cFastB 54 54 24 222 54 54 = 775 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_h0 : buildCMid 54 54 24 222 (nmin (168 + 1) 54) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 3 775 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 168 54 54 24 = (110050, 10678725, 3820450) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 124 54 54 24 80 89 0 = 738304 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 124 54 54 24 80 9 738304 = 3967724 := by decide +kernel
private theorem hTR_h0_2 : triRankChunk 124 54 54 24 9 0 3967724 = 3987194 := by decide +kernel
private theorem hTR_h0 : triRankFastB 124 168 54 54 24 = 3987194 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_1]
  exact hTR_h0_2
private theorem hPK_h0_0 : pluckerChunk 168 54 54 24 222 3 27 cML_h0 rIL_h0 775 40 236 0 0 = (877401, 6157422) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 168 54 54 24 222 3 27 cML_h0 rIL_h0 775 40 196 877401 6157422 = (4519556, 59809839) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 168 54 54 24 222 3 27 cML_h0 rIL_h0 775 40 156 4519556 59809839 = (7500259, 192152833) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 168 54 54 24 222 3 27 cML_h0 rIL_h0 775 40 116 7500259 192152833 = (9245359, 337210133) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 168 54 54 24 222 3 27 cML_h0 rIL_h0 775 40 76 9245359 337210133 = (9803328, 403628643) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 168 54 54 24 222 3 27 cML_h0 rIL_h0 775 40 36 9803328 403628643 = (9816229, 405575033) := by decide +kernel
private theorem hPK_h0_6 : pluckerChunk 168 54 54 24 222 3 27 cML_h0 rIL_h0 775 36 0 9816229 405575033 = (9816229, 405575033) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 168 54 54 24 222 3 = (9816229, 405575033) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 54 + 222 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_5]
  exact hPK_h0_6
private theorem row_h0_ok : rowCheck cell2.lo cell2.hi 2 (cell2.h0) = true := by
  change rowCheck 501 650 2 ⟨124, 168, 54, 54, 24, 3, 137⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window2_ok : windowCheck cell2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o6_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 591, 621, 650, 678, 705, 731, 756, 780, 803, 825, 846, 866, 885, 903, 920, 936, 951, 965, 978, 990, 1001, 1011, 1020, 1028, 1035, 1041, 1046, 1050, 1053, 1055]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913, 962, 1012]
private theorem hMF_z0 : cFastB 63 63 31 258 63 63 = 1056 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1056 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 63 63 31 258 (nmin (195 + 1) 63) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 31 1056 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 281 0 0 = (871451, 30516561) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 241 871451 30516561 = (5149149, 211874380) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 201 5149149 211874380 = (8910469, 492093980) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 161 8910469 492093980 = (10982189, 727695979) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 121 10982189 727695979 = (11469270, 800554809) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 81 11469270 800554809 = (11469314, 800563239) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 41 11469314 800563239 = (11469314, 800563239) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 40 1 11469314 800563239 = (11469314, 800563239) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 195 63 63 31 258 31 32 cML_z0 rIL_z0 1056 1 0 11469314 800563239 = (11469314, 800563239) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 195 63 63 31 258 31 = (11469314, 800563239) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 63 + 258 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 591, 621, 650, 678, 705, 731, 756, 780, 803, 825, 846, 866, 885, 903, 920, 936, 951, 965, 978, 990, 1001, 1011, 1020, 1028, 1035, 1041, 1046, 1050, 1053, 1055]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047]
private theorem hMF_v0 : cFastB 63 63 31 258 63 63 = 1056 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1056 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 63 63 31 258 (nmin (195 + 1) 63) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 18 1056 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 195 63 63 31 = (173712, 19580000, 7081184) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 143 63 63 31 80 116 0 = 835800 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 143 63 63 31 80 36 835800 = 6198304 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 143 63 63 31 36 0 6198304 = 7179947 := by decide +kernel
private theorem hTR_v0 : triRankFastB 143 195 63 63 31 = 7179947 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 281 0 0 = (948801, 20887305) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 241 948801 20887305 = (5689423, 158135144) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 201 5689423 158135144 = (10061236, 420699921) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 161 10061236 420699921 = (12743556, 687485081) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 121 12743556 687485081 = (13753751, 825971466) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 81 13753751 825971466 = (13797761, 833497016) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 41 13797761 833497016 = (13797761, 833497016) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 40 1 13797761 833497016 = (13797761, 833497016) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 195 63 63 31 258 18 32 cML_v0 rIL_v0 1056 1 0 13797761 833497016 = (13797761, 833497016) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 195 63 63 31 258 18 = (13797761, 833497016) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 63 + 258 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof2stage0 :
    skewCheck cell2.lo cell2.hi 25000 31 ⟨143, 195, 63, 63, 31, 18, 204⟩ = true := by
  change skewCheck 501 650 25000 31 ⟨143, 195, 63, 63, 31, 18, 204⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

end Koala7039
