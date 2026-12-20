import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704001 : WindowCert :=
  { lo := 349, hi := 500
    ones := ![
    ⟨187,255,82,82,39,14,106992⟩,
    ⟨187,255,82,82,39,14,106992⟩,
    ⟨187,255,82,82,39,14,106992⟩,
    ⟨187,255,82,82,39,14,106992⟩,
    ⟨187,255,82,82,39,14,106992⟩,
    ⟨187,255,82,82,39,14,106992⟩,
    ⟨169,230,75,75,33,5,29918⟩,
    ⟨169,230,75,75,33,5,29918⟩,
    ⟨201,274,88,88,41,22,52765⟩,
    ⟨185,251,82,82,37,11,2792⟩]
    h0 := ⟨130,177,57,57,27,3,144⟩
    h1 := ⟨130,177,57,57,27,3,144⟩
    mI := 0
    skI := ⟨128,202,69,69,32,300,10⟩
    mT := 0
    skT := ⟨128,202,69,69,32,300,10⟩
    mU := 0
    skU := ⟨128,202,69,69,32,300,10⟩
  }

private theorem stats_r0 : triStatsFast 255 82 82 39 = (378400, 55744040, 20082980) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 187 82 82 39 70 186 0 = 689432 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 187 82 82 39 70 116 689432 = 5789935 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 187 82 82 39 70 46 5789935 = 17795399 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 187 82 82 39 46 0 17795399 = 20437420 := by decide +kernel
private theorem rank_r0 : triRankFastB 187 255 82 82 39 = 20437420 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 70 + 186 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 186 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1019, 1057, 1094, 1130, 1165, 1199, 1232, 1264, 1295, 1325, 1354, 1382, 1409, 1435, 1460, 1484, 1507, 1529, 1550, 1570, 1589, 1607, 1624, 1640, 1655, 1669, 1682, 1694, 1705, 1715, 1724, 1732, 1739, 1745, 1750, 1754, 1757, 1759]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755]
private theorem cMF_ug_r0 : cFastB 82 82 39 337 82 82 = 1760 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1760 = 41 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 82 82 39 337 (nmin (255 + 1) 82) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 14 1760 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 393 0 0 = (397446, 6687414) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 367 397446 6687414 = (2779722, 52871883) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 341 2779722 52871883 = (8625409, 183311578) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 315 8625409 183311578 = (16997788, 440913208) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 289 16997788 440913208 = (24410020, 832874074) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 263 24410020 832874074 = (30646510, 1322284814) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 237 30646510 1322284814 = (35693240, 1849260874) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 211 35693240 1849260874 = (39550210, 2351934734) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 185 39550210 2351934734 = (42217420, 2768438874) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 159 42217420 2768438874 = (43703000, 3038446124) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 133 43703000 3038446124 = (44202889, 3142030814) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 107 44202889 3142030814 = (44239030, 3150418451) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 81 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 55 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 29 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 26 3 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 255 82 82 39 337 14 41 cML_ug_r0 rIL_ug_r0 1760 3 0 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 255 82 82 39 337 14 = (44239030, 3150418451) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 82 + 337 = 26 + 393 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 393 = 26 + 367 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 367 = 26 + 341 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 341 = 26 + 315 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 315 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 349 500 1 ⟨187,255,82,82,39,14,106992⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 230 75 75 33 = (282897, 37654541, 13644115) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 169 75 75 33 70 161 0 = 663319 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 169 75 75 33 70 91 663319 = 5405543 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 169 75 75 33 70 21 5405543 = 13548081 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 169 75 75 33 21 0 13548081 = 13820815 := by decide +kernel
private theorem rank_r6 : triRankFastB 169 230 75 75 33 = 13820815 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  exact rank_r6_3
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 934, 966, 997, 1027, 1056, 1084, 1111, 1137, 1162, 1186, 1209, 1231, 1252, 1272, 1291, 1309, 1326, 1342, 1357, 1371, 1384, 1396, 1407, 1417, 1426, 1434, 1441, 1447, 1452, 1456, 1459, 1461]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem cMF_ug_r6 : cFastB 75 75 33 305 75 75 = 1462 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 1462 = 38 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 75 75 33 305 (nmin (230 + 1) 75) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 5 1462 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 354 0 0 = (369782, 2894240) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 328 369782 2894240 = (2575674, 25820097) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 302 2575674 25820097 = (7913980, 97533324) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 276 7913980 97533324 = (14379230, 249484682) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 250 14379230 249484682 = (20055303, 498192622) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 224 20055303 498192622 = (24771711, 822781745) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 198 24771711 822781745 = (28499877, 1175686128) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 172 28499877 1175686128 = (31239731, 1505520659) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 146 31239731 1505520659 = (32991678, 1760957893) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 120 32991678 1760957893 = (33816827, 1901764343) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 94 33816827 1901764343 = (33999776, 1937438638) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 68 33999776 1937438638 = (34000907, 1937688720) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 42 34000907 1937688720 = (34000907, 1937688720) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 26 16 34000907 1937688720 = (34000907, 1937688720) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 230 75 75 33 305 5 38 cML_ug_r6 rIL_ug_r6 1462 16 0 34000907 1937688720 = (34000907, 1937688720) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 230 75 75 33 305 5 = (34000907, 1937688720) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 75 + 305 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  exact ug_r6_14
private theorem r6 : rowCheck 349 500 1 ⟨169,230,75,75,33,5,29918⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r8 : triStatsFast 274 88 88 41 = (465696, 73704120, 26503533) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 201 88 88 41 70 205 0 = 731303 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 201 88 88 41 70 135 731303 = 6151568 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 201 88 88 41 70 65 6151568 = 20179284 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 201 88 88 41 65 0 20179284 = 27044370 := by decide +kernel
private theorem rank_r8 : triRankFastB 201 274 88 88 41 = 27044370 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 70 + 205 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 205 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  exact rank_r8_3
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842, 1893, 1945, 1997]
private theorem cMF_ug_r8 : cFastB 88 88 41 362 88 88 = 2016 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 88 88 41 362 (nmin (274 + 1) 88) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 22 2016 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 424 0 0 = (416465, 10338915) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 398 416465 10338915 = (2920005, 78893043) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 372 2920005 78893043 = (9085869, 265729251) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 346 9085869 265729251 = (18881290, 625696750) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 320 18881290 625696750 = (27918719, 1155590994) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 294 27918719 1155590994 = (35601355, 1804419460) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 268 35601355 1804419460 = (41921175, 2502501286) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 242 41921175 2502501286 = (46878179, 3178970040) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 216 46878179 3178970040 = (50472367, 3762959290) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 190 50472367 3762959290 = (52703995, 4183646929) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 164 52703995 4183646929 = (53655101, 4387826406) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 138 53655101 4387826406 = (53805784, 4424091202) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 112 53805784 4424091202 = (53805784, 4424091202) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 86 53805784 4424091202 = (53805784, 4424091202) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 60 53805784 4424091202 = (53805784, 4424091202) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 34 53805784 4424091202 = (53805784, 4424091202) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 26 8 53805784 4424091202 = (53805784, 4424091202) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 274 88 88 41 362 22 44 cML_ug_r8 rIL_ug_r8 2016 8 0 53805784 4424091202 = (53805784, 4424091202) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 274 88 88 41 362 22 = (53805784, 4424091202) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 88 + 362 = 26 + 424 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 424 = 26 + 398 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 398 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  exact ug_r8_17
private theorem r8 : rowCheck 349 500 1 ⟨201,274,88,88,41,22,52765⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 251 82 82 37 = (368828, 53589747, 19498655) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 185 82 82 37 70 182 0 = 745440 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 185 82 82 37 70 112 745440 = 6003231 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 185 82 82 37 70 42 6003231 = 17750311 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 185 82 82 37 42 0 17750311 = 19790303 := by decide +kernel
private theorem rank_r9 : triRankFastB 185 251 82 82 37 = 19790303 := by
  apply triRankFastB_of_chunk
  rw [show 251 + 1 = 70 + 182 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 182 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  exact rank_r9_3
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1082, 1118, 1153, 1187, 1220, 1252, 1283, 1313, 1342, 1370, 1397, 1423, 1448, 1472, 1495, 1517, 1538, 1558, 1577, 1595, 1612, 1628, 1643, 1657, 1670, 1682, 1693, 1703, 1712, 1720, 1727, 1733, 1738, 1742, 1745, 1747]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738]
private theorem cMF_ug_r9 : cFastB 82 82 37 333 82 82 = 1748 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 1748 = 41 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 82 82 37 333 (nmin (251 + 1) 82) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 11 1748 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 389 0 0 = (395717, 5471192) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 363 395717 5471192 = (2766969, 44329056) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 337 2766969 44329056 = (8582908, 156675690) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 311 8582908 156675690 = (16876522, 383485986) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 285 16876522 383485986 = (24268553, 739660778) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 259 24268553 739660778 = (30509216, 1197389323) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 233 30509216 1197389323 = (35568296, 1699577971) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 207 35568296 1699577971 = (39445728, 2184788203) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 181 39445728 2184788203 = (42141512, 2591574323) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 155 42141512 2591574323 = (43665438, 2860318021) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 129 43665438 2860318021 = (44209072, 2969914647) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 103 44209072 2969914647 = (44258447, 2981081849) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 77 44258447 2981081849 = (44258447, 2981081849) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 51 44258447 2981081849 = (44258447, 2981081849) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 26 25 44258447 2981081849 = (44258447, 2981081849) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 251 82 82 37 333 11 41 cML_ug_r9 rIL_ug_r9 1748 25 0 44258447 2981081849 = (44258447, 2981081849) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 251 82 82 37 333 11 = (44258447, 2981081849) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 82 + 333 = 26 + 389 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 389 = 26 + 363 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 363 = 26 + 337 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 337 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  exact ug_r9_15
private theorem r9 : rowCheck 349 500 1 ⟨185,251,82,82,37,11,2792⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 177 57 57 27 = (129766, 13270418, 4777822) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 130 57 57 27 70 108 0 = 509164 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 130 57 57 27 70 38 509164 = 3910970 := by decide +kernel
private theorem rank_r10_2 : triRankChunk 130 57 57 27 38 0 3910970 = 4892307 := by decide +kernel
private theorem rank_r10 : triRankFastB 130 177 57 57 27 = 4892307 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_r10_1]
  exact rank_r10_2
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem cMF_ug_r10 : cFastB 57 57 27 234 57 57 = 868 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 57 57 27 234 (nmin (177 + 1) 57) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 3 868 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 265 0 0 = (281603, 1642024) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 239 281603 1642024 = (1925271, 15485262) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 213 1925271 15485262 = (4919781, 59286513) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 187 4919781 59286513 = (7531308, 146267449) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 161 7531308 146267449 = (9571449, 265214742) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 135 9571449 265214742 = (11024823, 387271560) := by decide +kernel
private theorem ug_r10_6 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 109 11024823 387271560 = (11891670, 481955920) := by decide +kernel
private theorem ug_r10_7 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 83 11891670 481955920 = (12218828, 525594641) := by decide +kernel
private theorem ug_r10_8 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 57 12218828 525594641 = (12247949, 530127677) := by decide +kernel
private theorem ug_r10_9 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 31 12247949 530127677 = (12247949, 530127677) := by decide +kernel
private theorem ug_r10_10 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 26 5 12247949 530127677 = (12247949, 530127677) := by decide +kernel
private theorem ug_r10_11 : pluckerChunk 177 57 57 27 234 3 29 cML_ug_r10 rIL_ug_r10 868 5 0 12247949 530127677 = (12247949, 530127677) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 177 57 57 27 234 3 = (12247949, 530127677) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 57 + 234 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_5]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_6]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_7]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_8]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_9]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_10]
  exact ug_r10_11
private theorem r10 : rowCheck 349 500 2 ⟨130,177,57,57,27,3,144⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_first_stage0 : triStatsFast 198 64 64 30 = (181195, 20738690, 7490375) := by decide +kernel
private theorem rank_first_stage0_0 : triRankChunk 146 64 64 30 70 129 0 = 581569 := by decide +kernel
private theorem rank_first_stage0_1 : triRankChunk 146 64 64 30 70 59 581569 = 4641585 := by decide +kernel
private theorem rank_first_stage0_2 : triRankChunk 146 64 64 30 59 0 4641585 = 7702125 := by decide +kernel
private theorem rank_first_stage0 : triRankFastB 146 198 64 64 30 = 7702125 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_first_stage0_0]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_first_stage0_1]
  exact rank_first_stage0_2
private def cML_ug_first_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_ug_first_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947, 985, 1023, 1062]
private theorem cMF_ug_first_stage0 : cFastB 64 64 30 262 64 64 = 1085 := by decide +kernel
private theorem root_ug_first_stage0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem cm_ug_first_stage0 : buildCMid 64 64 30 262 (nmin (198 + 1) 64) 0 = cML_ug_first_stage0 := by decide +kernel
private theorem rl_ug_first_stage0 : buildRInf 17 1085 200 1 = rIL_ug_first_stage0 := by decide +kernel
private theorem ug_first_stage0_0 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 300 0 0 = (293706, 5824272) := by decide +kernel
private theorem ug_first_stage0_1 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 274 293706 5824272 = (2014542, 44400309) := by decide +kernel
private theorem ug_first_stage0_2 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 248 2014542 44400309 = (5640302, 146217488) := by decide +kernel
private theorem ug_first_stage0_3 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 222 5640302 146217488 = (8946423, 310285919) := by decide +kernel
private theorem ug_first_stage0_4 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 196 8946423 310285919 = (11519942, 504672475) := by decide +kernel
private theorem ug_first_stage0_5 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 170 11519942 504672475 = (13360001, 691324239) := by decide +kernel
private theorem ug_first_stage0_6 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 144 13360001 691324239 = (14466600, 832101165) := by decide +kernel
private theorem ug_first_stage0_7 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 118 14466600 832101165 = (14872624, 894026380) := by decide +kernel
private theorem ug_first_stage0_8 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 92 14872624 894026380 = (14900928, 899025715) := by decide +kernel
private theorem ug_first_stage0_9 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 66 14900928 899025715 = (14900928, 899025715) := by decide +kernel
private theorem ug_first_stage0_10 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 40 14900928 899025715 = (14900928, 899025715) := by decide +kernel
private theorem ug_first_stage0_11 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 26 14 14900928 899025715 = (14900928, 899025715) := by decide +kernel
private theorem ug_first_stage0_12 : pluckerChunk 198 64 64 30 262 17 32 cML_ug_first_stage0 rIL_ug_first_stage0 1085 14 0 14900928 899025715 = (14900928, 899025715) := by decide +kernel
private theorem ug_first_stage0 : pluckerUGFast 198 64 64 30 262 17 = (14900928, 899025715) := by
  apply pluckerUGFast_of_chunk cMF_ug_first_stage0 root_ug_first_stage0 cm_ug_first_stage0 rl_ug_first_stage0
  rw [show 64 + 262 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_0]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_1]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_2]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_3]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_4]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_5]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_6]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_7]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_8]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_9]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_10]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_first_stage0_11]
  exact ug_first_stage0_12
private def cML_other_first_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_other_first_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913, 962, 1012, 1062]
private theorem cMF_other_first_stage0 : cFastB 64 64 30 262 64 64 = 1085 := by decide +kernel
private theorem root_other_first_stage0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem cm_other_first_stage0 : buildCMid 64 64 30 262 (nmin (198 + 1) 64) 0 = cML_other_first_stage0 := by decide +kernel
private theorem rl_other_first_stage0 : buildRInf 31 1085 200 1 = rIL_other_first_stage0 := by decide +kernel
private theorem other_first_stage0_0 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 300 0 0 = (269500, 9117660) := by decide +kernel
private theorem other_first_stage0_1 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 274 269500 9117660 = (1836000, 66181803) := by decide +kernel
private theorem other_first_stage0_2 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 248 1836000 66181803 = (5085571, 204742024) := by decide +kernel
private theorem other_first_stage0_3 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 222 5085571 204742024 = (7946078, 392218092) := by decide +kernel
private theorem other_first_stage0_4 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 196 7946078 392218092 = (10073125, 586882744) := by decide +kernel
private theorem other_first_stage0_5 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 170 10073125 586882744 = (11466712, 750596060) := by decide +kernel
private theorem other_first_stage0_6 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 144 11466712 750596060 = (12130003, 845661202) := by decide +kernel
private theorem other_first_stage0_7 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 118 12130003 845661202 = (12229651, 862413312) := by decide +kernel
private theorem other_first_stage0_8 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 92 12229651 862413312 = (12229651, 862413312) := by decide +kernel
private theorem other_first_stage0_9 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 66 12229651 862413312 = (12229651, 862413312) := by decide +kernel
private theorem other_first_stage0_10 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 40 12229651 862413312 = (12229651, 862413312) := by decide +kernel
private theorem other_first_stage0_11 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 26 14 12229651 862413312 = (12229651, 862413312) := by decide +kernel
private theorem other_first_stage0_12 : pluckerChunk 198 64 64 30 262 31 32 cML_other_first_stage0 rIL_other_first_stage0 1085 14 0 12229651 862413312 = (12229651, 862413312) := by decide +kernel
private theorem other_first_stage0 : pluckerUGFast 198 64 64 30 262 31 = (12229651, 862413312) := by
  apply pluckerUGFast_of_chunk cMF_other_first_stage0 root_other_first_stage0 cm_other_first_stage0 rl_other_first_stage0
  rw [show 64 + 262 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_0]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_1]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_2]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_3]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_4]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_5]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_6]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_7]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_8]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_9]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_10]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_first_stage0_11]
  exact other_first_stage0_12
theorem first_stage0 : skewCheck 349 500 25000 31 ⟨146,198,64,64,30,17,197⟩ = true :=
  skewCheck_of_vals stats_first_stage0 rank_first_stage0 other_first_stage0 ug_first_stage0 (by decide +kernel)

theorem first_window_dimensions : windowCheck win704001 = true :=
  windowCheck_of_rows (W := win704001) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r6 r8 r9 r10 r10

#print axioms first_window_dimensions

end Koala7000.MiddleBanks
