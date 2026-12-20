import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell1 : WindowCert :=
  { lo := 391, hi := 500
    ones := ![
    ⟨183, 249, 80, 80, 38, 14, 51441⟩,
    ⟨183, 249, 80, 80, 38, 14, 51441⟩,
    ⟨183, 249, 80, 80, 38, 14, 51441⟩,
    ⟨183, 249, 80, 80, 38, 14, 51441⟩,
    ⟨183, 249, 80, 80, 38, 14, 51441⟩,
    ⟨183, 249, 80, 80, 38, 14, 51441⟩,
    ⟨165, 224, 72, 72, 33, 5, 24766⟩,
    ⟨165, 224, 72, 72, 33, 5, 24766⟩,
    ⟨196, 267, 86, 86, 40, 22, 55424⟩,
    ⟨180, 245, 79, 79, 36, 11, 3212⟩]
    h0 := ⟨128, 174, 56, 56, 26, 3, 134⟩
    h1 := ⟨128, 174, 56, 56, 26, 3, 134⟩
    mI := 0
    skI := ⟨128, 202, 69, 69, 32, 300, 10⟩
    mT := 0
    skT := ⟨128, 202, 69, 69, 32, 300, 10⟩
    mU := 0
    skU := ⟨128, 202, 69, 69, 32, 300, 10⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 974, 1011, 1047, 1082, 1116, 1149, 1181, 1212, 1242, 1271, 1299, 1326, 1352, 1377, 1401, 1424, 1446, 1467, 1487, 1506, 1524, 1541, 1557, 1572, 1586, 1599, 1611, 1622, 1632, 1641, 1649, 1656, 1662, 1667, 1671, 1674, 1676]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665]
private theorem hMF_o4 : cFastB 80 80 38 329 80 80 = 1677 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1677 = 40 := by decide +kernel
private theorem hML_o4 : buildCMid 80 80 38 329 (nmin (249 + 1) 80) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 14 1677 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 249 80 80 38 = (352170, 50653226, 18232552) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 183 80 80 38 80 170 0 = 1028558 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 183 80 80 38 80 90 1028558 = 8502923 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 183 80 80 38 80 10 8502923 = 18635712 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 183 80 80 38 10 0 18635712 = 18674487 := by decide +kernel
private theorem hTR_o4 : triRankFastB 183 249 80 80 38 = 18674487 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 80 + 170 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 170 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 369 0 0 = (1293901, 23294563) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 329 1293901 23294563 = (8980464, 192458563) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 289 8980464 192458563 = (20413361, 641021545) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 249 20413361 641021545 = (29278234, 1323821209) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 209 29278234 1323821209 = (35459974, 2045008469) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 169 35459974 2045008469 = (38958553, 2589941409) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 129 38958553 2589941409 = (39994183, 2789624437) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 89 39994183 2789624437 = (40019479, 2795395571) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 49 40019479 2795395571 = (40019479, 2795395571) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 40 9 40019479 2795395571 = (40019479, 2795395571) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 249 80 80 38 329 14 40 cML_o4 rIL_o4 1677 9 0 40019479 2795395571 = (40019479, 2795395571) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 249 80 80 38 329 14 = (40019479, 2795395571) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 80 + 329 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 4) = true := by
  change rowCheck 391 500 1 ⟨183, 249, 80, 80, 38, 14, 51441⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o6 : cFastB 72 72 33 296 72 72 = 1360 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 72 33 296 (nmin (224 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1360 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 224 72 72 33 = (257040, 33259140, 11945475) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 165 72 72 33 80 145 0 = 947748 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 165 72 72 33 80 65 947748 = 7633906 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 165 72 72 33 65 0 7633906 = 12333840 := by decide +kernel
private theorem hTR_o6 : triRankFastB 165 224 72 72 33 = 12333840 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 328 0 0 = (1198701, 10795230) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 288 1198701 10795230 = (8063036, 102620831) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 248 8063036 102620831 = (16581524, 374635054) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 208 16581524 374635054 = (23072776, 818723464) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 168 23072776 818723464 = (27388496, 1283795864) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 128 27388496 1283795864 = (29537991, 1597465235) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 88 29537991 1597465235 = (29962291, 1674085351) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 48 29962291 1674085351 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 40 8 29962436 1674117132 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 224 72 72 33 296 5 36 cML_o6 rIL_o6 1360 8 0 29962436 1674117132 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 224 72 72 33 296 5 = (29962436, 1674117132) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 6) = true := by
  change rowCheck 391 500 1 ⟨165, 224, 72, 72, 33, 5, 24766⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o7 : cFastB 72 72 33 296 72 72 = 1360 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 33 296 (nmin (224 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 5 1360 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 224 72 72 33 = (257040, 33259140, 11945475) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 165 72 72 33 80 145 0 = 947748 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 165 72 72 33 80 65 947748 = 7633906 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 165 72 72 33 65 0 7633906 = 12333840 := by decide +kernel
private theorem hTR_o7 : triRankFastB 165 224 72 72 33 = 12333840 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 328 0 0 = (1198701, 10795230) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 288 1198701 10795230 = (8063036, 102620831) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 248 8063036 102620831 = (16581524, 374635054) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 208 16581524 374635054 = (23072776, 818723464) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 168 23072776 818723464 = (27388496, 1283795864) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 128 27388496 1283795864 = (29537991, 1597465235) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 88 29537991 1597465235 = (29962291, 1674085351) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 48 29962291 1674085351 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 40 8 29962436 1674117132 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 224 72 72 33 296 5 36 cML_o7 rIL_o7 1360 8 0 29962436 1674117132 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 224 72 72 33 296 5 = (29962436, 1674117132) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 7) = true := by
  change rowCheck 391 500 1 ⟨165, 224, 72, 72, 33, 5, 24766⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842, 1893]
private theorem hMF_o8 : cFastB 86 86 40 353 86 86 = 1927 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 86 86 40 353 (nmin (267 + 1) 86) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 22 1927 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 267 86 86 40 = (433575, 66891951, 24107877) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 196 86 86 40 80 188 0 = 1091544 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 196 86 86 40 80 108 1091544 = 9098043 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 196 86 86 40 80 28 9098043 = 23852527 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 196 86 86 40 28 0 23852527 = 24566072 := by decide +kernel
private theorem hTR_o8 : triRankFastB 196 267 86 86 40 = 24566072 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 80 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 188 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 399 0 0 = (1353401, 35191161) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 359 1353401 35191161 = (9432091, 277522941) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 319 9432091 277522941 = (23166269, 893714298) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 279 23166269 893714298 = (34077488, 1798453977) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 239 34077488 1798453977 = (41905508, 2759043137) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 199 41905508 2759043137 = (46650328, 3528825897) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 159 46650328 3528825897 = (48404736, 3880704216) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 119 48404736 3880704216 = (48512504, 3906184495) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 79 48512504 3906184495 = (48512504, 3906184495) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 40 39 48512504 3906184495 = (48512504, 3906184495) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 267 86 86 40 353 22 43 cML_o8 rIL_o8 1927 39 0 48512504 3906184495 = (48512504, 3906184495) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 267 86 86 40 353 22 = (48512504, 3906184495) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 86 + 353 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 8) = true := by
  change rowCheck 391 500 1 ⟨196, 267, 86, 86, 40, 22, 55424⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 998, 1033, 1067, 1100, 1132, 1163, 1193, 1222, 1250, 1277, 1303, 1328, 1352, 1375, 1397, 1418, 1438, 1457, 1475, 1492, 1508, 1523, 1537, 1550, 1562, 1573, 1583, 1592, 1600, 1607, 1613, 1618, 1622, 1625, 1627]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608]
private theorem hMF_o9 : cFastB 79 79 36 324 79 79 = 1628 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1628 = 40 := by decide +kernel
private theorem hML_o9 : buildCMid 79 79 36 324 (nmin (245 + 1) 79) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 11 1628 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 245 79 79 36 = (336182, 47597836, 17140324) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 180 79 79 36 80 166 0 = 1018308 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 180 79 79 36 80 86 1018308 = 8379572 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 180 79 79 36 80 6 8379572 = 17507666 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 180 79 79 36 6 0 17507666 = 17517536 := by decide +kernel
private theorem hTR_o9 : triRankFastB 180 245 79 79 36 = 17517536 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 363 0 0 = (1287951, 19323771) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 323 1287951 19323771 = (8928950, 164684078) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 283 8928950 164684078 = (20010722, 563733306) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 243 20010722 563733306 = (28643997, 1193988245) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 203 28643997 1193988245 = (34672917, 1872806045) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 163 34672917 1872806045 = (38097118, 2391868087) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 123 38097118 2391868087 = (39137293, 2587911289) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 83 39137293 2587911289 = (39167537, 2594661271) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 43 39167537 2594661271 = (39167537, 2594661271) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 40 3 39167537 2594661271 = (39167537, 2594661271) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 245 79 79 36 324 11 40 cML_o9 rIL_o9 1628 3 0 39167537 2594661271 = (39167537, 2594661271) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 245 79 79 36 324 11 = (39167537, 2594661271) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 79 + 324 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 9) = true := by
  change rowCheck 391 500 1 ⟨180, 245, 79, 79, 36, 11, 3212⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_h0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_h0 : cFastB 56 56 26 230 56 56 = 837 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_h0 : buildCMid 56 56 26 230 (nmin (174 + 1) 56) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 3 837 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 174 56 56 26 = (123039, 12368070, 4445289) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 128 56 56 26 80 95 0 = 757182 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 128 56 56 26 80 15 757182 = 4498394 := by decide +kernel
private theorem hTR_h0_2 : triRankChunk 128 56 56 26 15 0 4498394 = 4578294 := by decide +kernel
private theorem hTR_h0 : triRankFastB 128 174 56 56 26 = 4578294 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_1]
  exact hTR_h0_2
private theorem hPK_h0_0 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 40 246 0 0 = (913101, 6406356) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 40 206 913101 6406356 = (4933425, 62882532) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 40 166 4933425 62882532 = (8396967, 209123102) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 40 126 8396967 209123102 = (10529987, 381830142) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 40 86 10529987 381830142 = (11350462, 478478119) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 40 46 11350462 478478119 = (11400523, 485955741) := by decide +kernel
private theorem hPK_h0_6 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 40 6 11400523 485955741 = (11400523, 485955741) := by decide +kernel
private theorem hPK_h0_7 : pluckerChunk 174 56 56 26 230 3 28 cML_h0 rIL_h0 837 6 0 11400523 485955741 = (11400523, 485955741) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 174 56 56 26 230 3 = (11400523, 485955741) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_6]
  exact hPK_h0_7
private theorem row_h0_ok : rowCheck cell1.lo cell1.hi 2 (cell1.h0) = true := by
  change rowCheck 391 500 2 ⟨128, 174, 56, 56, 26, 3, 134⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window1_ok : windowCheck cell1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 559, 589, 618, 646, 673, 699, 724, 748, 771, 793, 814, 834, 853, 871, 888, 904, 919, 933, 946, 958, 969, 979, 988, 996, 1003, 1009, 1014, 1018, 1021, 1023]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913, 962, 1012]
private theorem hMF_z0 : cFastB 62 62 31 257 62 62 = 1024 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1024 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 62 62 31 257 (nmin (195 + 1) 62) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 31 1024 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 40 279 0 0 = (871451, 30516561) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 40 239 871451 30516561 = (5078157, 210354850) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 40 199 5078157 210354850 = (8709557, 484048090) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 40 159 8709557 484048090 = (10702557, 712381329) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 40 119 10702557 712381329 = (11162118, 781439093) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 40 79 11162118 781439093 = (11162130, 781441412) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 40 39 11162130 781441412 = (11162130, 781441412) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 195 62 62 31 257 31 32 cML_z0 rIL_z0 1024 39 0 11162130 781441412 = (11162130, 781441412) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 195 62 62 31 257 31 = (11162130, 781441412) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 559, 589, 618, 646, 673, 699, 724, 748, 771, 793, 814, 834, 853, 871, 888, 904, 919, 933, 946, 958, 969, 979, 988, 996, 1003, 1009, 1014, 1018, 1021, 1023]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998]
private theorem hMF_v0 : cFastB 62 62 31 257 62 62 = 1024 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1024 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 62 62 31 257 (nmin (195 + 1) 62) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 16 1024 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 195 62 62 31 = (168960, 19005184, 6781808) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 143 62 62 31 80 116 0 = 798794 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 143 62 62 31 80 36 798794 = 6022864 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 143 62 62 31 36 0 6022864 = 7003417 := by decide +kernel
private theorem hTR_v0 : triRankFastB 143 195 62 62 31 = 7003417 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 40 279 0 0 = (960701, 19227381) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 40 239 960701 19227381 = (5696519, 147792564) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 40 199 5696519 147792564 = (10022193, 400515456) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 40 159 10022193 400515456 = (12709673, 663416696) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 40 119 12709673 663416696 = (13770893, 807270250) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 40 79 13770893 807270250 = (13830579, 817359736) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 40 39 13830579 817359736 = (13830579, 817359736) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 195 62 62 31 257 16 32 cML_v0 rIL_v0 1024 39 0 13830579 817359736 = (13830579, 817359736) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 195 62 62 31 257 16 = (13830579, 817359736) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof1stage0 :
    skewCheck cell1.lo cell1.hi 25000 31 ⟨143, 195, 62, 62, 31, 16, 185⟩ = true := by
  change skewCheck 391 500 25000 31 ⟨143, 195, 62, 62, 31, 16, 185⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)


end Koala7039
