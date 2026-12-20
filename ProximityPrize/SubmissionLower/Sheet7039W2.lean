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
    ⟨192, 261, 84, 84, 38, 13, 32099⟩,
    ⟨192, 261, 84, 84, 38, 13, 32099⟩,
    ⟨192, 261, 84, 84, 38, 13, 32099⟩,
    ⟨192, 261, 84, 84, 38, 13, 32099⟩,
    ⟨192, 261, 84, 84, 38, 13, 32099⟩,
    ⟨192, 261, 84, 84, 38, 13, 32099⟩,
    ⟨169, 230, 74, 74, 34, 5, 14834⟩,
    ⟨169, 230, 74, 74, 34, 5, 14834⟩,
    ⟨209, 284, 92, 92, 43, 21, 83925⟩,
    ⟨205, 279, 90, 90, 43, 18, 5488⟩]
    h0 := ⟨122, 166, 53, 53, 24, 3, 133⟩
    h1 := ⟨122, 166, 53, 53, 24, 3, 133⟩
    mI := 0
    skI := ⟨122, 202, 69, 69, 32, 300, 10⟩
    mT := 0
    skT := ⟨122, 202, 69, 69, 32, 300, 10⟩
    mU := 0
    skU := ⟨122, 202, 69, 69, 32, 300, 10⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1130, 1167, 1203, 1238, 1272, 1305, 1337, 1368, 1398, 1427, 1455, 1482, 1508, 1533, 1557, 1580, 1602, 1623, 1643, 1662, 1680, 1697, 1713, 1728, 1742, 1755, 1767, 1778, 1788, 1797, 1805, 1812, 1818, 1823, 1827, 1830, 1832]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797]
private theorem hMF_o4 : cFastB 84 84 38 345 84 84 = 1833 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1833 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 84 84 38 345 (nmin (261 + 1) 84) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 13 1833 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 261 84 84 38 = (403260, 60809164, 21855808) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 192 84 84 38 80 182 0 = 1078650 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 192 84 84 38 80 102 1078650 = 8915734 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 192 84 84 38 80 22 8915734 = 22096320 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 192 84 84 38 22 0 22096320 = 22453050 := by decide +kernel
private theorem hTR_o4 : triRankFastB 192 261 84 84 38 = 22453050 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 80 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 182 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 389 0 0 = (1371251, 23313519) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 349 1371251 23313519 = (9566725, 195379430) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 309 9566725 195379430 = (23039373, 669957810) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 269 23039373 669957810 = (33885424, 1443454802) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 229 33885424 1443454802 = (41800804, 2322000062) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 189 41800804 2322000062 = (46783384, 3071247722) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 149 46783384 3071247722 = (48893855, 3469004377) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 109 48893855 3469004377 = (49139223, 3523808166) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 69 49139223 3523808166 = (49139223, 3523808166) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 40 29 49139223 3523808166 = (49139223, 3523808166) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 261 84 84 38 345 13 42 cML_o4 rIL_o4 1833 29 0 49139223 3523808166 = (49139223, 3523808166) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 261 84 84 38 345 13 = (49139223, 3523808166) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 84 + 345 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 4) = true := by
  change rowCheck 501 650 1 ⟨192, 261, 84, 84, 38, 13, 32099⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o6 : cFastB 74 74 34 304 74 74 = 1435 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 74 34 304 (nmin (230 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1435 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 230 74 74 34 = (278390, 36991430, 13300630) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 169 74 74 34 80 151 0 = 958274 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 169 74 74 34 80 71 958274 = 7821945 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 169 74 74 34 71 0 7821945 = 13631800 := by decide +kernel
private theorem hTR_o6 : triRankFastB 169 230 74 74 34 = 13631800 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 338 0 0 = (1234401, 11115564) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 298 1234401 11115564 = (8415881, 106010168) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 258 8415881 106010168 = (17782171, 391095905) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 218 17782171 391095905 = (25048636, 872209753) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 178 25048636 872209753 = (30020656, 1397324133) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 138 30020656 1397324133 = (32699510, 1783408104) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 98 32699510 1783408104 = (33398710, 1909154841) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 58 33398710 1909154841 = (33406760, 1910883296) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 40 18 33406760 1910883296 = (33406760, 1910883296) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 230 74 74 34 304 5 37 cML_o6 rIL_o6 1435 18 0 33406760 1910883296 = (33406760, 1910883296) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 230 74 74 34 304 5 = (33406760, 1910883296) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 6) = true := by
  change rowCheck 501 650 1 ⟨169, 230, 74, 74, 34, 5, 14834⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o7 : cFastB 74 74 34 304 74 74 = 1435 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 74 74 34 304 (nmin (230 + 1) 74) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 5 1435 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 230 74 74 34 = (278390, 36991430, 13300630) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 169 74 74 34 80 151 0 = 958274 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 169 74 74 34 80 71 958274 = 7821945 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 169 74 74 34 71 0 7821945 = 13631800 := by decide +kernel
private theorem hTR_o7 : triRankFastB 169 230 74 74 34 = 13631800 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 338 0 0 = (1234401, 11115564) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 298 1234401 11115564 = (8415881, 106010168) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 258 8415881 106010168 = (17782171, 391095905) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 218 17782171 391095905 = (25048636, 872209753) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 178 25048636 872209753 = (30020656, 1397324133) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 138 30020656 1397324133 = (32699510, 1783408104) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 98 32699510 1783408104 = (33398710, 1909154841) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 58 33398710 1909154841 = (33406760, 1910883296) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 40 18 33406760 1910883296 = (33406760, 1910883296) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 230 74 74 34 304 5 37 cML_o7 rIL_o7 1435 18 0 33406760 1910883296 = (33406760, 1910883296) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 230 74 74 34 304 5 = (33406760, 1910883296) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 7) = true := by
  change rowCheck 501 650 1 ⟨169, 230, 74, 74, 34, 5, 14834⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947, 988, 1029, 1071, 1113, 1156, 1199, 1243, 1287, 1332, 1377, 1423, 1469, 1516, 1563, 1611, 1659, 1708, 1757, 1807, 1857, 1908, 1959, 2011, 2063, 2116, 2169]
private theorem hMF_o8 : cFastB 92 92 43 376 92 92 = 2200 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 43 376 (nmin (284 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 21 2200 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 284 92 92 43 = (525800, 86350550, 31287190) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 209 92 92 43 50 235 0 = 299977 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 209 92 92 43 50 185 299977 = 2362391 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 209 92 92 43 50 135 2362391 = 8124550 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 209 92 92 43 50 85 8124550 = 19061234 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 209 92 92 43 50 35 19061234 = 30407379 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 209 92 92 43 35 0 30407379 = 31833174 := by decide +kernel
private theorem hTR_o8 : triRankFastB 209 284 92 92 43 = 31833174 := by
  apply triRankFastB_of_chunk
  rw [show 284 + 1 = 50 + 235 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 235 = 50 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 185 = 50 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 135 = 50 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 85 = 50 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  exact hTR_o8_5
private theorem hPK_o8_0 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 428 0 0 = (1460501, 36512362) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 388 1460501 36512362 = (10243891, 291064052) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 348 10243891 291064052 = (27133898, 970120770) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 308 27133898 970120770 = (41478044, 2053653641) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 268 41478044 2053653641 = (52304284, 3302509201) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 228 52304284 3302509201 = (59610524, 4435383961) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 188 59610524 4435383961 = (63401984, 5171739641) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 148 63401984 5171739641 = (64256709, 5369740437) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 108 64256709 5369740437 = (64260521, 5370774595) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 68 64260521 5370774595 = (64260521, 5370774595) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 40 28 64260521 5370774595 = (64260521, 5370774595) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 284 92 92 43 376 21 46 cML_o8 rIL_o8 2200 28 0 64260521 5370774595 = (64260521, 5370774595) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 284 92 92 43 376 21 = (64260521, 5370774595) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 376 = 40 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 428 = 40 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 388 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 8) = true := by
  change rowCheck 501 650 1 ⟨209, 284, 92, 92, 43, 21, 83925⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1209, 1251, 1292, 1332, 1371, 1409, 1446, 1482, 1517, 1551, 1584, 1616, 1647, 1677, 1706, 1734, 1761, 1787, 1812, 1836, 1859, 1881, 1902, 1922, 1941, 1959, 1976, 1992, 2007, 2021, 2034, 2046, 2057, 2067, 2076, 2084, 2091, 2097, 2102, 2106, 2109, 2111]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087, 1127, 1168, 1209, 1251, 1293, 1336, 1379, 1423, 1467, 1512, 1557, 1603, 1649, 1696, 1743, 1791, 1839, 1888, 1937, 1987, 2037, 2088]
private theorem hMF_o9 : cFastB 90 90 43 369 90 90 = 2112 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2112 = 45 := by decide +kernel
private theorem hML_o9 : buildCMid 90 90 43 369 (nmin (279 + 1) 90) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 18 2112 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 279 90 90 43 = (496320, 80030896, 28924742) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 205 90 90 43 80 200 0 = 1153001 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 205 90 90 43 80 120 1153001 = 9578780 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 205 90 90 43 80 40 9578780 = 27417335 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 205 90 90 43 40 0 27417335 = 29434945 := by decide +kernel
private theorem hTR_o9 : triRankFastB 205 279 90 90 43 = 29434945 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 419 0 0 = (1448601, 31869381) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 379 1448601 31869381 = (10153691, 258050401) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 339 10153691 258050401 = (26393278, 870970690) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 299 26393278 870970690 = (40027131, 1867107617) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 259 40027131 1867107617 = (50285011, 3024475457) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 219 50285011 3024475457 = (57163691, 4073193697) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 179 57163691 4073193697 = (60671316, 4744588637) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 139 60671316 4744588637 = (61428856, 4917592005) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 99 61428856 4917592005 = (61431121, 4918199037) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 59 61431121 4918199037 = (61431121, 4918199037) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 40 19 61431121 4918199037 = (61431121, 4918199037) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 279 90 90 43 369 18 45 cML_o9 rIL_o9 2112 19 0 61431121 4918199037 = (61431121, 4918199037) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 279 90 90 43 369 18 = (61431121, 4918199037) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 90 + 369 = 40 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 419 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  exact hPK_o9_11
private theorem row_o9_ok : rowCheck cell2.lo cell2.hi 1 (cell2.ones 9) = true := by
  change rowCheck 501 650 1 ⟨205, 279, 90, 90, 43, 18, 5488⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_h0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738]
private theorem hMF_h0 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_h0 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 3 750 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_h0_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_h0 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_1]
  exact hTR_h0_2
private theorem hPK_h0_0 : pluckerChunk 166 53 53 24 219 3 27 cML_h0 rIL_h0 750 40 232 0 0 = (865501, 6074444) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 166 53 53 24 219 3 27 cML_h0 rIL_h0 750 40 192 865501 6074444 = (4369614, 58767115) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 166 53 53 24 219 3 27 cML_h0 rIL_h0 750 40 152 4369614 58767115 = (7177816, 186229794) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 166 53 53 24 219 3 27 cML_h0 rIL_h0 750 40 112 7177816 186229794 = (8789056, 321713494) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 166 53 53 24 219 3 27 cML_h0 rIL_h0 750 40 72 8789056 321713494 = (9265071, 378635516) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 166 53 53 24 219 3 27 cML_h0 rIL_h0 750 40 32 9265071 378635516 = (9271603, 379626909) := by decide +kernel
private theorem hPK_h0_6 : pluckerChunk 166 53 53 24 219 3 27 cML_h0 rIL_h0 750 32 0 9271603 379626909 = (9271603, 379626909) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 166 53 53 24 219 3 = (9271603, 379626909) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_5]
  exact hPK_h0_6
private theorem row_h0_ok : rowCheck cell2.lo cell2.hi 2 (cell2.h0) = true := by
  change rowCheck 501 650 2 ⟨122, 166, 53, 53, 24, 3, 133⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window2_ok : windowCheck cell2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 559, 589, 618, 646, 673, 699, 724, 748, 771, 793, 814, 834, 853, 871, 888, 904, 919, 933, 946, 958, 969, 979, 988, 996, 1003, 1009, 1014, 1018, 1021, 1023]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913, 962, 1012]
private theorem hMF_z0 : cFastB 62 62 31 253 62 62 = 1024 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1024 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 62 62 31 253 (nmin (191 + 1) 62) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 31 1024 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 40 275 0 0 = (847651, 29684205) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 40 235 847651 29684205 = (4919117, 203727510) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 40 195 4919117 203727510 = (8386677, 464912750) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 40 155 8386677 464912750 = (10215837, 674184264) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 40 115 10215837 674184264 = (10566222, 726550680) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 40 75 10566222 726550680 = (10566222, 726550680) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 40 35 10566222 726550680 = (10566222, 726550680) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 191 62 62 31 253 31 32 cML_z0 rIL_z0 1024 35 0 10566222 726550680 = (10566222, 726550680) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 191 62 62 31 253 31 = (10566222, 726550680) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 62 + 253 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 559, 589, 618, 646, 673, 699, 724, 748, 771, 793, 814, 834, 853, 871, 888, 904, 919, 933, 946, 958, 969, 979, 988, 996, 1003, 1009, 1014, 1018, 1021, 1023]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008]
private theorem hMF_v0 : cFastB 62 62 31 253 62 62 = 1024 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1024 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 62 62 31 253 (nmin (191 + 1) 62) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 18 1024 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 191 62 62 31 = (164864, 18212608, 6613168) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 141 62 62 31 80 112 0 = 861906 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 141 62 62 31 80 32 861906 = 6070235 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 141 62 62 31 32 0 6070235 = 6774851 := by decide +kernel
private theorem hTR_v0 : triRankFastB 141 191 62 62 31 = 6774851 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 40 275 0 0 = (925001, 20364349) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 40 235 925001 20364349 = (5452542, 152992772) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 40 195 5452542 152992772 = (9508547, 400348694) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 40 155 9508547 400348694 = (11926187, 642866294) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 40 115 11926187 642866294 = (12738432, 754489789) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 40 75 12738432 754489789 = (12757073, 757693495) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 40 35 12757073 757693495 = (12757073, 757693495) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 191 62 62 31 253 18 32 cML_v0 rIL_v0 1024 35 0 12757073 757693495 = (12757073, 757693495) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 191 62 62 31 253 18 = (12757073, 757693495) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 62 + 253 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof2stage0 :
    skewCheck cell2.lo cell2.hi 25000 31 ⟨141, 191, 62, 62, 31, 18, 208⟩ = true := by
  change skewCheck 501 650 25000 31 ⟨141, 191, 62, 62, 31, 18, 208⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)


end Koala7039
