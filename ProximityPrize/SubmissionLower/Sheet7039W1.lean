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
    ⟨187, 255, 82, 82, 39, 14, 106992⟩,
    ⟨187, 255, 82, 82, 39, 14, 106992⟩,
    ⟨187, 255, 82, 82, 39, 14, 106992⟩,
    ⟨187, 255, 82, 82, 39, 14, 106992⟩,
    ⟨187, 255, 82, 82, 39, 14, 106992⟩,
    ⟨187, 255, 82, 82, 39, 14, 106992⟩,
    ⟨168, 229, 74, 74, 34, 5, 14635⟩,
    ⟨168, 229, 74, 74, 34, 5, 14635⟩,
    ⟨202, 274, 89, 89, 41, 22, 11092⟩,
    ⟨184, 250, 81, 81, 38, 11, 2947⟩]
    h0 := ⟨130, 177, 57, 57, 26, 3, 137⟩
    h1 := ⟨130, 177, 57, 57, 26, 3, 137⟩
    mI := 0
    skI := ⟨130, 200, 64, 64, 31, 300, 10⟩
    mT := 0
    skT := ⟨130, 200, 64, 64, 31, 300, 10⟩
    mU := 0
    skU := ⟨130, 200, 64, 64, 31, 300, 10⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1019, 1057, 1094, 1130, 1165, 1199, 1232, 1264, 1295, 1325, 1354, 1382, 1409, 1435, 1460, 1484, 1507, 1529, 1550, 1570, 1589, 1607, 1624, 1640, 1655, 1669, 1682, 1694, 1705, 1715, 1724, 1732, 1739, 1745, 1750, 1754, 1757, 1759]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755]
private theorem hMF_o4 : cFastB 82 82 39 337 82 82 = 1760 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1760 = 41 := by decide +kernel
private theorem hML_o4 : buildCMid 82 82 39 337 (nmin (255 + 1) 82) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 14 1760 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 255 82 82 39 = (378400, 55744040, 20082980) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 187 82 82 39 80 176 0 = 1037402 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 187 82 82 39 80 96 1037402 = 8659060 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 187 82 82 39 80 16 8659060 = 20294008 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 187 82 82 39 16 0 20294008 = 20437420 := by decide +kernel
private theorem hTR_o4 : triRankFastB 187 255 82 82 39 = 20437420 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 379 0 0 = (1329601, 23936197) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 339 1329601 23936197 = (9251691, 198223857) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 299 9251691 198223857 = (21694939, 667691664) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 259 21694939 667691664 = (31500370, 1402461774) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 219 31500370 1402461774 = (38490170, 2203571374) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 179 38490170 2203571374 = (42663970, 2845784973) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 139 42663970 2845784973 = (44151410, 3130603056) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 99 44151410 3130603056 = (44239030, 3150418451) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 59 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 40 19 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 255 82 82 39 337 14 41 cML_o4 rIL_o4 1760 19 0 44239030 3150418451 = (44239030, 3150418451) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 255 82 82 39 337 14 = (44239030, 3150418451) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 82 + 337 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 4) = true := by
  change rowCheck 391 500 1 ⟨187, 255, 82, 82, 39, 14, 106992⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o6 : cFastB 74 74 34 303 74 74 = 1435 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 74 34 303 (nmin (229 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 1435 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 229 74 74 34 = (276955, 36661380, 13230280) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 168 74 74 34 80 150 0 = 958274 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 168 74 74 34 80 70 958274 = 7820975 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 168 74 74 34 70 0 7820975 = 13442380 := by decide +kernel
private theorem hTR_o6 : triRankFastB 168 229 74 74 34 = 13442380 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 337 0 0 = (1228451, 11062175) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 297 1228451 11062175 = (8371431, 105455479) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 257 8371431 105455479 = (17680321, 388771906) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 217 17680321 388771906 = (24889386, 866016619) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 177 24889386 866016619 = (29804006, 1384967419) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 137 29804006 1384967419 = (32426227, 1762719184) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 97 32426227 1762719184 = (33089177, 1881830192) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 57 33089177 1881830192 = (33095227, 1883130021) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 40 17 33095227 1883130021 = (33095227, 1883130021) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 229 74 74 34 303 5 37 cML_o6 rIL_o6 1435 17 0 33095227 1883130021 = (33095227, 1883130021) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 229 74 74 34 303 5 = (33095227, 1883130021) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 303 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 6) = true := by
  change rowCheck 391 500 1 ⟨168, 229, 74, 74, 34, 5, 14635⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842, 1893, 1945, 1997, 2050]
private theorem hMF_o8 : cFastB 89 89 41 363 89 89 = 2058 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 89 89 41 363 (nmin (274 + 1) 89) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 22 2058 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 274 89 89 41 = (474369, 75186286, 27275430) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 202 89 89 41 80 195 0 = 1187704 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 202 89 89 41 80 115 1187704 = 9649884 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 202 89 89 41 80 35 9649884 = 26445132 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 202 89 89 41 35 0 26445132 = 27816537 := by decide +kernel
private theorem hTR_o8 : triRankFastB 202 274 89 89 41 = 27816537 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 80 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 195 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 412 0 0 = (1395051, 36272934) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 372 1395051 36272934 = (9747791, 286772664) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 332 9747791 286772664 = (24861817, 936867382) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 292 24861817 936867382 = (37213129, 1924693528) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 252 37213129 1924693528 = (46271809, 3009914188) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 212 46271809 3009914188 = (52037689, 3929126848) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 172 52037689 3929126848 = (54549150, 4426889047) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 132 54549150 4426889047 = (54846174, 4496488901) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 92 54846174 4496488901 = (54846174, 4496488901) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 52 54846174 4496488901 = (54846174, 4496488901) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 40 12 54846174 4496488901 = (54846174, 4496488901) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 274 89 89 41 363 22 45 cML_o8 rIL_o8 2058 12 0 54846174 4496488901 = (54846174, 4496488901) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 274 89 89 41 363 22 = (54846174, 4496488901) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 89 + 363 = 40 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 412 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 8) = true := by
  change rowCheck 391 500 1 ⟨202, 274, 89, 89, 41, 22, 11092⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1013, 1050, 1086, 1121, 1155, 1188, 1220, 1251, 1281, 1310, 1338, 1365, 1391, 1416, 1440, 1463, 1485, 1506, 1526, 1545, 1563, 1580, 1596, 1611, 1625, 1638, 1650, 1661, 1671, 1680, 1688, 1695, 1701, 1706, 1710, 1713, 1715]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694]
private theorem hMF_o9 : cFastB 81 81 38 331 81 81 = 1716 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1716 = 41 := by decide +kernel
private theorem hML_o9 : buildCMid 81 81 38 331 (nmin (250 + 1) 81) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 11 1716 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 250 81 81 38 = (361218, 52219882, 18918666) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 184 81 81 38 80 171 0 = 1071291 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 184 81 81 38 80 91 1071291 = 8729821 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 184 81 81 38 80 11 8729821 = 19217012 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 184 81 81 38 11 0 19217012 = 19267491 := by decide +kernel
private theorem hTR_o9 : triRankFastB 184 250 81 81 38 = 19267491 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 372 0 0 = (1317701, 19769216) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 332 1317701 19769216 = (9160856, 168817576) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 292 9160856 168817576 = (21222657, 584218302) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 252 21222657 584218302 = (30752390, 1258668536) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 212 30752390 1258668536 = (37538070, 2007659416) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 172 37538070 2007659416 = (41578150, 2611731895) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 132 41578150 2611731895 = (43017775, 2880783552) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 92 43017775 2880783552 = (43106039, 2900301753) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 52 43106039 2900301753 = (43106039, 2900301753) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 40 12 43106039 2900301753 = (43106039, 2900301753) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 250 81 81 38 331 11 41 cML_o9 rIL_o9 1716 12 0 43106039 2900301753 = (43106039, 2900301753) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 250 81 81 38 331 11 = (43106039, 2900301753) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 81 + 331 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck cell1.lo cell1.hi 1 (cell1.ones 9) = true := by
  change rowCheck 391 500 1 ⟨184, 250, 81, 81, 38, 11, 2947⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_h0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_h0 : cFastB 57 57 26 234 57 57 = 864 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_h0 : buildCMid 57 57 26 234 (nmin (177 + 1) 57) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 3 864 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 177 57 57 26 = (129168, 13208976, 4744638) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 130 57 57 26 80 98 0 = 761925 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 130 57 57 26 80 18 761925 = 4736310 := by decide +kernel
private theorem hTR_h0_2 : triRankChunk 130 57 57 26 18 0 4736310 = 4869975 := by decide +kernel
private theorem hTR_h0 : triRankFastB 130 177 57 57 26 = 4869975 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_1]
  exact hTR_h0_2
private theorem hPK_h0_0 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 40 251 0 0 = (930951, 6530823) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 40 211 930951 6530823 = (5124392, 64367157) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 40 171 5124392 64367157 = (8821459, 216928231) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 40 131 8821459 216928231 = (11147739, 402998631) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 40 91 11147739 402998631 = (12109554, 515709927) := by decide +kernel
private theorem hPK_h0_5 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 40 51 12109554 515709927 = (12190505, 527772641) := by decide +kernel
private theorem hPK_h0_6 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 40 11 12190505 527772641 = (12190505, 527772641) := by decide +kernel
private theorem hPK_h0_7 : pluckerChunk 177 57 57 26 234 3 29 cML_h0 rIL_h0 864 11 0 12190505 527772641 = (12190505, 527772641) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 177 57 57 26 234 3 = (12190505, 527772641) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 57 + 234 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_6]
  exact hPK_h0_7
private theorem row_h0_ok : rowCheck cell1.lo cell1.hi 2 (cell1.h0) = true := by
  change rowCheck 391 500 2 ⟨130, 177, 57, 57, 26, 3, 137⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window1_ok : windowCheck cell1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o6_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913, 962, 1012, 1062]
private theorem hMF_z0 : cFastB 64 64 31 264 64 64 = 1088 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 31 264 (nmin (200 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 31 1088 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 288 0 0 = (901201, 31557006) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 248 901201 31557006 = (5420167, 221614361) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 208 5420167 221614361 = (9530047, 524429281) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 168 9530047 524429281 = (11899127, 792207401) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 128 11899127 792207401 = (12585127, 895000917) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 88 12585127 895000917 = (12588631, 895658305) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 48 12588631 895658305 = (12588631, 895658305) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 40 8 12588631 895658305 = (12588631, 895658305) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 200 64 64 31 264 31 32 cML_z0 rIL_z0 1088 8 0 12588631 895658305 = (12588631, 895658305) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 200 64 64 31 264 31 = (12588631, 895658305) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074]
private theorem hMF_v0 : cFastB 64 64 31 264 64 64 = 1088 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 31 264 (nmin (200 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 16 1088 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 200 64 64 31 = (183872, 21230416, 7614384) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 147 64 64 31 80 121 0 = 841075 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 147 64 64 31 80 41 841075 = 6431725 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 147 64 64 31 41 0 6431725 = 7848523 := by decide +kernel
private theorem hTR_v0 : triRankFastB 147 200 64 64 31 = 7848523 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 288 0 0 = (990451, 19821576) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 248 990451 19821576 = (6052962, 153988825) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 208 6052962 153988825 = (10909316, 428406146) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 168 10909316 428406146 = (14025676, 727485986) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 128 14025676 727485986 = (15405332, 912653808) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 88 15405332 912653808 = (15538857, 935078809) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 48 15538857 935078809 = (15538857, 935078809) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 40 8 15538857 935078809 = (15538857, 935078809) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 200 64 64 31 264 16 32 cML_v0 rIL_v0 1088 8 0 15538857 935078809 = (15538857, 935078809) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 200 64 64 31 264 16 = (15538857, 935078809) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof1stage0 :
    skewCheck cell1.lo cell1.hi 25000 31 ⟨147, 200, 64, 64, 31, 16, 171⟩ = true := by
  change skewCheck 391 500 25000 31 ⟨147, 200, 64, 64, 31, 16, 171⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

end Koala7039
