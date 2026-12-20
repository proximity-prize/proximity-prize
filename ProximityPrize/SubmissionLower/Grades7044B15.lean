import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m202_275_88_88_41_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_m202_275_88_88_41_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_m202_275_88_88_41_6 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem hsB_m202_275_88_88_41_6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_m202_275_88_88_41_6 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_m202_275_88_88_41_6 := by decide +kernel
private theorem hRL_m202_275_88_88_41_6 : buildRInf 6 2016 200 1 = rIL_m202_275_88_88_41_6 := by decide +kernel
theorem hTS_m202_275_88_88_41_6 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem hTR_m202_275_88_88_41_6_0 : triRankChunk 202 88 88 41 80 196 0 = 1099573 := by decide +kernel
private theorem hTR_m202_275_88_88_41_6_1 : triRankChunk 202 88 88 41 80 116 1099573 = 9240233 := by decide +kernel
private theorem hTR_m202_275_88_88_41_6_2 : triRankChunk 202 88 88 41 80 36 9240233 = 25880271 := by decide +kernel
private theorem hTR_m202_275_88_88_41_6_3 : triRankChunk 202 88 88 41 36 0 25880271 = 27362898 := by decide +kernel
theorem hTR_m202_275_88_88_41_6 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 80 + 196 by decide, triRankChunk_add, Nat.zero_add, hTR_m202_275_88_88_41_6_0]
  rw [show 196 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_m202_275_88_88_41_6_1]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_m202_275_88_88_41_6_2]
  exact hTR_m202_275_88_88_41_6_3
private theorem hPK_m202_275_88_88_41_6_0 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 411 0 0 = (1496201, 14960881) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_1 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 371 1496201 14960881 = (10514491, 141004421) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_2 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 331 10514491 141004421 = (27019151, 535475711) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_3 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 291 27019151 535475711 = (41338329, 1304432892) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_4 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 251 41338329 1304432892 = (52495809, 2336171292) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_5 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 211 52495809 2336171292 = (60427689, 3383144892) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_6 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 171 60427689 3383144892 = (65134869, 4187480166) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_7 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 131 65134869 4187480166 = (66874289, 4549391340) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_8 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 91 66874289 4549391340 = (67015647, 4583650102) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_9 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 51 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_10 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 40 11 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem hPK_m202_275_88_88_41_6_11 : pluckerChunk 275 88 88 41 363 6 44 cML_m202_275_88_88_41_6 rIL_m202_275_88_88_41_6 2016 11 0 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
theorem hPK_m202_275_88_88_41_6 : pluckerUGFast 275 88 88 41 363 6 = (67015647, 4583650102) := by
  apply pluckerUGFast_of_chunk hMF_m202_275_88_88_41_6 hsB_m202_275_88_88_41_6 hML_m202_275_88_88_41_6 hRL_m202_275_88_88_41_6
  rw [show 88 + 363 = 40 + 411 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_0]
  rw [show 411 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_1]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_2]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_3]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_4]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_5]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_6]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_7]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_8]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_9]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_m202_275_88_88_41_6_10]
  exact hPK_m202_275_88_88_41_6_11

private def cML_m196_266_86_86_40_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_m196_266_86_86_40_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883]
private theorem hMF_m196_266_86_86_40_2 : cFastB 86 86 40 352 86 86 = 1927 := by decide +kernel
private theorem hsB_m196_266_86_86_40_2 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_m196_266_86_86_40_2 : buildCMid 86 86 40 352 (nmin (266 + 1) 86) 0 = cML_m196_266_86_86_40_2 := by decide +kernel
private theorem hRL_m196_266_86_86_40_2 : buildRInf 2 1927 200 1 = rIL_m196_266_86_86_40_2 := by decide +kernel
theorem hTS_m196_266_86_86_40_2 : triStatsFast 266 86 86 40 = (431648, 66377442, 23997956) := by decide +kernel
private theorem hTR_m196_266_86_86_40_2_0 : triRankChunk 196 86 86 40 80 187 0 = 1133471 := by decide +kernel
private theorem hTR_m196_266_86_86_40_2_1 : triRankChunk 196 86 86 40 80 107 1133471 = 9269276 := by decide +kernel
private theorem hTR_m196_266_86_86_40_2_2 : triRankChunk 196 86 86 40 80 27 9269276 = 23920871 := by decide +kernel
private theorem hTR_m196_266_86_86_40_2_3 : triRankChunk 196 86 86 40 27 0 23920871 = 24565802 := by decide +kernel
theorem hTR_m196_266_86_86_40_2 : triRankFastB 196 266 86 86 40 = 24565802 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 80 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_m196_266_86_86_40_2_0]
  rw [show 187 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_m196_266_86_86_40_2_1]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_m196_266_86_86_40_2_2]
  exact hTR_m196_266_86_86_40_2_3
private theorem hPK_m196_266_86_86_40_2_0 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 398 0 0 = (1466451, 8798382) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_1 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 358 1466451 8798382 = (10288991, 96849512) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_2 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 318 10288991 96849512 = (25912260, 399678912) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_3 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 278 25912260 399678912 = (39521298, 1035233171) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_4 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 238 39521298 1035233171 = (50152492, 1936419999) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_5 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 198 50152492 1936419999 = (57700552, 2874135139) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_6 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 158 57700552 2874135139 = (62168143, 3602238189) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_7 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 118 62168143 3602238189 = (63820673, 3932609230) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_8 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 78 63820673 3932609230 = (63953806, 3963747102) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_9 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 40 38 63953806 3963747102 = (63953806, 3963747102) := by decide +kernel
private theorem hPK_m196_266_86_86_40_2_10 : pluckerChunk 266 86 86 40 352 2 43 cML_m196_266_86_86_40_2 rIL_m196_266_86_86_40_2 1927 38 0 63953806 3963747102 = (63953806, 3963747102) := by decide +kernel
theorem hPK_m196_266_86_86_40_2 : pluckerUGFast 266 86 86 40 352 2 = (63953806, 3963747102) := by
  apply pluckerUGFast_of_chunk hMF_m196_266_86_86_40_2 hsB_m196_266_86_86_40_2 hML_m196_266_86_86_40_2 hRL_m196_266_86_86_40_2
  rw [show 86 + 352 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_0]
  rw [show 398 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_1]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_2]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_3]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_4]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_5]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_6]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_7]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_8]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m196_266_86_86_40_2_9]
  exact hPK_m196_266_86_86_40_2_10

private def cML_m177_241_77_77_36_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_m177_241_77_77_36_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366, 1424, 1483, 1542]
private theorem hMF_m177_241_77_77_36_36 : cFastB 77 77 36 318 77 77 = 1554 := by decide +kernel
private theorem hsB_m177_241_77_77_36_36 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_m177_241_77_77_36_36 : buildCMid 77 77 36 318 (nmin (241 + 1) 77) 0 = cML_m177_241_77_77_36_36 := by decide +kernel
private theorem hRL_m177_241_77_77_36_36 : buildRInf 36 1554 200 1 = rIL_m177_241_77_77_36_36 := by decide +kernel
theorem hTS_m177_241_77_77_36_36 : triStatsFast 241 77 77 36 = (316239, 43991668, 15745313) := by decide +kernel
private theorem hTR_m177_241_77_77_36_36_0 : triRankChunk 177 77 77 36 80 162 0 = 974949 := by decide +kernel
private theorem hTR_m177_241_77_77_36_36_1 : triRankChunk 177 77 77 36 80 82 974949 = 8094820 := by decide +kernel
private theorem hTR_m177_241_77_77_36_36_2 : triRankChunk 177 77 77 36 80 2 8094820 = 16222830 := by decide +kernel
private theorem hTR_m177_241_77_77_36_36_3 : triRankChunk 177 77 77 36 2 0 16222830 = 16223535 := by decide +kernel
theorem hTR_m177_241_77_77_36_36 : triRankFastB 177 241 77 77 36 = 16223535 := by
  apply triRankFastB_of_chunk
  rw [show 241 + 1 = 80 + 162 by decide, triRankChunk_add, Nat.zero_add, hTR_m177_241_77_77_36_36_0]
  rw [show 162 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_m177_241_77_77_36_36_1]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_m177_241_77_77_36_36_2]
  exact hTR_m177_241_77_77_36_36_3
private theorem hPK_m177_241_77_77_36_36_0 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 355 0 0 = (1115401, 44625215) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_1 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 315 1115401 44625215 = (7602732, 331063864) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_2 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 275 7602732 331063864 = (16021498, 900211464) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_3 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 235 16021498 900211464 = (21953378, 1537440364) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_4 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 195 21953378 1537440364 = (25398858, 2043781258) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_5 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 155 25398858 2043781258 = (26451727, 2238361408) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_6 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 115 26451727 2238361408 = (26465299, 2241388400) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_7 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 75 26465299 2241388400 = (26465299, 2241388400) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_8 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 40 35 26465299 2241388400 = (26465299, 2241388400) := by decide +kernel
private theorem hPK_m177_241_77_77_36_36_9 : pluckerChunk 241 77 77 36 318 36 39 cML_m177_241_77_77_36_36 rIL_m177_241_77_77_36_36 1554 35 0 26465299 2241388400 = (26465299, 2241388400) := by decide +kernel
theorem hPK_m177_241_77_77_36_36 : pluckerUGFast 241 77 77 36 318 36 = (26465299, 2241388400) := by
  apply pluckerUGFast_of_chunk hMF_m177_241_77_77_36_36 hsB_m177_241_77_77_36_36 hML_m177_241_77_77_36_36 hRL_m177_241_77_77_36_36
  rw [show 77 + 318 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_0]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_1]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_2]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_3]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_4]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_5]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_6]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_7]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_m177_241_77_77_36_36_8]
  exact hPK_m177_241_77_77_36_36_9

private def cML_m168_228_73_73_34_76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_m168_228_73_73_34_76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387]
private theorem hMF_m168_228_73_73_34_76 : cFastB 73 73 34 301 73 73 = 1400 := by decide +kernel
private theorem hsB_m168_228_73_73_34_76 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_m168_228_73_73_34_76 : buildCMid 73 73 34 301 (nmin (228 + 1) 73) 0 = cML_m168_228_73_73_34_76 := by decide +kernel
private theorem hRL_m168_228_73_73_34_76 : buildRInf 76 1400 200 1 = rIL_m168_228_73_73_34_76 := by decide +kernel
theorem hTS_m168_228_73_73_34_76 : triStatsFast 228 73 73 34 = (269500, 35476700, 12714450) := by decide +kernel
private theorem hTR_m168_228_73_73_34_76_0 : triRankChunk 168 73 73 34 80 149 0 = 955110 := by decide +kernel
private theorem hTR_m168_228_73_73_34_76_1 : triRankChunk 168 73 73 34 80 69 955110 = 7746790 := by decide +kernel
private theorem hTR_m168_228_73_73_34_76_2 : triRankChunk 168 73 73 34 69 0 7746790 = 13180055 := by decide +kernel
theorem hTR_m168_228_73_73_34_76 : triRankFastB 168 228 73 73 34 = 13180055 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_76_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_76_1]
  exact hTR_m168_228_73_73_34_76_2
private theorem hPK_m168_228_73_73_34_76_0 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 334 0 0 = (800051, 64021788) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_1 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 294 800051 64021788 = (5133374, 431461293) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_2 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 254 5133374 431461293 = (9658161, 933092657) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_3 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 214 9658161 933092657 = (11943177, 1275937781) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_4 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 174 11943177 1275937781 = (12318261, 1345611683) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_5 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 134 12318261 1345611683 = (12318261, 1345611683) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_6 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 94 12318261 1345611683 = (12318261, 1345611683) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_7 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 54 12318261 1345611683 = (12318261, 1345611683) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_8 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 40 14 12318261 1345611683 = (12318261, 1345611683) := by decide +kernel
private theorem hPK_m168_228_73_73_34_76_9 : pluckerChunk 228 73 73 34 301 76 37 cML_m168_228_73_73_34_76 rIL_m168_228_73_73_34_76 1400 14 0 12318261 1345611683 = (12318261, 1345611683) := by decide +kernel
theorem hPK_m168_228_73_73_34_76 : pluckerUGFast 228 73 73 34 301 76 = (12318261, 1345611683) := by
  apply pluckerUGFast_of_chunk hMF_m168_228_73_73_34_76 hsB_m168_228_73_73_34_76 hML_m168_228_73_73_34_76 hRL_m168_228_73_73_34_76
  rw [show 73 + 301 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_76_8]
  exact hPK_m168_228_73_73_34_76_9

private def cML_m160_218_70_70_34_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_m160_218_70_70_34_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285]
private theorem hMF_m160_218_70_70_34_14 : cFastB 70 70 34 288 70 70 = 1295 := by decide +kernel
private theorem hsB_m160_218_70_70_34_14 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem hML_m160_218_70_70_34_14 : buildCMid 70 70 34 288 (nmin (218 + 1) 70) 0 = cML_m160_218_70_70_34_14 := by decide +kernel
private theorem hRL_m160_218_70_70_34_14 : buildRInf 14 1295 200 1 = rIL_m160_218_70_70_34_14 := by decide +kernel
theorem hTS_m160_218_70_70_34_14 : triStatsFast 218 70 70 34 = (238280, 30002560, 10797080) := by decide +kernel
private theorem hTR_m160_218_70_70_34_14_0 : triRankChunk 160 70 70 34 80 139 0 = 907914 := by decide +kernel
private theorem hTR_m160_218_70_70_34_14_1 : triRankChunk 160 70 70 34 80 59 907914 = 7340599 := by decide +kernel
private theorem hTR_m160_218_70_70_34_14_2 : triRankChunk 160 70 70 34 59 0 7340599 = 11036210 := by decide +kernel
theorem hTR_m160_218_70_70_34_14 : triRankFastB 160 218 70 70 34 = 11036210 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_70_70_34_14_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_70_70_34_14_1]
  exact hTR_m160_218_70_70_34_14_2
private theorem hPK_m160_218_70_70_34_14_0 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 318 0 0 = (1109451, 19979454) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_1 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 278 1109451 19979454 = (7305626, 162003999) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_2 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 238 7305626 162003999 = (14316196, 498212131) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_3 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 198 14316196 498212131 = (19270496, 930386631) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_4 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 158 19270496 930386631 = (22152796, 1294777131) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_5 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 118 22152796 1294777131 = (23059217, 1442833195) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_6 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 78 23059217 1442833195 = (23081781, 1447297534) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_7 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 40 38 23081781 1447297534 = (23081781, 1447297534) := by decide +kernel
private theorem hPK_m160_218_70_70_34_14_8 : pluckerChunk 218 70 70 34 288 14 35 cML_m160_218_70_70_34_14 rIL_m160_218_70_70_34_14 1295 38 0 23081781 1447297534 = (23081781, 1447297534) := by decide +kernel
theorem hPK_m160_218_70_70_34_14 : pluckerUGFast 218 70 70 34 288 14 = (23081781, 1447297534) := by
  apply pluckerUGFast_of_chunk hMF_m160_218_70_70_34_14 hsB_m160_218_70_70_34_14 hML_m160_218_70_70_34_14 hRL_m160_218_70_70_34_14
  rw [show 70 + 288 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_0]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_1]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_2]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_3]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_4]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_5]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_6]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_14_7]
  exact hPK_m160_218_70_70_34_14_8

private def cML_m153_208_66_66_29_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_m153_208_66_66_29_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_m153_208_66_66_29_50 : cFastB 66 66 29 274 66 66 = 1140 := by decide +kernel
private theorem hsB_m153_208_66_66_29_50 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_m153_208_66_66_29_50 : buildCMid 66 66 29 274 (nmin (208 + 1) 66) 0 = cML_m153_208_66_66_29_50 := by decide +kernel
private theorem hRL_m153_208_66_66_29_50 : buildRInf 50 1140 200 1 = rIL_m153_208_66_66_29_50 := by decide +kernel
theorem hTS_m153_208_66_66_29_50 : triStatsFast 208 66 66 29 = (200640, 24065875, 8516790) := by decide +kernel
private theorem hTR_m153_208_66_66_29_50_0 : triRankChunk 153 66 66 29 80 129 0 = 840816 := by decide +kernel
private theorem hTR_m153_208_66_66_29_50_1 : triRankChunk 153 66 66 29 80 49 840816 = 6675540 := by decide +kernel
private theorem hTR_m153_208_66_66_29_50_2 : triRankChunk 153 66 66 29 49 0 6675540 = 8935685 := by decide +kernel
theorem hTR_m153_208_66_66_29_50 : triRankFastB 153 208 66 66 29 = 8935685 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_m153_208_66_66_29_50_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_m153_208_66_66_29_50_1]
  exact hTR_m153_208_66_66_29_50_2
private theorem hPK_m153_208_66_66_29_50_0 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 300 0 0 = (835751, 45147296) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_1 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 260 835751 45147296 = (5060702, 300871060) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_2 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 220 5060702 300871060 = (8890342, 649703460) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_3 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 180 8890342 649703460 = (10895983, 910922420) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_4 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 140 10895983 910922420 = (11271859, 973184333) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_5 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 100 11271859 973184333 = (11271859, 973184333) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_6 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 60 11271859 973184333 = (11271859, 973184333) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_7 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 40 20 11271859 973184333 = (11271859, 973184333) := by decide +kernel
private theorem hPK_m153_208_66_66_29_50_8 : pluckerChunk 208 66 66 29 274 50 33 cML_m153_208_66_66_29_50 rIL_m153_208_66_66_29_50 1140 20 0 11271859 973184333 = (11271859, 973184333) := by decide +kernel
theorem hPK_m153_208_66_66_29_50 : pluckerUGFast 208 66 66 29 274 50 = (11271859, 973184333) := by
  apply pluckerUGFast_of_chunk hMF_m153_208_66_66_29_50 hsB_m153_208_66_66_29_50 hML_m153_208_66_66_29_50 hRL_m153_208_66_66_29_50
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_50_7]
  exact hPK_m153_208_66_66_29_50_8

private def cML_m144_196_63_63_30_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_m144_196_63_63_30_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044]
private theorem hMF_m144_196_63_63_30_5 : cFastB 63 63 30 259 63 63 = 1054 := by decide +kernel
private theorem hsB_m144_196_63_63_30_5 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_m144_196_63_63_30_5 : buildCMid 63 63 30 259 (nmin (196 + 1) 63) 0 = cML_m144_196_63_63_30_5 := by decide +kernel
private theorem hRL_m144_196_63_63_30_5 : buildRInf 5 1054 200 1 = rIL_m144_196_63_63_30_5 := by decide +kernel
theorem hTS_m144_196_63_63_30_5 : triStatsFast 196 63 63 30 = (174437, 19749325, 7104673) := by decide +kernel
private theorem hTR_m144_196_63_63_30_5_0 : triRankChunk 144 63 63 30 80 117 0 = 834059 := by decide +kernel
private theorem hTR_m144_196_63_63_30_5_1 : triRankChunk 144 63 63 30 80 37 834059 = 6222925 := by decide +kernel
private theorem hTR_m144_196_63_63_30_5_2 : triRankChunk 144 63 63 30 37 0 6222925 = 7284985 := by decide +kernel
theorem hTR_m144_196_63_63_30_5 : triRankFastB 144 196 63 63 30 = 7284985 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_m144_196_63_63_30_5_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_m144_196_63_63_30_5_1]
  exact hTR_m144_196_63_63_30_5_2
private theorem hPK_m144_196_63_63_30_5_0 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 282 0 0 = (1032101, 9300338) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_1 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 242 1032101 9300338 = (6295601, 86571780) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_2 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 202 6295601 86571780 = (11565800, 294968145) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_3 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 162 11565800 294968145 = (15179160, 577182165) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_4 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 122 15179160 577182165 = (17106525, 801966359) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_5 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 82 17106525 801966359 = (17557985, 870368505) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_6 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 42 17557985 870368505 = (17559326, 870618976) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_7 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 40 2 17559326 870618976 = (17559326, 870618976) := by decide +kernel
private theorem hPK_m144_196_63_63_30_5_8 : pluckerChunk 196 63 63 30 259 5 32 cML_m144_196_63_63_30_5 rIL_m144_196_63_63_30_5 1054 2 0 17559326 870618976 = (17559326, 870618976) := by decide +kernel
theorem hPK_m144_196_63_63_30_5 : pluckerUGFast 196 63 63 30 259 5 = (17559326, 870618976) := by
  apply pluckerUGFast_of_chunk hMF_m144_196_63_63_30_5 hsB_m144_196_63_63_30_5 hML_m144_196_63_63_30_5 hRL_m144_196_63_63_30_5
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_30_5_7]
  exact hPK_m144_196_63_63_30_5_8

private def cML_m138_188_59_59_28_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_m138_188_59_59_28_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852, 898]
private theorem hMF_m138_188_59_59_28_28 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem hsB_m138_188_59_59_28_28 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_m138_188_59_59_28_28 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_m138_188_59_59_28_28 := by decide +kernel
private theorem hRL_m138_188_59_59_28_28 : buildRInf 28 928 200 1 = rIL_m138_188_59_59_28_28 := by decide +kernel
theorem hTS_m138_188_59_59_28_28 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem hTR_m138_188_59_59_28_28_0 : triRankChunk 138 59 59 28 80 109 0 = 749130 := by decide +kernel
private theorem hTR_m138_188_59_59_28_28_1 : triRankChunk 138 59 59 28 80 29 749130 = 5417824 := by decide +kernel
private theorem hTR_m138_188_59_59_28_28_2 : triRankChunk 138 59 59 28 29 0 5417824 = 5943739 := by decide +kernel
theorem hTR_m138_188_59_59_28_28 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_28_28_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_28_28_1]
  exact hTR_m138_188_59_59_28_28_2
private theorem hPK_m138_188_59_59_28_28_0 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 40 266 0 0 = (847651, 27141252) := by decide +kernel
private theorem hPK_m138_188_59_59_28_28_1 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 40 226 847651 27141252 = (4689268, 184180983) := by decide +kernel
private theorem hPK_m138_188_59_59_28_28_2 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 40 186 4689268 184180983 = (7788988, 416372423) := by decide +kernel
private theorem hPK_m138_188_59_59_28_28_3 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 40 146 7788988 416372423 = (9403908, 600323737) := by decide +kernel
private theorem hPK_m138_188_59_59_28_28_4 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 40 106 9403908 600323737 = (9692682, 643205970) := by decide +kernel
private theorem hPK_m138_188_59_59_28_28_5 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 40 66 9692682 643205970 = (9692682, 643205970) := by decide +kernel
private theorem hPK_m138_188_59_59_28_28_6 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 40 26 9692682 643205970 = (9692682, 643205970) := by decide +kernel
private theorem hPK_m138_188_59_59_28_28_7 : pluckerChunk 188 59 59 28 247 28 30 cML_m138_188_59_59_28_28 rIL_m138_188_59_59_28_28 928 26 0 9692682 643205970 = (9692682, 643205970) := by decide +kernel
theorem hPK_m138_188_59_59_28_28 : pluckerUGFast 188 59 59 28 247 28 = (9692682, 643205970) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_59_59_28_28 hsB_m138_188_59_59_28_28 hML_m138_188_59_59_28_28 hRL_m138_188_59_59_28_28
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_28_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_28_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_28_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_28_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_28_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_28_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_28_6]
  exact hPK_m138_188_59_59_28_28_7

private def cML_m135_184_57_57_26_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m135_184_57_57_26_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem hMF_m135_184_57_57_26_21 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem hsB_m135_184_57_57_26_21 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m135_184_57_57_26_21 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_m135_184_57_57_26_21 := by decide +kernel
private theorem hRL_m135_184_57_57_26_21 : buildRInf 21 864 200 1 = rIL_m135_184_57_57_26_21 := by decide +kernel
theorem hTS_m135_184_57_57_26_21 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem hTR_m135_184_57_57_26_21_0 : triRankChunk 135 57 57 26 80 105 0 = 705315 := by decide +kernel
private theorem hTR_m135_184_57_57_26_21_1 : triRankChunk 135 57 57 26 80 25 705315 = 4979316 := by decide +kernel
private theorem hTR_m135_184_57_57_26_21_2 : triRankChunk 135 57 57 26 25 0 4979316 = 5321541 := by decide +kernel
theorem hTR_m135_184_57_57_26_21 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_21_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_21_1]
  exact hTR_m135_184_57_57_26_21_2
private theorem hPK_m135_184_57_57_26_21_0 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 40 258 0 0 = (865501, 21653462) := by decide +kernel
private theorem hPK_m135_184_57_57_26_21_1 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 40 218 865501 21653462 = (4630246, 151684896) := by decide +kernel
private theorem hPK_m135_184_57_57_26_21_2 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 40 178 4630246 151684896 = (7605126, 357849376) := by decide +kernel
private theorem hPK_m135_184_57_57_26_21_3 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 40 138 7605126 357849376 = (9197606, 530362655) := by decide +kernel
private theorem hPK_m135_184_57_57_26_21_4 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 40 98 9197606 530362655 = (9522438, 576860258) := by decide +kernel
private theorem hPK_m135_184_57_57_26_21_5 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 40 58 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem hPK_m135_184_57_57_26_21_6 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 40 18 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem hPK_m135_184_57_57_26_21_7 : pluckerChunk 184 57 57 26 241 21 29 cML_m135_184_57_57_26_21 rIL_m135_184_57_57_26_21 864 18 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
theorem hPK_m135_184_57_57_26_21 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_57_57_26_21 hsB_m135_184_57_57_26_21 hML_m135_184_57_57_26_21 hRL_m135_184_57_57_26_21
  rw [show 57 + 241 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_21_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_21_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_21_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_21_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_21_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_21_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_21_6]
  exact hPK_m135_184_57_57_26_21_7

private def cML_m131_178_56_56_26_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_m131_178_56_56_26_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem hMF_m131_178_56_56_26_15 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem hsB_m131_178_56_56_26_15 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_m131_178_56_56_26_15 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_m131_178_56_56_26_15 := by decide +kernel
private theorem hRL_m131_178_56_56_26_15 : buildRInf 15 837 200 1 = rIL_m131_178_56_56_26_15 := by decide +kernel
theorem hTS_m131_178_56_56_26_15 : triStatsFast 178 56 56 26 = (126387, 12958992, 4569453) := by decide +kernel
private theorem hTR_m131_178_56_56_26_15_0 : triRankChunk 131 56 56 26 80 99 0 = 728769 := by decide +kernel
private theorem hTR_m131_178_56_56_26_15_1 : triRankChunk 131 56 56 26 80 19 728769 = 4678213 := by decide +kernel
private theorem hTR_m131_178_56_56_26_15_2 : triRankChunk 131 56 56 26 19 0 4678213 = 4834488 := by decide +kernel
theorem hTR_m131_178_56_56_26_15 : triRankFastB 131 178 56 56 26 = 4834488 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_178_56_56_26_15_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_178_56_56_26_15_1]
  exact hTR_m131_178_56_56_26_15_2
private theorem hPK_m131_178_56_56_26_15_0 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 40 250 0 0 = (865501, 16460456) := by decide +kernel
private theorem hPK_m131_178_56_56_26_15_1 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 40 210 865501 16460456 = (4566811, 121755359) := by decide +kernel
private theorem hPK_m131_178_56_56_26_15_2 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 40 170 4566811 121755359 = (7475231, 304710999) := by decide +kernel
private theorem hPK_m131_178_56_56_26_15_3 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 40 130 7475231 304710999 = (9044451, 464553039) := by decide +kernel
private theorem hPK_m131_178_56_56_26_15_4 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 40 90 9044451 464553039 = (9382751, 510796201) := by decide +kernel
private theorem hPK_m131_178_56_56_26_15_5 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 40 50 9382751 510796201 = (9382758, 510797438) := by decide +kernel
private theorem hPK_m131_178_56_56_26_15_6 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 40 10 9382758 510797438 = (9382758, 510797438) := by decide +kernel
private theorem hPK_m131_178_56_56_26_15_7 : pluckerChunk 178 56 56 26 234 15 28 cML_m131_178_56_56_26_15 rIL_m131_178_56_56_26_15 837 10 0 9382758 510797438 = (9382758, 510797438) := by decide +kernel
theorem hPK_m131_178_56_56_26_15 : pluckerUGFast 178 56 56 26 234 15 = (9382758, 510797438) := by
  apply pluckerUGFast_of_chunk hMF_m131_178_56_56_26_15 hsB_m131_178_56_56_26_15 hML_m131_178_56_56_26_15 hRL_m131_178_56_56_26_15
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_15_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_15_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_15_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_15_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_15_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_15_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_15_6]
  exact hPK_m131_178_56_56_26_15_7

private def cML_m124_169_52_52_23_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_m124_169_52_52_23_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706]
private theorem hMF_m124_169_52_52_23_25 : cFastB 52 52 23 221 52 52 = 720 := by decide +kernel
private theorem hsB_m124_169_52_52_23_25 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_m124_169_52_52_23_25 : buildCMid 52 52 23 221 (nmin (169 + 1) 52) 0 = cML_m124_169_52_52_23_25 := by decide +kernel
private theorem hRL_m124_169_52_52_23_25 : buildRInf 25 720 200 1 = rIL_m124_169_52_52_23_25 := by decide +kernel
theorem hTS_m124_169_52_52_23_25 : triStatsFast 169 52 52 23 = (103680, 10064580, 3468360) := by decide +kernel
private theorem hTR_m124_169_52_52_23_25_0 : triRankChunk 124 52 52 23 80 90 0 = 644640 := by decide +kernel
private theorem hTR_m124_169_52_52_23_25_1 : triRankChunk 124 52 52 23 80 10 644640 = 3729359 := by decide +kernel
private theorem hTR_m124_169_52_52_23_25_2 : triRankChunk 124 52 52 23 10 0 3729359 = 3755154 := by decide +kernel
theorem hTR_m124_169_52_52_23_25 : triRankFastB 124 169 52 52 23 = 3755154 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_23_25_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_23_25_1]
  exact hTR_m124_169_52_52_23_25_2
private theorem hPK_m124_169_52_52_23_25_0 : pluckerChunk 169 52 52 23 221 25 26 cML_m124_169_52_52_23_25 rIL_m124_169_52_52_23_25 720 40 233 0 0 = (752451, 21840075) := by decide +kernel
private theorem hPK_m124_169_52_52_23_25_1 : pluckerChunk 169 52 52 23 221 25 26 cML_m124_169_52_52_23_25 rIL_m124_169_52_52_23_25 720 40 193 752451 21840075 = (3530933, 135841534) := by decide +kernel
private theorem hPK_m124_169_52_52_23_25_2 : pluckerChunk 169 52 52 23 221 25 26 cML_m124_169_52_52_23_25 rIL_m124_169_52_52_23_25 720 40 153 3530933 135841534 = (5394093, 280750774) := by decide +kernel
private theorem hPK_m124_169_52_52_23_25_3 : pluckerChunk 169 52 52 23 221 25 26 cML_m124_169_52_52_23_25 rIL_m124_169_52_52_23_25 720 40 113 5394093 280750774 = (6109349, 363266809) := by decide +kernel
private theorem hPK_m124_169_52_52_23_25_4 : pluckerChunk 169 52 52 23 221 25 26 cML_m124_169_52_52_23_25 rIL_m124_169_52_52_23_25 720 40 73 6109349 363266809 = (6132623, 366727411) := by decide +kernel
private theorem hPK_m124_169_52_52_23_25_5 : pluckerChunk 169 52 52 23 221 25 26 cML_m124_169_52_52_23_25 rIL_m124_169_52_52_23_25 720 40 33 6132623 366727411 = (6132623, 366727411) := by decide +kernel
private theorem hPK_m124_169_52_52_23_25_6 : pluckerChunk 169 52 52 23 221 25 26 cML_m124_169_52_52_23_25 rIL_m124_169_52_52_23_25 720 33 0 6132623 366727411 = (6132623, 366727411) := by decide +kernel
theorem hPK_m124_169_52_52_23_25 : pluckerUGFast 169 52 52 23 221 25 = (6132623, 366727411) := by
  apply pluckerUGFast_of_chunk hMF_m124_169_52_52_23_25 hsB_m124_169_52_52_23_25 hML_m124_169_52_52_23_25 hRL_m124_169_52_52_23_25
  rw [show 52 + 221 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_25_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_25_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_25_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_25_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_25_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_25_5]
  exact hPK_m124_169_52_52_23_25_6

private def cML_m114_156_46_46_18_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 398, 415, 431, 446, 460, 473, 485, 496, 506, 515, 523, 530, 536, 541, 545, 548, 550]
private def rIL_m114_156_46_46_18_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532]
private theorem hMF_m114_156_46_46_18_21 : cFastB 46 46 18 202 46 46 = 551 := by decide +kernel
private theorem hsB_m114_156_46_46_18_21 : Nat.sqrt 551 = 23 := by decide +kernel
private theorem hML_m114_156_46_46_18_21 : buildCMid 46 46 18 202 (nmin (156 + 1) 46) 0 = cML_m114_156_46_46_18_21 := by decide +kernel
private theorem hRL_m114_156_46_46_18_21 : buildRInf 21 551 200 1 = rIL_m114_156_46_46_18_21 := by decide +kernel
theorem hTS_m114_156_46_46_18_21 : triStatsFast 156 46 46 18 = (73834, 6580593, 2154828) := by decide +kernel
private theorem hTR_m114_156_46_46_18_21_0 : triRankChunk 114 46 46 18 80 77 0 = 519614 := by decide +kernel
private theorem hTR_m114_156_46_46_18_21_1 : triRankChunk 114 46 46 18 77 0 519614 = 2466456 := by decide +kernel
theorem hTR_m114_156_46_46_18_21 : triRankFastB 114 156 46 46 18 = 2466456 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_m114_156_46_46_18_21_0]
  exact hTR_m114_156_46_46_18_21_1
private theorem hPK_m114_156_46_46_18_21_0 : pluckerChunk 156 46 46 18 202 21 23 cML_m114_156_46_46_18_21 rIL_m114_156_46_46_18_21 551 40 208 0 0 = (698534, 17487167) := by decide +kernel
private theorem hPK_m114_156_46_46_18_21_1 : pluckerChunk 156 46 46 18 202 21 23 cML_m114_156_46_46_18_21 rIL_m114_156_46_46_18_21 551 40 168 698534 17487167 = (2703755, 98832028) := by decide +kernel
private theorem hPK_m114_156_46_46_18_21_2 : pluckerChunk 156 46 46 18 202 21 23 cML_m114_156_46_46_18_21 rIL_m114_156_46_46_18_21 551 40 128 2703755 98832028 = (3874615, 191226888) := by decide +kernel
private theorem hPK_m114_156_46_46_18_21_3 : pluckerChunk 156 46 46 18 202 21 23 cML_m114_156_46_46_18_21 rIL_m114_156_46_46_18_21 551 40 88 3874615 191226888 = (4188284, 227081757) := by decide +kernel
private theorem hPK_m114_156_46_46_18_21_4 : pluckerChunk 156 46 46 18 202 21 23 cML_m114_156_46_46_18_21 rIL_m114_156_46_46_18_21 551 40 48 4188284 227081757 = (4188376, 227095736) := by decide +kernel
private theorem hPK_m114_156_46_46_18_21_5 : pluckerChunk 156 46 46 18 202 21 23 cML_m114_156_46_46_18_21 rIL_m114_156_46_46_18_21 551 40 8 4188376 227095736 = (4188376, 227095736) := by decide +kernel
private theorem hPK_m114_156_46_46_18_21_6 : pluckerChunk 156 46 46 18 202 21 23 cML_m114_156_46_46_18_21 rIL_m114_156_46_46_18_21 551 8 0 4188376 227095736 = (4188376, 227095736) := by decide +kernel
theorem hPK_m114_156_46_46_18_21 : pluckerUGFast 156 46 46 18 202 21 = (4188376, 227095736) := by
  apply pluckerUGFast_of_chunk hMF_m114_156_46_46_18_21 hsB_m114_156_46_46_18_21 hML_m114_156_46_46_18_21 hRL_m114_156_46_46_18_21
  rw [show 46 + 202 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_21_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_21_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_21_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_21_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_21_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_21_5]
  exact hPK_m114_156_46_46_18_21_6

private def cML_m94_128_40_40_19_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_m94_128_40_40_19_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422]
private theorem hMF_m94_128_40_40_19_7 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem hsB_m94_128_40_40_19_7 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem hML_m94_128_40_40_19_7 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_m94_128_40_40_19_7 := by decide +kernel
private theorem hRL_m94_128_40_40_19_7 : buildRInf 7 440 200 1 = rIL_m94_128_40_40_19_7 := by decide +kernel
theorem hTS_m94_128_40_40_19_7 : triStatsFast 128 40 40 19 = (47960, 3532870, 1237510) := by decide +kernel
private theorem hTR_m94_128_40_40_19_7_0 : triRankChunk 94 40 40 19 80 49 0 = 536001 := by decide +kernel
private theorem hTR_m94_128_40_40_19_7_1 : triRankChunk 94 40 40 19 49 0 536001 = 1317771 := by decide +kernel
theorem hTR_m94_128_40_40_19_7 : triRankFastB 94 128 40 40 19 = 1317771 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_m94_128_40_40_19_7_0]
  exact hTR_m94_128_40_40_19_7_1
private theorem hPK_m94_128_40_40_19_7_0 : pluckerChunk 128 40 40 19 168 7 20 cML_m94_128_40_40_19_7 rIL_m94_128_40_40_19_7 440 40 168 0 0 = (615601, 6794310) := by decide +kernel
private theorem hPK_m94_128_40_40_19_7_1 : pluckerChunk 128 40 40 19 168 7 20 cML_m94_128_40_40_19_7 rIL_m94_128_40_40_19_7 440 40 128 615601 6794310 = (2015144, 46099212) := by decide +kernel
private theorem hPK_m94_128_40_40_19_7_2 : pluckerChunk 128 40 40 19 168 7 20 cML_m94_128_40_40_19_7 rIL_m94_128_40_40_19_7 440 40 88 2015144 46099212 = (2718704, 92429332) := by decide +kernel
private theorem hPK_m94_128_40_40_19_7_3 : pluckerChunk 128 40 40 19 168 7 20 cML_m94_128_40_40_19_7 rIL_m94_128_40_40_19_7 440 40 48 2718704 92429332 = (2819742, 102327611) := by decide +kernel
private theorem hPK_m94_128_40_40_19_7_4 : pluckerChunk 128 40 40 19 168 7 20 cML_m94_128_40_40_19_7 rIL_m94_128_40_40_19_7 440 40 8 2819742 102327611 = (2819742, 102327611) := by decide +kernel
private theorem hPK_m94_128_40_40_19_7_5 : pluckerChunk 128 40 40 19 168 7 20 cML_m94_128_40_40_19_7 rIL_m94_128_40_40_19_7 440 8 0 2819742 102327611 = (2819742, 102327611) := by decide +kernel
theorem hPK_m94_128_40_40_19_7 : pluckerUGFast 128 40 40 19 168 7 = (2819742, 102327611) := by
  apply pluckerUGFast_of_chunk hMF_m94_128_40_40_19_7 hsB_m94_128_40_40_19_7 hML_m94_128_40_40_19_7 hRL_m94_128_40_40_19_7
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_7_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_7_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_7_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_7_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_7_4]
  exact hPK_m94_128_40_40_19_7_5

private def cML_m89_121_37_37_17_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_m89_121_37_37_17_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357]
private theorem hMF_m89_121_37_37_17_7 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem hsB_m89_121_37_37_17_7 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_m89_121_37_37_17_7 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_m89_121_37_37_17_7 := by decide +kernel
private theorem hRL_m89_121_37_37_17_7 : buildRInf 7 378 200 1 = rIL_m89_121_37_37_17_7 := by decide +kernel
theorem hTS_m89_121_37_37_17_7 : triStatsFast 121 37 37 17 = (39123, 2716812, 931995) := by decide +kernel
private theorem hTR_m89_121_37_37_17_7_0 : triRankChunk 89 37 37 17 80 42 0 = 486060 := by decide +kernel
private theorem hTR_m89_121_37_37_17_7_1 : triRankChunk 89 37 37 17 42 0 486060 = 1024395 := by decide +kernel
theorem hTR_m89_121_37_37_17_7 : triRankFastB 89 121 37 37 17 = 1024395 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_m89_121_37_37_17_7_0]
  exact hTR_m89_121_37_37_17_7_1
private theorem hPK_m89_121_37_37_17_7_0 : pluckerChunk 121 37 37 17 158 7 19 cML_m89_121_37_37_17_7 rIL_m89_121_37_37_17_7 378 40 155 0 0 = (567660, 6329819) := by decide +kernel
private theorem hPK_m89_121_37_37_17_7_1 : pluckerChunk 121 37 37 17 158 7 19 cML_m89_121_37_37_17_7 rIL_m89_121_37_37_17_7 378 40 115 567660 6329819 = (1642324, 39371591) := by decide +kernel
private theorem hPK_m89_121_37_37_17_7_2 : pluckerChunk 121 37 37 17 158 7 19 cML_m89_121_37_37_17_7 rIL_m89_121_37_37_17_7 378 40 75 1642324 39371591 = (2115045, 71613371) := by decide +kernel
private theorem hPK_m89_121_37_37_17_7_3 : pluckerChunk 121 37 37 17 158 7 19 cML_m89_121_37_37_17_7 rIL_m89_121_37_37_17_7 378 40 35 2115045 71613371 = (2148221, 74896303) := by decide +kernel
private theorem hPK_m89_121_37_37_17_7_4 : pluckerChunk 121 37 37 17 158 7 19 cML_m89_121_37_37_17_7 rIL_m89_121_37_37_17_7 378 35 0 2148221 74896303 = (2148221, 74896303) := by decide +kernel
theorem hPK_m89_121_37_37_17_7 : pluckerUGFast 121 37 37 17 158 7 = (2148221, 74896303) := by
  apply pluckerUGFast_of_chunk hMF_m89_121_37_37_17_7 hsB_m89_121_37_37_17_7 hML_m89_121_37_37_17_7 hRL_m89_121_37_37_17_7
  rw [show 37 + 158 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_7_0]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_7_1]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_7_2]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_7_3]
  exact hPK_m89_121_37_37_17_7_4

private def cML_m76_104_31_31_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_m76_104_31_31_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem hMF_m76_104_31_31_14_14 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem hsB_m76_104_31_31_14_14 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_m76_104_31_31_14_14 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_m76_104_31_31_14_14 := by decide +kernel
private theorem hRL_m76_104_31_31_14_14 : buildRInf 14 270 200 1 = rIL_m76_104_31_31_14_14 := by decide +kernel
theorem hTS_m76_104_31_31_14_14 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem hTR_m76_104_31_31_14_14_0 : triRankChunk 76 31 31 14 80 25 0 = 385725 := by decide +kernel
private theorem hTR_m76_104_31_31_14_14_1 : triRankChunk 76 31 31 14 25 0 385725 = 538946 := by decide +kernel
theorem hTR_m76_104_31_31_14_14 : triRankFastB 76 104 31 31 14 = 538946 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m76_104_31_31_14_14_0]
  exact hTR_m76_104_31_31_14_14_1
private theorem hPK_m76_104_31_31_14_14_0 : pluckerChunk 104 31 31 14 135 14 16 cML_m76_104_31_31_14_14 rIL_m76_104_31_31_14_14 270 40 126 0 0 = (381973, 7431542) := by decide +kernel
private theorem hPK_m76_104_31_31_14_14_1 : pluckerChunk 104 31 31 14 135 14 16 cML_m76_104_31_31_14_14 rIL_m76_104_31_31_14_14 270 40 86 381973 7431542 = (843173, 27707442) := by decide +kernel
private theorem hPK_m76_104_31_31_14_14_2 : pluckerChunk 104 31 31 14 135 14 16 cML_m76_104_31_31_14_14 rIL_m76_104_31_31_14_14 270 40 46 843173 27707442 = (915538, 33202635) := by decide +kernel
private theorem hPK_m76_104_31_31_14_14_3 : pluckerChunk 104 31 31 14 135 14 16 cML_m76_104_31_31_14_14 rIL_m76_104_31_31_14_14 270 40 6 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem hPK_m76_104_31_31_14_14_4 : pluckerChunk 104 31 31 14 135 14 16 cML_m76_104_31_31_14_14 rIL_m76_104_31_31_14_14 270 6 0 915538 33202635 = (915538, 33202635) := by decide +kernel
theorem hPK_m76_104_31_31_14_14 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := by
  apply pluckerUGFast_of_chunk hMF_m76_104_31_31_14_14 hsB_m76_104_31_31_14_14 hML_m76_104_31_31_14_14 hRL_m76_104_31_31_14_14
  rw [show 31 + 135 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_14_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_14_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_14_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_14_3]
  exact hPK_m76_104_31_31_14_14_4

private def cML_m68_93_29_29_14_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 149, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_m68_93_29_29_14_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238]
private theorem hMF_m68_93_29_29_14_3 : cFastB 29 29 14 122 29 29 = 240 := by decide +kernel
private theorem hsB_m68_93_29_29_14_3 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_m68_93_29_29_14_3 : buildCMid 29 29 14 122 (nmin (93 + 1) 29) 0 = cML_m68_93_29_29_14_3 := by decide +kernel
private theorem hRL_m68_93_29_29_14_3 : buildRInf 3 240 200 1 = rIL_m68_93_29_29_14_3 := by decide +kernel
theorem hTS_m68_93_29_29_14_3 : triStatsFast 93 29 29 14 = (19080, 1020760, 356120) := by decide +kernel
private theorem hTR_m68_93_29_29_14_3_0 : triRankChunk 68 29 29 14 80 14 0 = 345970 := by decide +kernel
private theorem hTR_m68_93_29_29_14_3_1 : triRankChunk 68 29 29 14 14 0 345970 = 378590 := by decide +kernel
theorem hTR_m68_93_29_29_14_3 : triRankFastB 68 93 29 29 14 = 378590 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_m68_93_29_29_14_3_0]
  exact hTR_m68_93_29_29_14_3_1
private theorem hPK_m68_93_29_29_14_3_0 : pluckerChunk 93 29 29 14 122 3 15 cML_m68_93_29_29_14_3 rIL_m68_93_29_29_14_3 240 40 111 0 0 = (365616, 3000616) := by decide +kernel
private theorem hPK_m68_93_29_29_14_3_1 : pluckerChunk 93 29 29 14 122 3 15 cML_m68_93_29_29_14_3 rIL_m68_93_29_29_14_3 240 40 71 365616 3000616 = (802958, 16574866) := by decide +kernel
private theorem hPK_m68_93_29_29_14_3_2 : pluckerChunk 93 29 29 14 122 3 15 cML_m68_93_29_29_14_3 rIL_m68_93_29_29_14_3 240 40 31 802958 16574866 = (886557, 21873369) := by decide +kernel
private theorem hPK_m68_93_29_29_14_3_3 : pluckerChunk 93 29 29 14 122 3 15 cML_m68_93_29_29_14_3 rIL_m68_93_29_29_14_3 240 31 0 886557 21873369 = (886557, 21873369) := by decide +kernel
theorem hPK_m68_93_29_29_14_3 : pluckerUGFast 93 29 29 14 122 3 = (886557, 21873369) := by
  apply pluckerUGFast_of_chunk hMF_m68_93_29_29_14_3 hsB_m68_93_29_29_14_3 hML_m68_93_29_29_14_3 hRL_m68_93_29_29_14_3
  rw [show 29 + 122 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_m68_93_29_29_14_3_0]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_m68_93_29_29_14_3_1]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_m68_93_29_29_14_3_2]
  exact hPK_m68_93_29_29_14_3_3

private def cML_m61_83_26_26_12_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_m61_83_26_26_12_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192]
private theorem hMF_m61_83_26_26_12_3 : cFastB 26 26 12 109 26 26 = 195 := by decide +kernel
private theorem hsB_m61_83_26_26_12_3 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_m61_83_26_26_12_3 : buildCMid 26 26 12 109 (nmin (83 + 1) 26) 0 = cML_m61_83_26_26_12_3 := by decide +kernel
private theorem hRL_m61_83_26_26_12_3 : buildRInf 3 195 200 1 = rIL_m61_83_26_26_12_3 := by decide +kernel
theorem hTS_m61_83_26_26_12_3 : triStatsFast 83 26 26 12 = (13845, 661375, 230841) := by decide +kernel
private theorem hTR_m61_83_26_26_12_3_0 : triRankChunk 61 26 26 12 80 4 0 = 247154 := by decide +kernel
private theorem hTR_m61_83_26_26_12_3_1 : triRankChunk 61 26 26 12 4 0 247154 = 248329 := by decide +kernel
theorem hTR_m61_83_26_26_12_3 : triRankFastB 61 83 26 26 12 = 248329 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_m61_83_26_26_12_3_0]
  exact hTR_m61_83_26_26_12_3_1
private theorem hPK_m61_83_26_26_12_3_0 : pluckerChunk 83 26 26 12 109 3 13 cML_m61_83_26_26_12_3 rIL_m61_83_26_26_12_3 195 40 95 0 0 = (281776, 2536644) := by decide +kernel
private theorem hPK_m61_83_26_26_12_3_1 : pluckerChunk 83 26 26 12 109 3 13 cML_m61_83_26_26_12_3 rIL_m61_83_26_26_12_3 195 40 55 281776 2536644 = (544891, 11304247) := by decide +kernel
private theorem hPK_m61_83_26_26_12_3_2 : pluckerChunk 83 26 26 12 109 3 13 cML_m61_83_26_26_12_3 rIL_m61_83_26_26_12_3 195 40 15 544891 11304247 = (566424, 12664703) := by decide +kernel
private theorem hPK_m61_83_26_26_12_3_3 : pluckerChunk 83 26 26 12 109 3 13 cML_m61_83_26_26_12_3 rIL_m61_83_26_26_12_3 195 15 0 566424 12664703 = (566424, 12664703) := by decide +kernel
theorem hPK_m61_83_26_26_12_3 : pluckerUGFast 83 26 26 12 109 3 = (566424, 12664703) := by
  apply pluckerUGFast_of_chunk hMF_m61_83_26_26_12_3 hsB_m61_83_26_26_12_3 hML_m61_83_26_26_12_3 hRL_m61_83_26_26_12_3
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m61_83_26_26_12_3_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m61_83_26_26_12_3_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m61_83_26_26_12_3_2]
  exact hPK_m61_83_26_26_12_3_3

private def cML_m54_74_22_22_10_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_m54_74_22_22_10_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem hMF_m54_74_22_22_10_10 : cFastB 22 22 10 96 22 22 = 143 := by decide +kernel
private theorem hsB_m54_74_22_22_10_10 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_m54_74_22_22_10_10 : buildCMid 22 22 10 96 (nmin (74 + 1) 22) 0 = cML_m54_74_22_22_10_10 := by decide +kernel
private theorem hRL_m54_74_22_22_10_10 : buildRInf 10 143 200 1 = rIL_m54_74_22_22_10_10 := by decide +kernel
theorem hTS_m54_74_22_22_10_10 : triStatsFast 74 22 22 10 = (9152, 387244, 128920) := by decide +kernel
private theorem hTR_m54_74_22_22_10_10_0 : triRankChunk 54 22 22 10 75 0 0 = 145507 := by decide +kernel
theorem hTR_m54_74_22_22_10_10 : triRankFastB 54 74 22 22 10 = 145507 := by
  apply triRankFastB_of_chunk
  exact hTR_m54_74_22_22_10_10_0
private theorem hPK_m54_74_22_22_10_10_0 : pluckerChunk 74 22 22 10 96 10 11 cML_m54_74_22_22_10_10 rIL_m54_74_22_22_10_10 143 40 78 0 0 = (167690, 3051099) := by decide +kernel
private theorem hPK_m54_74_22_22_10_10_1 : pluckerChunk 74 22 22 10 96 10 11 cML_m54_74_22_22_10_10 rIL_m54_74_22_22_10_10 143 40 38 167690 3051099 = (247435, 6434945) := by decide +kernel
private theorem hPK_m54_74_22_22_10_10_2 : pluckerChunk 74 22 22 10 96 10 11 cML_m54_74_22_22_10_10 rIL_m54_74_22_22_10_10 143 38 0 247435 6434945 = (247435, 6434945) := by decide +kernel
theorem hPK_m54_74_22_22_10_10 : pluckerUGFast 74 22 22 10 96 10 = (247435, 6434945) := by
  apply pluckerUGFast_of_chunk hMF_m54_74_22_22_10_10 hsB_m54_74_22_22_10_10 hML_m54_74_22_22_10_10 hRL_m54_74_22_22_10_10
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_m54_74_22_22_10_10_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m54_74_22_22_10_10_1]
  exact hPK_m54_74_22_22_10_10_2

end Koala7039
