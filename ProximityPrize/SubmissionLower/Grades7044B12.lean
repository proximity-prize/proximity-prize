import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m203_276_90_90_42_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1246, 1287, 1327, 1366, 1404, 1441, 1477, 1512, 1546, 1579, 1611, 1642, 1672, 1701, 1729, 1756, 1782, 1807, 1831, 1854, 1876, 1897, 1917, 1936, 1954, 1971, 1987, 2002, 2016, 2029, 2041, 2052, 2062, 2071, 2079, 2086, 2092, 2097, 2101, 2104, 2106]
private def rIL_m203_276_90_90_42_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061]
private theorem hMF_m203_276_90_90_42_2 : cFastB 90 90 42 366 90 90 = 2107 := by decide +kernel
private theorem hsB_m203_276_90_90_42_2 : Nat.sqrt 2107 = 45 := by decide +kernel
private theorem hML_m203_276_90_90_42_2 : buildCMid 90 90 42 366 (nmin (276 + 1) 90) 0 = cML_m203_276_90_90_42_2 := by decide +kernel
private theorem hRL_m203_276_90_90_42_2 : buildRInf 2 2107 200 1 = rIL_m203_276_90_90_42_2 := by decide +kernel
theorem hTS_m203_276_90_90_42_2 : triStatsFast 276 90 90 42 = (488824, 78083313, 28443898) := by decide +kernel
private theorem hTR_m203_276_90_90_42_2_0 : triRankChunk 203 90 90 42 80 197 0 = 1193913 := by decide +kernel
private theorem hTR_m203_276_90_90_42_2_1 : triRankChunk 203 90 90 42 80 117 1193913 = 9736647 := by decide +kernel
private theorem hTR_m203_276_90_90_42_2_2 : triRankChunk 203 90 90 42 80 37 9736647 = 27084872 := by decide +kernel
private theorem hTR_m203_276_90_90_42_2_3 : triRankChunk 203 90 90 42 37 0 27084872 = 28693336 := by decide +kernel
theorem hTR_m203_276_90_90_42_2 : triRankFastB 203 276 90 90 42 = 28693336 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_m203_276_90_90_42_2_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_m203_276_90_90_42_2_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_m203_276_90_90_42_2_2]
  exact hTR_m203_276_90_90_42_2_3
private theorem hPK_m203_276_90_90_42_2_0 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 416 0 0 = (1525951, 9153772) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_1 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 376 1525951 9153772 = (10739991, 101043402) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_2 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 336 10739991 101043402 = (28327432, 419776697) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_3 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 296 28327432 419776697 = (44195303, 1104275192) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_4 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 256 44195303 1104275192 = (56884987, 2122111677) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_5 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 216 56884987 2122111677 = (66204767, 3238092337) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_6 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 176 66204767 3238092337 = (72153423, 4182702753) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_7 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 136 72153423 4182702753 = (74861573, 4714666867) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_8 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 96 74861573 4714666867 = (75330923, 4823319414) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_9 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 56 75330923 4823319414 = (75330923, 4823319414) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_10 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 40 16 75330923 4823319414 = (75330923, 4823319414) := by decide +kernel
private theorem hPK_m203_276_90_90_42_2_11 : pluckerChunk 276 90 90 42 366 2 45 cML_m203_276_90_90_42_2 rIL_m203_276_90_90_42_2 2107 16 0 75330923 4823319414 = (75330923, 4823319414) := by decide +kernel
theorem hPK_m203_276_90_90_42_2 : pluckerUGFast 276 90 90 42 366 2 = (75330923, 4823319414) := by
  apply pluckerUGFast_of_chunk hMF_m203_276_90_90_42_2 hsB_m203_276_90_90_42_2 hML_m203_276_90_90_42_2 hRL_m203_276_90_90_42_2
  rw [show 90 + 366 = 40 + 416 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_0]
  rw [show 416 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_1]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_2]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_3]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_4]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_5]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_6]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_7]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_8]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_9]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m203_276_90_90_42_2_10]
  exact hPK_m203_276_90_90_42_2_11

private def cML_m191_260_84_84_40_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1065, 1104, 1142, 1179, 1215, 1250, 1284, 1317, 1349, 1380, 1410, 1439, 1467, 1494, 1520, 1545, 1569, 1592, 1614, 1635, 1655, 1674, 1692, 1709, 1725, 1740, 1754, 1767, 1779, 1790, 1800, 1809, 1817, 1824, 1830, 1835, 1839, 1842, 1844]
private def rIL_m191_260_84_84_40_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803]
private theorem hMF_m191_260_84_84_40_1 : cFastB 84 84 40 344 84 84 = 1845 := by decide +kernel
private theorem hsB_m191_260_84_84_40_1 : Nat.sqrt 1845 = 42 := by decide +kernel
private theorem hML_m191_260_84_84_40_1 : buildCMid 84 84 40 344 (nmin (260 + 1) 84) 0 = cML_m191_260_84_84_40_1 := by decide +kernel
private theorem hRL_m191_260_84_84_40_1 : buildRInf 1 1845 200 1 = rIL_m191_260_84_84_40_1 := by decide +kernel
theorem hTS_m191_260_84_84_40_1 : triStatsFast 260 84 84 40 = (404055, 60727560, 21967800) := by decide +kernel
private theorem hTR_m191_260_84_84_40_1_0 : triRankChunk 191 84 84 40 80 181 0 = 1086313 := by decide +kernel
private theorem hTR_m191_260_84_84_40_1_1 : triRankChunk 191 84 84 40 80 101 1086313 = 8974510 := by decide +kernel
private theorem hTR_m191_260_84_84_40_1_2 : triRankChunk 191 84 84 40 80 21 8974510 = 22010159 := by decide +kernel
private theorem hTR_m191_260_84_84_40_1_3 : triRankChunk 191 84 84 40 21 0 22010159 = 22321855 := by decide +kernel
theorem hTR_m191_260_84_84_40_1 : triRankFastB 191 260 84 84 40 = 22321855 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_m191_260_84_84_40_1_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_m191_260_84_84_40_1_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_m191_260_84_84_40_1_2]
  exact hTR_m191_260_84_84_40_1_3
private theorem hPK_m191_260_84_84_40_1_0 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 388 0 0 = (1436701, 7183986) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_1 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 348 1436701 7183986 = (10063491, 84689076) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_2 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 308 10063491 84689076 = (24780700, 359712989) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_3 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 268 24780700 359712989 = (37484002, 945090614) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_4 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 228 37484002 945090614 = (47329711, 1774342047) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_5 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 188 47329711 1774342047 = (54223451, 2626681207) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_6 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 148 54223451 2626681207 = (58171361, 3267094774) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_7 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 108 58171361 3267094774 = (59498441, 3530907469) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_8 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 68 59498441 3530907469 = (59569523, 3547449947) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_9 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 40 28 59569523 3547449947 = (59569523, 3547449947) := by decide +kernel
private theorem hPK_m191_260_84_84_40_1_10 : pluckerChunk 260 84 84 40 344 1 42 cML_m191_260_84_84_40_1 rIL_m191_260_84_84_40_1 1845 28 0 59569523 3547449947 = (59569523, 3547449947) := by decide +kernel
theorem hPK_m191_260_84_84_40_1 : pluckerUGFast 260 84 84 40 344 1 = (59569523, 3547449947) := by
  apply pluckerUGFast_of_chunk hMF_m191_260_84_84_40_1 hsB_m191_260_84_84_40_1 hML_m191_260_84_84_40_1 hRL_m191_260_84_84_40_1
  rw [show 84 + 344 = 40 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_0]
  rw [show 388 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_1]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_2]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_3]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_4]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_5]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_6]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_7]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_8]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_m191_260_84_84_40_1_9]
  exact hPK_m191_260_84_84_40_1_10

private def cML_m188_256_83_83_39_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797, 1799]
private def rIL_m188_256_83_83_39_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761]
private theorem hMF_m188_256_83_83_39_1 : cFastB 83 83 39 339 83 83 = 1800 := by decide +kernel
private theorem hsB_m188_256_83_83_39_1 : Nat.sqrt 1800 = 42 := by decide +kernel
private theorem hML_m188_256_83_83_39_1 : buildCMid 83 83 39 339 (nmin (256 + 1) 83) 0 = cML_m188_256_83_83_39_1 := by decide +kernel
private theorem hRL_m188_256_83_83_39_1 : buildRInf 1 1800 200 1 = rIL_m188_256_83_83_39_1 := by decide +kernel
theorem hTS_m188_256_83_83_39_1 : triStatsFast 256 83 83 39 = (387900, 57428400, 20821220) := by decide +kernel
private theorem hTR_m188_256_83_83_39_1_0 : triRankChunk 188 83 83 39 80 177 0 = 1080441 := by decide +kernel
private theorem hTR_m188_256_83_83_39_1_1 : triRankChunk 188 83 83 39 80 97 1080441 = 8887195 := by decide +kernel
private theorem hTR_m188_256_83_83_39_1_2 : triRankChunk 188 83 83 39 80 17 8887195 = 20901451 := by decide +kernel
private theorem hTR_m188_256_83_83_39_1_3 : triRankChunk 188 83 83 39 17 0 20901451 = 21071995 := by decide +kernel
theorem hTR_m188_256_83_83_39_1 : triRankFastB 188 256 83 83 39 = 21071995 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_m188_256_83_83_39_1_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_m188_256_83_83_39_1_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_m188_256_83_83_39_1_2]
  exact hTR_m188_256_83_83_39_1_3
private theorem hPK_m188_256_83_83_39_1_0 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 382 0 0 = (1412901, 7065630) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_1 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 342 1412901 7065630 = (9883091, 83191920) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_2 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 302 9883091 83191920 = (23988686, 352421342) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_3 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 262 23988686 352421342 = (36056691, 920305484) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_4 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 222 36056691 920305484 = (45323846, 1711598781) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_5 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 182 45323846 1711598781 = (51711006, 2508424341) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_6 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 142 51711006 2508424341 = (55229930, 3082574752) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_7 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 102 55229930 3082574752 = (56283950, 3292731423) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_8 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 62 56283950 3292731423 = (56316470, 3300333475) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_9 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 40 22 56316470 3300333475 = (56316470, 3300333475) := by decide +kernel
private theorem hPK_m188_256_83_83_39_1_10 : pluckerChunk 256 83 83 39 339 1 42 cML_m188_256_83_83_39_1 rIL_m188_256_83_83_39_1 1800 22 0 56316470 3300333475 = (56316470, 3300333475) := by decide +kernel
theorem hPK_m188_256_83_83_39_1 : pluckerUGFast 256 83 83 39 339 1 = (56316470, 3300333475) := by
  apply pluckerUGFast_of_chunk hMF_m188_256_83_83_39_1 hsB_m188_256_83_83_39_1 hML_m188_256_83_83_39_1 hRL_m188_256_83_83_39_1
  rw [show 83 + 339 = 40 + 382 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_0]
  rw [show 382 = 40 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_1]
  rw [show 342 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_2]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_3]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_4]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_5]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_6]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_7]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_8]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_83_83_39_1_9]
  exact hPK_m188_256_83_83_39_1_10

private def cML_m166_226_72_72_36_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_m166_226_72_72_36_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366]
private theorem hMF_m166_226_72_72_36_36 : cFastB 72 72 36 298 72 72 = 1369 := by decide +kernel
private theorem hsB_m166_226_72_72_36_36 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem hML_m166_226_72_72_36_36 : buildCMid 72 72 36 298 (nmin (226 + 1) 72) 0 = cML_m166_226_72_72_36_36 := by decide +kernel
private theorem hRL_m166_226_72_72_36_36 : buildRInf 36 1369 200 1 = rIL_m166_226_72_72_36_36 := by decide +kernel
theorem hTS_m166_226_72_72_36_36 : triStatsFast 226 72 72 36 = (261479, 34097683, 12196458) := by decide +kernel
private theorem hTR_m166_226_72_72_36_36_0 : triRankChunk 166 72 72 36 80 147 0 = 919005 := by decide +kernel
private theorem hTR_m166_226_72_72_36_36_1 : triRankChunk 166 72 72 36 80 67 919005 = 7553005 := by decide +kernel
private theorem hTR_m166_226_72_72_36_36_2 : triRankChunk 166 72 72 36 67 0 7553005 = 12592986 := by decide +kernel
theorem hTR_m166_226_72_72_36_36 : triRankFastB 166 226 72 72 36 = 12592986 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_m166_226_72_72_36_36_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_m166_226_72_72_36_36_1]
  exact hTR_m166_226_72_72_36_36_2
private theorem hPK_m166_226_72_72_36_36_0 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 330 0 0 = (1026151, 41057630) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_1 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 290 1026151 41057630 = (6781750, 299415630) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_2 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 250 6781750 299415630 = (13271237, 765996888) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_3 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 210 13271237 765996888 = (17570297, 1245755208) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_4 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 170 17570297 1245755208 = (19679582, 1563543859) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_5 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 130 19679582 1563543859 = (19983246, 1620036937) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_6 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 90 19983246 1620036937 = (19983246, 1620036937) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_7 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 50 19983246 1620036937 = (19983246, 1620036937) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_8 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 40 10 19983246 1620036937 = (19983246, 1620036937) := by decide +kernel
private theorem hPK_m166_226_72_72_36_36_9 : pluckerChunk 226 72 72 36 298 36 37 cML_m166_226_72_72_36_36 rIL_m166_226_72_72_36_36 1369 10 0 19983246 1620036937 = (19983246, 1620036937) := by decide +kernel
theorem hPK_m166_226_72_72_36_36 : pluckerUGFast 226 72 72 36 298 36 = (19983246, 1620036937) := by
  apply pluckerUGFast_of_chunk hMF_m166_226_72_72_36_36 hsB_m166_226_72_72_36_36 hML_m166_226_72_72_36_36 hRL_m166_226_72_72_36_36
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_36_8]
  exact hPK_m166_226_72_72_36_36_9

private def cML_m159_216_69_69_32_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_m159_216_69_69_32_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909, 957, 1006, 1055, 1105, 1155, 1206]
private theorem hMF_m159_216_69_69_32_30 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem hsB_m159_216_69_69_32_30 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_m159_216_69_69_32_30 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_m159_216_69_69_32_30 := by decide +kernel
private theorem hRL_m159_216_69_69_32_30 : buildRInf 30 1254 200 1 = rIL_m159_216_69_69_32_30 := by decide +kernel
theorem hTS_m159_216_69_69_32_30 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem hTR_m159_216_69_69_32_30_0 : triRankChunk 159 69 69 32 80 137 0 = 898406 := by decide +kernel
private theorem hTR_m159_216_69_69_32_30_1 : triRankChunk 159 69 69 32 80 57 898406 = 7208325 := by decide +kernel
private theorem hTR_m159_216_69_69_32_30_2 : triRankChunk 159 69 69 32 57 0 7208325 = 10586153 := by decide +kernel
theorem hTR_m159_216_69_69_32_30 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_m159_216_69_69_32_30_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_m159_216_69_69_32_30_1]
  exact hTR_m159_216_69_69_32_30_2
private theorem hPK_m159_216_69_69_32_30_0 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 314 0 0 = (1002351, 34092168) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_1 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 274 1002351 34092168 = (6445263, 249446034) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_2 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 234 6445263 249446034 = (12134623, 638614134) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_3 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 194 12134623 638614134 = (15817583, 1036507034) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_4 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 154 15817583 1036507034 = (17496544, 1282973728) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_5 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 114 17496544 1282973728 = (17667693, 1314052297) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_6 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 74 17667693 1314052297 = (17667693, 1314052297) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_7 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 40 34 17667693 1314052297 = (17667693, 1314052297) := by decide +kernel
private theorem hPK_m159_216_69_69_32_30_8 : pluckerChunk 216 69 69 32 285 30 35 cML_m159_216_69_69_32_30 rIL_m159_216_69_69_32_30 1254 34 0 17667693 1314052297 = (17667693, 1314052297) := by decide +kernel
theorem hPK_m159_216_69_69_32_30 : pluckerUGFast 216 69 69 32 285 30 = (17667693, 1314052297) := by
  apply pluckerUGFast_of_chunk hMF_m159_216_69_69_32_30 hsB_m159_216_69_69_32_30 hML_m159_216_69_69_32_30 hRL_m159_216_69_69_32_30
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_m159_216_69_69_32_30_7]
  exact hPK_m159_216_69_69_32_30_8

private def cML_m149_203_65_65_29_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_m149_203_65_65_29_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090]
private theorem hMF_m149_203_65_65_29_9 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem hsB_m149_203_65_65_29_9 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_m149_203_65_65_29_9 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_m149_203_65_65_29_9 := by decide +kernel
private theorem hRL_m149_203_65_65_29_9 : buildRInf 9 1110 200 1 = rIL_m149_203_65_65_29_9 := by decide +kernel
theorem hTS_m149_203_65_65_29_9 : triStatsFast 203 65 65 29 = (190365, 22310630, 7966565) := by decide +kernel
private theorem hTR_m149_203_65_65_29_9_0 : triRankChunk 149 65 65 29 80 124 0 = 837844 := by decide +kernel
private theorem hTR_m149_203_65_65_29_9_1 : triRankChunk 149 65 65 29 80 44 837844 = 6518010 := by decide +kernel
private theorem hTR_m149_203_65_65_29_9_2 : triRankChunk 149 65 65 29 44 0 6518010 = 8220065 := by decide +kernel
theorem hTR_m149_203_65_65_29_9 : triRankFastB 149 203 65 65 29 = 8220065 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_65_65_29_9_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_65_65_29_9_1]
  exact hTR_m149_203_65_65_29_9_2
private theorem hPK_m149_203_65_65_29_9_0 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 293 0 0 = (1049951, 13660309) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_1 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 253 1049951 13660309 = (6528485, 116424888) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_2 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 213 6528485 116424888 = (12100274, 367859580) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_3 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 173 12100274 367859580 = (15912074, 688767880) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_4 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 133 15912074 688767880 = (17947955, 939007754) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_5 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 93 17947955 939007754 = (18413700, 1012679110) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_6 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 53 18413700 1012679110 = (18414689, 1012871499) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_7 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 40 13 18414689 1012871499 = (18414689, 1012871499) := by decide +kernel
private theorem hPK_m149_203_65_65_29_9_8 : pluckerChunk 203 65 65 29 268 9 33 cML_m149_203_65_65_29_9 rIL_m149_203_65_65_29_9 1110 13 0 18414689 1012871499 = (18414689, 1012871499) := by decide +kernel
theorem hPK_m149_203_65_65_29_9 : pluckerUGFast 203 65 65 29 268 9 = (18414689, 1012871499) := by
  apply pluckerUGFast_of_chunk hMF_m149_203_65_65_29_9 hsB_m149_203_65_65_29_9 hML_m149_203_65_65_29_9 hRL_m149_203_65_65_29_9
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_9_7]
  exact hPK_m149_203_65_65_29_9_8

private def cML_m145_198_62_62_27_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_m145_198_62_62_27_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 971]
private theorem hMF_m145_198_62_62_27_34 : cFastB 62 62 27 260 62 62 = 1008 := by decide +kernel
private theorem hsB_m145_198_62_62_27_34 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_m145_198_62_62_27_34 : buildCMid 62 62 27 260 (nmin (198 + 1) 62) 0 = cML_m145_198_62_62_27_34 := by decide +kernel
private theorem hRL_m145_198_62_62_27_34 : buildRInf 34 1008 200 1 = rIL_m145_198_62_62_27_34 := by decide +kernel
theorem hTS_m145_198_62_62_27_34 : triStatsFast 198 62 62 27 = (169344, 19302612, 6747384) := by decide +kernel
private theorem hTR_m145_198_62_62_27_34_0 : triRankChunk 145 62 62 27 80 119 0 = 755882 := by decide +kernel
private theorem hTR_m145_198_62_62_27_34_1 : triRankChunk 145 62 62 27 80 39 755882 = 5914551 := by decide +kernel
private theorem hTR_m145_198_62_62_27_34_2 : triRankChunk 145 62 62 27 39 0 5914551 = 7124049 := by decide +kernel
theorem hTR_m145_198_62_62_27_34 : triRankFastB 145 198 62 62 27 = 7124049 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_m145_198_62_62_27_34_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_m145_198_62_62_27_34_1]
  exact hTR_m145_198_62_62_27_34_2
private theorem hPK_m145_198_62_62_27_34_0 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 282 0 0 = (871451, 33130914) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_1 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 242 871451 33130914 = (5035222, 224074370) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_2 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 202 5035222 224074370 = (8601062, 504385890) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_3 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 162 8601062 504385890 = (10554102, 734502204) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_4 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 122 10554102 734502204 = (10999318, 802858470) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_5 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 82 10999318 802858470 = (10999318, 802858470) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_6 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 42 10999318 802858470 = (10999318, 802858470) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_7 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 40 2 10999318 802858470 = (10999318, 802858470) := by decide +kernel
private theorem hPK_m145_198_62_62_27_34_8 : pluckerChunk 198 62 62 27 260 34 31 cML_m145_198_62_62_27_34 rIL_m145_198_62_62_27_34 1008 2 0 10999318 802858470 = (10999318, 802858470) := by decide +kernel
theorem hPK_m145_198_62_62_27_34 : pluckerUGFast 198 62 62 27 260 34 = (10999318, 802858470) := by
  apply pluckerUGFast_of_chunk hMF_m145_198_62_62_27_34 hsB_m145_198_62_62_27_34 hML_m145_198_62_62_27_34 hRL_m145_198_62_62_27_34
  rw [show 62 + 260 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_34_7]
  exact hPK_m145_198_62_62_27_34_8

private def cML_m138_188_58_58_23_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m138_188_58_58_23_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem hMF_m138_188_58_58_23_25 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem hsB_m138_188_58_58_23_25 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m138_188_58_58_23_25 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_m138_188_58_58_23_25 := by decide +kernel
private theorem hRL_m138_188_58_58_23_25 : buildRInf 25 864 200 1 = rIL_m138_188_58_58_23_25 := by decide +kernel
theorem hTS_m138_188_58_58_23_25 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem hTR_m138_188_58_58_23_25_0 : triRankChunk 138 58 58 23 80 109 0 = 688296 := by decide +kernel
private theorem hTR_m138_188_58_58_23_25_1 : triRankChunk 138 58 58 23 80 29 688296 = 5049345 := by decide +kernel
private theorem hTR_m138_188_58_58_23_25_2 : triRankChunk 138 58 58 23 29 0 5049345 = 5571375 := by decide +kernel
theorem hTR_m138_188_58_58_23_25 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_23_25_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_23_25_1]
  exact hTR_m138_188_58_58_23_25_2
private theorem hPK_m138_188_58_58_23_25_0 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 40 264 0 0 = (865501, 25115466) := by decide +kernel
private theorem hPK_m138_188_58_58_23_25_1 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 40 224 865501 25115466 = (4608764, 169314724) := by decide +kernel
private theorem hPK_m138_188_58_58_23_25_2 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 40 184 4608764 169314724 = (7572444, 386287084) := by decide +kernel
private theorem hPK_m138_188_58_58_23_25_3 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 40 144 7572444 386287084 = (9153724, 563873838) := by decide +kernel
private theorem hPK_m138_188_58_58_23_25_4 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 40 104 9153724 563873838 = (9468951, 610295285) := by decide +kernel
private theorem hPK_m138_188_58_58_23_25_5 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 40 64 9468951 610295285 = (9468951, 610295285) := by decide +kernel
private theorem hPK_m138_188_58_58_23_25_6 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 40 24 9468951 610295285 = (9468951, 610295285) := by decide +kernel
private theorem hPK_m138_188_58_58_23_25_7 : pluckerChunk 188 58 58 23 246 25 29 cML_m138_188_58_58_23_25 rIL_m138_188_58_58_23_25 864 24 0 9468951 610295285 = (9468951, 610295285) := by decide +kernel
theorem hPK_m138_188_58_58_23_25 : pluckerUGFast 188 58 58 23 246 25 = (9468951, 610295285) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_58_58_23_25 hsB_m138_188_58_58_23_25 hML_m138_188_58_58_23_25 hRL_m138_188_58_58_23_25
  rw [show 58 + 246 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_25_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_25_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_25_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_25_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_25_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_25_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_25_6]
  exact hPK_m138_188_58_58_23_25_7

private def cML_m134_183_56_56_25_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_m134_183_56_56_25_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802]
private theorem hMF_m134_183_56_56_25_27 : cFastB 56 56 25 239 56 56 = 832 := by decide +kernel
private theorem hsB_m134_183_56_56_25_27 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_m134_183_56_56_25_27 : buildCMid 56 56 25 239 (nmin (183 + 1) 56) 0 = cML_m134_183_56_56_25_27 := by decide +kernel
private theorem hRL_m134_183_56_56_25_27 : buildRInf 27 832 200 1 = rIL_m134_183_56_56_25_27 := by decide +kernel
theorem hTS_m134_183_56_56_25_27 : triStatsFast 183 56 56 25 = (129792, 13634192, 4682548) := by decide +kernel
private theorem hTR_m134_183_56_56_25_27_0 : triRankChunk 134 56 56 25 80 104 0 = 669970 := by decide +kernel
private theorem hTR_m134_183_56_56_25_27_1 : triRankChunk 134 56 56 25 80 24 669970 = 4764551 := by decide +kernel
private theorem hTR_m134_183_56_56_25_27_2 : triRankChunk 134 56 56 25 24 0 4764551 = 5068101 := by decide +kernel
theorem hTR_m134_183_56_56_25_27 : triRankFastB 134 183 56 56 25 = 5068101 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_56_56_25_27_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_56_56_25_27_1]
  exact hTR_m134_183_56_56_25_27_2
private theorem hPK_m134_183_56_56_25_27_0 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 40 255 0 0 = (823851, 25556445) := by decide +kernel
private theorem hPK_m134_183_56_56_25_27_1 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 40 215 823851 25556445 = (4276254, 167761427) := by decide +kernel
private theorem hPK_m134_183_56_56_25_27_2 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 40 175 4276254 167761427 = (6880174, 367109787) := by decide +kernel
private theorem hPK_m134_183_56_56_25_27_3 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 40 135 6880174 367109787 = (8152910, 513857468) := by decide +kernel
private theorem hPK_m134_183_56_56_25_27_4 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 40 95 8152910 513857468 = (8317285, 538345176) := by decide +kernel
private theorem hPK_m134_183_56_56_25_27_5 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 40 55 8317285 538345176 = (8317285, 538345176) := by decide +kernel
private theorem hPK_m134_183_56_56_25_27_6 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 40 15 8317285 538345176 = (8317285, 538345176) := by decide +kernel
private theorem hPK_m134_183_56_56_25_27_7 : pluckerChunk 183 56 56 25 239 27 28 cML_m134_183_56_56_25_27 rIL_m134_183_56_56_25_27 832 15 0 8317285 538345176 = (8317285, 538345176) := by decide +kernel
theorem hPK_m134_183_56_56_25_27 : pluckerUGFast 183 56 56 25 239 27 = (8317285, 538345176) := by
  apply pluckerUGFast_of_chunk hMF_m134_183_56_56_25_27 hsB_m134_183_56_56_25_27 hML_m134_183_56_56_25_27 hRL_m134_183_56_56_25_27
  rw [show 56 + 239 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_27_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_27_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_27_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_27_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_27_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_27_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_27_6]
  exact hPK_m134_183_56_56_25_27_7

private def cML_m130_177_55_55_25_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_m130_177_55_55_25_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796]
private theorem hMF_m130_177_55_55_25_15 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem hsB_m130_177_55_55_25_15 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_m130_177_55_55_25_15 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_m130_177_55_55_25_15 := by decide +kernel
private theorem hRL_m130_177_55_55_25_15 : buildRInf 15 806 200 1 = rIL_m130_177_55_55_25_15 := by decide +kernel
theorem hTS_m130_177_55_55_25_15 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem hTR_m130_177_55_55_25_15_0 : triRankChunk 130 55 55 25 80 98 0 = 692798 := by decide +kernel
private theorem hTR_m130_177_55_55_25_15_1 : triRankChunk 130 55 55 25 80 18 692798 = 4468750 := by decide +kernel
private theorem hTR_m130_177_55_55_25_15_2 : triRankChunk 130 55 55 25 18 0 4468750 = 4602415 := by decide +kernel
theorem hTR_m130_177_55_55_25_15 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_15_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_15_1]
  exact hTR_m130_177_55_55_25_15_2
private theorem hPK_m130_177_55_55_25_15_0 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 40 247 0 0 = (859551, 16347567) := by decide +kernel
private theorem hPK_m130_177_55_55_25_15_1 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 40 207 859551 16347567 = (4433581, 119747867) := by decide +kernel
private theorem hPK_m130_177_55_55_25_15_2 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 40 167 4433581 119747867 = (7184861, 295598807) := by decide +kernel
private theorem hPK_m130_177_55_55_25_15_3 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 40 127 7184861 295598807 = (8646541, 445883346) := by decide +kernel
private theorem hPK_m130_177_55_55_25_15_4 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 40 87 8646541 445883346 = (8938316, 485942866) := by decide +kernel
private theorem hPK_m130_177_55_55_25_15_5 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 40 47 8938316 485942866 = (8938316, 485942866) := by decide +kernel
private theorem hPK_m130_177_55_55_25_15_6 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 40 7 8938316 485942866 = (8938316, 485942866) := by decide +kernel
private theorem hPK_m130_177_55_55_25_15_7 : pluckerChunk 177 55 55 25 232 15 28 cML_m130_177_55_55_25_15 rIL_m130_177_55_55_25_15 806 7 0 8938316 485942866 = (8938316, 485942866) := by decide +kernel
theorem hPK_m130_177_55_55_25_15 : pluckerUGFast 177 55 55 25 232 15 = (8938316, 485942866) := by
  apply pluckerUGFast_of_chunk hMF_m130_177_55_55_25_15 hsB_m130_177_55_55_25_15 hML_m130_177_55_55_25_15 hRL_m130_177_55_55_25_15
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_15_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_15_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_15_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_15_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_15_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_15_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_15_6]
  exact hPK_m130_177_55_55_25_15_7

private def cML_m124_169_52_52_23_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_m124_169_52_52_23_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697]
private theorem hMF_m124_169_52_52_23_17 : cFastB 52 52 23 221 52 52 = 720 := by decide +kernel
private theorem hsB_m124_169_52_52_23_17 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_m124_169_52_52_23_17 : buildCMid 52 52 23 221 (nmin (169 + 1) 52) 0 = cML_m124_169_52_52_23_17 := by decide +kernel
private theorem hRL_m124_169_52_52_23_17 : buildRInf 17 720 200 1 = rIL_m124_169_52_52_23_17 := by decide +kernel
theorem hTS_m124_169_52_52_23_17 : triStatsFast 169 52 52 23 = (103680, 10064580, 3468360) := by decide +kernel
private theorem hTR_m124_169_52_52_23_17_0 : triRankChunk 124 52 52 23 80 90 0 = 644640 := by decide +kernel
private theorem hTR_m124_169_52_52_23_17_1 : triRankChunk 124 52 52 23 80 10 644640 = 3729359 := by decide +kernel
private theorem hTR_m124_169_52_52_23_17_2 : triRankChunk 124 52 52 23 10 0 3729359 = 3755154 := by decide +kernel
theorem hTR_m124_169_52_52_23_17 : triRankFastB 124 169 52 52 23 = 3755154 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_23_17_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_23_17_1]
  exact hTR_m124_169_52_52_23_17_2
private theorem hPK_m124_169_52_52_23_17_0 : pluckerChunk 169 52 52 23 221 17 26 cML_m124_169_52_52_23_17 rIL_m124_169_52_52_23_17 720 40 233 0 0 = (800051, 16818779) := by decide +kernel
private theorem hPK_m124_169_52_52_23_17_1 : pluckerChunk 169 52 52 23 221 17 26 cML_m124_169_52_52_23_17 rIL_m124_169_52_52_23_17 720 40 193 800051 16818779 = (3805849, 114991205) := by decide +kernel
private theorem hPK_m124_169_52_52_23_17_2 : pluckerChunk 169 52 52 23 221 17 26 cML_m124_169_52_52_23_17 rIL_m124_169_52_52_23_17 720 40 153 3805849 114991205 = (5919409, 261233365) := by decide +kernel
private theorem hPK_m124_169_52_52_23_17_3 : pluckerChunk 169 52 52 23 221 17 26 cML_m124_169_52_52_23_17 rIL_m124_169_52_52_23_17 720 40 113 5919409 261233365 = (6881225, 364621493) := by decide +kernel
private theorem hPK_m124_169_52_52_23_17_4 : pluckerChunk 169 52 52 23 221 17 26 cML_m124_169_52_52_23_17 rIL_m124_169_52_52_23_17 720 40 73 6881225 364621493 = (6968684, 376892220) := by decide +kernel
private theorem hPK_m124_169_52_52_23_17_5 : pluckerChunk 169 52 52 23 221 17 26 cML_m124_169_52_52_23_17 rIL_m124_169_52_52_23_17 720 40 33 6968684 376892220 = (6968684, 376892220) := by decide +kernel
private theorem hPK_m124_169_52_52_23_17_6 : pluckerChunk 169 52 52 23 221 17 26 cML_m124_169_52_52_23_17 rIL_m124_169_52_52_23_17 720 33 0 6968684 376892220 = (6968684, 376892220) := by decide +kernel
theorem hPK_m124_169_52_52_23_17 : pluckerUGFast 169 52 52 23 221 17 = (6968684, 376892220) := by
  apply pluckerUGFast_of_chunk hMF_m124_169_52_52_23_17 hsB_m124_169_52_52_23_17 hML_m124_169_52_52_23_17 hRL_m124_169_52_52_23_17
  rw [show 52 + 221 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_17_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_17_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_17_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_17_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_17_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_23_17_5]
  exact hPK_m124_169_52_52_23_17_6

private def cML_m106_144_46_46_21_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_m106_144_46_46_21_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555]
private theorem hMF_m106_144_46_46_21_5 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem hsB_m106_144_46_46_21_5 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_m106_144_46_46_21_5 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_m106_144_46_46_21_5 := by decide +kernel
private theorem hRL_m106_144_46_46_21_5 : buildRInf 5 572 200 1 = rIL_m106_144_46_46_21_5 := by decide +kernel
theorem hTS_m106_144_46_46_21_5 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem hTR_m106_144_46_46_21_5_0 : triRankChunk 106 46 46 21 80 65 0 = 629327 := by decide +kernel
private theorem hTR_m106_144_46_46_21_5_1 : triRankChunk 106 46 46 21 65 0 629327 = 2158447 := by decide +kernel
theorem hTR_m106_144_46_46_21_5 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_m106_144_46_46_21_5_0]
  exact hTR_m106_144_46_46_21_5_1
private theorem hPK_m106_144_46_46_21_5_0 : pluckerChunk 144 46 46 21 190 5 23 cML_m106_144_46_46_21_5 rIL_m106_144_46_46_21_5 572 40 196 0 0 = (722701, 6524110) := by decide +kernel
private theorem hPK_m106_144_46_46_21_5_1 : pluckerChunk 144 46 46 21 190 5 23 cML_m106_144_46_46_21_5 rIL_m106_144_46_46_21_5 572 40 156 722701 6524110 = (2974656, 53960329) := by decide +kernel
private theorem hPK_m106_144_46_46_21_5_2 : pluckerChunk 144 46 46 21 190 5 23 cML_m106_144_46_46_21_5 rIL_m106_144_46_46_21_5 572 40 116 2974656 53960329 = (4416456, 135932729) := by decide +kernel
private theorem hPK_m106_144_46_46_21_5_3 : pluckerChunk 144 46 46 21 190 5 23 cML_m106_144_46_46_21_5 rIL_m106_144_46_46_21_5 572 40 76 4416456 135932729 = (4952831, 186116305) := by decide +kernel
private theorem hPK_m106_144_46_46_21_5_4 : pluckerChunk 144 46 46 21 190 5 23 cML_m106_144_46_46_21_5 rIL_m106_144_46_46_21_5 572 40 36 4952831 186116305 = (4973672, 188712672) := by decide +kernel
private theorem hPK_m106_144_46_46_21_5_5 : pluckerChunk 144 46 46 21 190 5 23 cML_m106_144_46_46_21_5 rIL_m106_144_46_46_21_5 572 36 0 4973672 188712672 = (4973672, 188712672) := by decide +kernel
theorem hPK_m106_144_46_46_21_5 : pluckerUGFast 144 46 46 21 190 5 = (4973672, 188712672) := by
  apply pluckerUGFast_of_chunk hMF_m106_144_46_46_21_5 hsB_m106_144_46_46_21_5 hML_m106_144_46_46_21_5 hRL_m106_144_46_46_21_5
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_m106_144_46_46_21_5_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_m106_144_46_46_21_5_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m106_144_46_46_21_5_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m106_144_46_46_21_5_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m106_144_46_46_21_5_4]
  exact hPK_m106_144_46_46_21_5_5

private def cML_m99_135_40_40_16_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_m99_135_40_40_16_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_m99_135_40_40_16_16 : cFastB 40 40 16 175 40 40 = 425 := by decide +kernel
private theorem hsB_m99_135_40_40_16_16 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem hML_m99_135_40_40_16_16 : buildCMid 40 40 16 175 (nmin (135 + 1) 40) 0 = cML_m99_135_40_40_16_16 := by decide +kernel
private theorem hRL_m99_135_40_40_16_16 : buildRInf 16 425 200 1 = rIL_m99_135_40_40_16_16 := by decide +kernel
theorem hTS_m99_135_40_40_16_16 : triStatsFast 135 40 40 16 = (49300, 3804600, 1253444) := by decide +kernel
private theorem hTR_m99_135_40_40_16_16_0 : triRankChunk 99 40 40 16 80 56 0 = 480104 := by decide +kernel
private theorem hTR_m99_135_40_40_16_16_1 : triRankChunk 99 40 40 16 56 0 480104 = 1437204 := by decide +kernel
theorem hTR_m99_135_40_40_16_16 : triRankFastB 99 135 40 40 16 = 1437204 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_m99_135_40_40_16_16_0]
  exact hTR_m99_135_40_40_16_16_1
private theorem hPK_m99_135_40_40_16_16_0 : pluckerChunk 135 40 40 16 175 16 20 cML_m99_135_40_40_16_16 rIL_m99_135_40_40_16_16 425 40 175 0 0 = (600096, 12055170) := by decide +kernel
private theorem hPK_m99_135_40_40_16_16_1 : pluckerChunk 135 40 40 16 175 16 20 cML_m99_135_40_40_16_16 rIL_m99_135_40_40_16_16 425 40 135 600096 12055170 = (1875727, 62403487) := by decide +kernel
private theorem hPK_m99_135_40_40_16_16_2 : pluckerChunk 135 40 40 16 175 16 20 cML_m99_135_40_40_16_16 rIL_m99_135_40_40_16_16 425 40 95 1875727 62403487 = (2471467, 108722651) := by decide +kernel
private theorem hPK_m99_135_40_40_16_16_3 : pluckerChunk 135 40 40 16 175 16 20 cML_m99_135_40_40_16_16 rIL_m99_135_40_40_16_16 425 40 55 2471467 108722651 = (2526715, 114769982) := by decide +kernel
private theorem hPK_m99_135_40_40_16_16_4 : pluckerChunk 135 40 40 16 175 16 20 cML_m99_135_40_40_16_16 rIL_m99_135_40_40_16_16 425 40 15 2526715 114769982 = (2526715, 114769982) := by decide +kernel
private theorem hPK_m99_135_40_40_16_16_5 : pluckerChunk 135 40 40 16 175 16 20 cML_m99_135_40_40_16_16 rIL_m99_135_40_40_16_16 425 15 0 2526715 114769982 = (2526715, 114769982) := by decide +kernel
theorem hPK_m99_135_40_40_16_16 : pluckerUGFast 135 40 40 16 175 16 = (2526715, 114769982) := by
  apply pluckerUGFast_of_chunk hMF_m99_135_40_40_16_16 hsB_m99_135_40_40_16_16 hML_m99_135_40_40_16_16 hRL_m99_135_40_40_16_16
  rw [show 40 + 175 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_16_0]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_16_1]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_16_2]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_16_3]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_16_4]
  exact hPK_m99_135_40_40_16_16_5

private def cML_m86_117_37_37_17_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_m86_117_37_37_17_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375]
private theorem hMF_m86_117_37_37_17_5 : cFastB 37 37 17 154 37 37 = 378 := by decide +kernel
private theorem hsB_m86_117_37_37_17_5 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_m86_117_37_37_17_5 : buildCMid 37 37 17 154 (nmin (117 + 1) 37) 0 = cML_m86_117_37_37_17_5 := by decide +kernel
private theorem hRL_m86_117_37_37_17_5 : buildRInf 5 378 200 1 = rIL_m86_117_37_37_17_5 := by decide +kernel
theorem hTS_m86_117_37_37_17_5 : triStatsFast 117 37 37 17 = (37611, 2536128, 895047) := by decide +kernel
private theorem hTR_m86_117_37_37_17_5_0 : triRankChunk 86 37 37 17 80 38 0 = 504186 := by decide +kernel
private theorem hTR_m86_117_37_37_17_5_1 : triRankChunk 86 37 37 17 38 0 504186 = 945564 := by decide +kernel
theorem hTR_m86_117_37_37_17_5 : triRankFastB 86 117 37 37 17 = 945564 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_m86_117_37_37_17_5_0]
  exact hTR_m86_117_37_37_17_5_1
private theorem hPK_m86_117_37_37_17_5_0 : pluckerChunk 117 37 37 17 154 5 19 cML_m86_117_37_37_17_5 rIL_m86_117_37_37_17_5 378 40 151 0 0 = (556005, 5078813) := by decide +kernel
private theorem hPK_m86_117_37_37_17_5_1 : pluckerChunk 117 37 37 17 154 5 19 cML_m86_117_37_37_17_5 rIL_m86_117_37_37_17_5 378 40 111 556005 5078813 = (1617658, 34397188) := by decide +kernel
private theorem hPK_m86_117_37_37_17_5_2 : pluckerChunk 117 37 37 17 154 5 19 cML_m86_117_37_37_17_5 rIL_m86_117_37_37_17_5 378 40 71 1617658 34397188 = (2080713, 64318721) := by decide +kernel
private theorem hPK_m86_117_37_37_17_5_3 : pluckerChunk 117 37 37 17 154 5 19 cML_m86_117_37_37_17_5 rIL_m86_117_37_37_17_5 378 40 31 2080713 64318721 = (2112877, 67379148) := by decide +kernel
private theorem hPK_m86_117_37_37_17_5_4 : pluckerChunk 117 37 37 17 154 5 19 cML_m86_117_37_37_17_5 rIL_m86_117_37_37_17_5 378 31 0 2112877 67379148 = (2112877, 67379148) := by decide +kernel
theorem hPK_m86_117_37_37_17_5 : pluckerUGFast 117 37 37 17 154 5 = (2112877, 67379148) := by
  apply pluckerUGFast_of_chunk hMF_m86_117_37_37_17_5 hsB_m86_117_37_37_17_5 hML_m86_117_37_37_17_5 hRL_m86_117_37_37_17_5
  rw [show 37 + 154 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_m86_117_37_37_17_5_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_m86_117_37_37_17_5_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_m86_117_37_37_17_5_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_m86_117_37_37_17_5_3]
  exact hPK_m86_117_37_37_17_5_4

private def cML_m77_105_31_31_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_m77_105_31_31_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256]
private theorem hMF_m77_105_31_31_13_13 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem hsB_m77_105_31_31_13_13 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_m77_105_31_31_13_13 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_m77_105_31_31_13_13 := by decide +kernel
private theorem hRL_m77_105_31_31_13_13 : buildRInf 13 266 200 1 = rIL_m77_105_31_31_13_13 := by decide +kernel
theorem hTS_m77_105_31_31_13_13 : triStatsFast 105 31 31 13 = (24073, 1444247, 476126) := by decide +kernel
private theorem hTR_m77_105_31_31_13_13_0 : triRankChunk 77 31 31 13 80 26 0 = 381027 := by decide +kernel
private theorem hTR_m77_105_31_31_13_13_1 : triRankChunk 77 31 31 13 26 0 381027 = 547431 := by decide +kernel
theorem hTR_m77_105_31_31_13_13 : triRankFastB 77 105 31 31 13 = 547431 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_m77_105_31_31_13_13_0]
  exact hTR_m77_105_31_31_13_13_1
private theorem hPK_m77_105_31_31_13_13_0 : pluckerChunk 105 31 31 13 136 13 16 cML_m77_105_31_31_13_13 rIL_m77_105_31_31_13_13 266 40 127 0 0 = (389407, 7196035) := by decide +kernel
private theorem hPK_m77_105_31_31_13_13_1 : pluckerChunk 105 31 31 13 136 13 16 cML_m77_105_31_31_13_13 rIL_m77_105_31_31_13_13 266 40 87 389407 7196035 = (864567, 27693695) := by decide +kernel
private theorem hPK_m77_105_31_31_13_13_2 : pluckerChunk 105 31 31 13 136 13 16 cML_m77_105_31_31_13_13 rIL_m77_105_31_31_13_13 266 40 47 864567 27693695 = (948193, 34011199) := by decide +kernel
private theorem hPK_m77_105_31_31_13_13_3 : pluckerChunk 105 31 31 13 136 13 16 cML_m77_105_31_31_13_13 rIL_m77_105_31_31_13_13 266 40 7 948193 34011199 = (948193, 34011199) := by decide +kernel
private theorem hPK_m77_105_31_31_13_13_4 : pluckerChunk 105 31 31 13 136 13 16 cML_m77_105_31_31_13_13 rIL_m77_105_31_31_13_13 266 7 0 948193 34011199 = (948193, 34011199) := by decide +kernel
theorem hPK_m77_105_31_31_13_13 : pluckerUGFast 105 31 31 13 136 13 = (948193, 34011199) := by
  apply pluckerUGFast_of_chunk hMF_m77_105_31_31_13_13 hsB_m77_105_31_31_13_13 hML_m77_105_31_31_13_13 hRL_m77_105_31_31_13_13
  rw [show 31 + 136 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_13_0]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_13_1]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_13_2]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_13_3]
  exact hPK_m77_105_31_31_13_13_4

private def cML_m71_97_29_29_12_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_m71_97_29_29_12_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem hMF_m71_97_29_29_12_6 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem hsB_m71_97_29_29_12_6 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_m71_97_29_29_12_6 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_m71_97_29_29_12_6 := by decide +kernel
private theorem hRL_m71_97_29_29_12_6 : buildRInf 6 234 200 1 = rIL_m71_97_29_29_12_6 := by decide +kernel
theorem hTS_m71_97_29_29_12_6 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem hTR_m71_97_29_29_12_6_0 : triRankChunk 71 29 29 12 80 18 0 = 343742 := by decide +kernel
private theorem hTR_m71_97_29_29_12_6_1 : triRankChunk 71 29 29 12 18 0 343742 = 408222 := by decide +kernel
theorem hTR_m71_97_29_29_12_6 : triRankFastB 71 97 29 29 12 = 408222 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m71_97_29_29_12_6_0]
  exact hTR_m71_97_29_29_12_6_1
private theorem hPK_m71_97_29_29_12_6_0 : pluckerChunk 97 29 29 12 126 6 15 cML_m71_97_29_29_12_6 rIL_m71_97_29_29_12_6 234 40 115 0 0 = (362758, 4237754) := by decide +kernel
private theorem hPK_m71_97_29_29_12_6_1 : pluckerChunk 97 29 29 12 126 6 15 cML_m71_97_29_29_12_6 rIL_m71_97_29_29_12_6 234 40 75 362758 4237754 = (777103, 19302656) := by decide +kernel
private theorem hPK_m71_97_29_29_12_6_2 : pluckerChunk 97 29 29 12 126 6 15 cML_m71_97_29_29_12_6 rIL_m71_97_29_29_12_6 234 40 35 777103 19302656 = (849358, 24254321) := by decide +kernel
private theorem hPK_m71_97_29_29_12_6_3 : pluckerChunk 97 29 29 12 126 6 15 cML_m71_97_29_29_12_6 rIL_m71_97_29_29_12_6 234 35 0 849358 24254321 = (849358, 24254321) := by decide +kernel
theorem hPK_m71_97_29_29_12_6 : pluckerUGFast 97 29 29 12 126 6 = (849358, 24254321) := by
  apply pluckerUGFast_of_chunk hMF_m71_97_29_29_12_6 hsB_m71_97_29_29_12_6 hML_m71_97_29_29_12_6 hRL_m71_97_29_29_12_6
  rw [show 29 + 126 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_12_6_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_12_6_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_12_6_2]
  exact hPK_m71_97_29_29_12_6_3

private def cML_m63_86_25_25_11_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_m63_86_25_25_11_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem hMF_m63_86_25_25_11_5 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem hsB_m63_86_25_25_11_5 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_m63_86_25_25_11_5 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_m63_86_25_25_11_5 := by decide +kernel
private theorem hRL_m63_86_25_25_11_5 : buildRInf 5 180 200 1 = rIL_m63_86_25_25_11_5 := by decide +kernel
theorem hTS_m63_86_25_25_11_5 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem hTR_m63_86_25_25_11_5_0 : triRankChunk 63 25 25 11 80 7 0 = 245489 := by decide +kernel
private theorem hTR_m63_86_25_25_11_5_1 : triRankChunk 63 25 25 11 7 0 245489 = 250403 := by decide +kernel
theorem hTR_m63_86_25_25_11_5 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_m63_86_25_25_11_5_0]
  exact hTR_m63_86_25_25_11_5_1
private theorem hPK_m63_86_25_25_11_5_0 : pluckerChunk 86 25 25 11 111 5 13 cML_m63_86_25_25_11_5 rIL_m63_86_25_25_11_5 180 40 96 0 0 = (270348, 3183332) := by decide +kernel
private theorem hPK_m63_86_25_25_11_5_1 : pluckerChunk 86 25 25 11 111 5 13 cML_m63_86_25_25_11_5 rIL_m63_86_25_25_11_5 180 40 56 270348 3183332 = (505948, 12094732) := by decide +kernel
private theorem hPK_m63_86_25_25_11_5_2 : pluckerChunk 86 25 25 11 111 5 13 cML_m63_86_25_25_11_5 rIL_m63_86_25_25_11_5 180 40 16 505948 12094732 = (522528, 13215010) := by decide +kernel
private theorem hPK_m63_86_25_25_11_5_3 : pluckerChunk 86 25 25 11 111 5 13 cML_m63_86_25_25_11_5 rIL_m63_86_25_25_11_5 180 16 0 522528 13215010 = (522528, 13215010) := by decide +kernel
theorem hPK_m63_86_25_25_11_5 : pluckerUGFast 86 25 25 11 111 5 = (522528, 13215010) := by
  apply pluckerUGFast_of_chunk hMF_m63_86_25_25_11_5 hsB_m63_86_25_25_11_5 hML_m63_86_25_25_11_5 hRL_m63_86_25_25_11_5
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_11_5_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_11_5_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_11_5_2]
  exact hPK_m63_86_25_25_11_5_3

private def cML_m51_69_21_21_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_m51_69_21_21_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_m51_69_21_21_9_2 : cFastB 21 21 9 90 21 21 = 130 := by decide +kernel
private theorem hsB_m51_69_21_21_9_2 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_m51_69_21_21_9_2 : buildCMid 21 21 9 90 (nmin (69 + 1) 21) 0 = cML_m51_69_21_21_9_2 := by decide +kernel
private theorem hRL_m51_69_21_21_9_2 : buildRInf 2 130 200 1 = rIL_m51_69_21_21_9_2 := by decide +kernel
theorem hTS_m51_69_21_21_9_2 : triStatsFast 69 21 21 9 = (7735, 306020, 103315) := by decide +kernel
private theorem hTR_m51_69_21_21_9_2_0 : triRankChunk 51 21 21 9 70 0 0 = 117796 := by decide +kernel
theorem hTR_m51_69_21_21_9_2 : triRankFastB 51 69 21 21 9 = 117796 := by
  apply triRankFastB_of_chunk
  exact hTR_m51_69_21_21_9_2_0
private theorem hPK_m51_69_21_21_9_2_0 : pluckerChunk 69 21 21 9 90 2 11 cML_m51_69_21_21_9_2 rIL_m51_69_21_21_9_2 130 40 71 0 0 = (171912, 1613715) := by decide +kernel
private theorem hPK_m51_69_21_21_9_2_1 : pluckerChunk 69 21 21 9 90 2 11 cML_m51_69_21_21_9_2 rIL_m51_69_21_21_9_2 130 40 31 171912 1613715 = (269642, 4943703) := by decide +kernel
private theorem hPK_m51_69_21_21_9_2_2 : pluckerChunk 69 21 21 9 90 2 11 cML_m51_69_21_21_9_2 rIL_m51_69_21_21_9_2 130 31 0 269642 4943703 = (269963, 4964027) := by decide +kernel
theorem hPK_m51_69_21_21_9_2 : pluckerUGFast 69 21 21 9 90 2 = (269963, 4964027) := by
  apply pluckerUGFast_of_chunk hMF_m51_69_21_21_9_2 hsB_m51_69_21_21_9_2 hML_m51_69_21_21_9_2 hRL_m51_69_21_21_9_2
  rw [show 21 + 90 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_m51_69_21_21_9_2_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_m51_69_21_21_9_2_1]
  exact hPK_m51_69_21_21_9_2_2

end Koala7039
