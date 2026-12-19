import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530]
private theorem hMF_o4 : cFastB 77 77 36 316 77 77 = 1554 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 77 77 36 316 (nmin (239 + 1) 77) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1554 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 239 77 77 36 = (313131, 43244194, 15586583) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 176 77 77 36 80 160 0 = 1012724 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 176 77 77 36 80 80 1012724 = 8243819 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 176 77 77 36 80 0 8243819 = 16008121 := by decide +kernel
private theorem hTR_o4 : triRankFastB 176 239 77 77 36 = 16008121 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 353 0 0 = (1293901, 10355553) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 313 1293901 10355553 = (8954308, 102635838) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 273 8954308 102635838 = (19805637, 392382284) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 233 19805637 392382284 = (28496924, 918800353) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 193 28496924 918800353 = (34710004, 1539669413) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 153 34710004 1539669413 = (38436723, 2057125591) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 113 38436723 2057125591 = (39821323, 2300499208) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 73 39821323 2300499208 = (39923659, 2321895938) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 40 33 39923659 2321895938 = (39923659, 2321895938) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 239 77 77 36 316 4 39 cML_o4 rIL_o4 1554 33 0 39923659 2321895938 = (39923659, 2321895938) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 239 77 77 36 316 4 = (39923659, 2321895938) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 77 + 316 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 3341 3500 1 ⟨176, 239, 77, 77, 36, 4, 104346⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 986, 1026, 1065, 1103, 1140, 1176, 1211, 1245, 1278, 1310, 1341, 1371, 1400, 1428, 1455, 1481, 1506, 1530, 1553, 1575, 1596, 1616, 1635, 1653, 1670, 1686, 1701, 1715, 1728, 1740, 1751, 1761, 1770, 1778, 1785, 1791, 1796, 1800, 1803, 1805]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804]
private theorem hMF_o5 : cFastB 83 83 41 342 83 83 = 1806 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1806 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 83 83 41 342 (nmin (259 + 1) 83) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1806 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 259 83 83 41 = (394611, 59018575, 21225918) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 190 83 83 41 80 180 0 = 1044148 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 190 83 83 41 80 100 1044148 = 8753203 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 190 83 83 41 80 20 8753203 = 21405983 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 190 83 83 41 20 0 21405983 = 21676638 := by decide +kernel
private theorem hTR_o5 : triRankFastB 190 259 83 83 41 = 21676638 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 385 0 0 = (1406951, 12663845) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 345 1406951 12663845 = (9837991, 122169595) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 305 9837991 122169595 = (23791838, 466680497) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 265 23791838 466680497 = (35434279, 1123681705) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 225 35434279 1123681705 = (44216479, 1963108805) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 185 44216479 1963108805 = (50109079, 2758150305) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 145 50109079 2758150305 = (53133325, 3281786862) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 105 53133325 3281786862 = (53853555, 3432219070) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 65 53853555 3432219070 = (53858675, 3433475460) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 40 25 53858675 3433475460 = (53858675, 3433475460) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 259 83 83 41 342 5 42 cML_o5 rIL_o5 1806 25 0 53858675 3433475460 = (53858675, 3433475460) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 259 83 83 41 342 5 = (53858675, 3433475460) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 83 + 342 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 3341 3500 1 ⟨190, 259, 83, 83, 41, 5, 436215⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099]
private theorem hMF_o6 : cFastB 90 90 41 369 90 90 = 2100 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 90 90 41 369 (nmin (279 + 1) 90) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2100 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 279 90 90 41 = (493500, 79574075, 28678265) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 205 90 90 41 80 200 0 = 1145931 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 205 90 90 41 80 120 1145931 = 9523793 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 205 90 90 41 80 40 9523793 = 27251629 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 205 90 90 41 40 0 27251629 = 29269239 := by decide +kernel
private theorem hTR_o6 : triRankFastB 205 279 90 90 41 = 29269239 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 419 0 0 = (1520001, 15198237) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 379 1520001 15198237 = (10694891, 143403577) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 339 10694891 143403577 = (28056659, 546290269) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 299 28056659 546290269 = (43384376, 1341243078) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 259 43384376 1341243078 = (55442568, 2430322632) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 219 55442568 2430322632 = (64140768, 3560057232) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 179 64140768 3560057232 = (69479118, 4461676482) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 139 69479118 4461676482 = (71650218, 4909790173) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 99 71650218 4909790173 = (71904283, 4971021798) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 59 71904283 4971021798 = (71904283, 4971021798) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 40 19 71904283 4971021798 = (71904283, 4971021798) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 279 90 90 41 369 6 45 cML_o6 rIL_o6 2100 19 0 71904283 4971021798 = (71904283, 4971021798) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 279 90 90 41 369 6 = (71904283, 4971021798) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 90 + 369 = 40 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 419 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 3341 3500 1 ⟨205, 279, 90, 90, 41, 6, 58527⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 95 94 44 398 94 95 = 2339 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2339 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 94 44 398 (nmin (303 + 1) 94) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2339 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 303 95 94 44 = (600001, 104684329, 36879305) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 222 95 94 44 50 254 0 = 251997 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 222 95 94 44 50 204 251997 = 2175244 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 222 95 94 44 50 154 2175244 = 7766483 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 222 95 94 44 50 104 7766483 = 18710398 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 222 95 94 44 50 54 18710398 = 33548913 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 222 95 94 44 50 4 33548913 = 38567596 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 222 95 94 44 4 0 38567596 = 38571991 := by decide +kernel
private theorem hTR_o7 : triRankFastB 222 303 95 94 44 = 38571991 := by
  apply triRankFastB_of_chunk
  rw [show 303 + 1 = 50 + 254 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 254 = 50 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 204 = 50 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 154 = 50 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 104 = 50 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 54 = 50 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 453 0 0 = (1656851, 18219885) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 413 1656851 18219885 = (11732191, 168930915) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 373 11732191 168930915 = (32486049, 641242646) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 333 32486049 641242646 = (51833168, 1593948473) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 293 51833168 1593948473 = (67601764, 2966083359) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 253 67601764 2966083359 = (79628544, 4489970679) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 213 79628544 4489970679 = (87912924, 5866302799) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 173 87912924 5866302799 = (92472580, 6799691951) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 133 92472580 6799691951 = (93878790, 7139562039) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 93 93878790 7139562039 = (93936145, 7155453844) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 53 93936145 7155453844 = (93936145, 7155453844) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 40 13 93936145 7155453844 = (93936145, 7155453844) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 303 95 94 44 398 7 48 cML_o7 rIL_o7 2339 13 0 93936145 7155453844 = (93936145, 7155453844) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 303 95 94 44 398 7 = (93936145, 7155453844) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 398 = 40 + 453 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 453 = 40 + 413 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 413 = 40 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 373 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 3341 3500 1 ⟨222, 303, 95, 94, 44, 7, 366550⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1916, 1968, 2019, 2069, 2118, 2166, 2213, 2259, 2304, 2348, 2391, 2433, 2474, 2514, 2553, 2591, 2628, 2664, 2699, 2733, 2766, 2798, 2829, 2859, 2888, 2916, 2943, 2969, 2994, 3018, 3041, 3063, 3084, 3104, 3123, 3141, 3158, 3174, 3189, 3203, 3216, 3228, 3239, 3249, 3258, 3266, 3273, 3279, 3284, 3288, 3291]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257]
private theorem hMF_o8 : cFastB 113 112 53 468 112 113 = 3293 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3293 = 57 := by decide +kernel
private theorem hML_o8 : buildCMid 113 112 53 468 (nmin (355 + 1) 112) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 3293 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 355 113 112 53 = (986310, 202015764, 72177750) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 261 113 112 53 50 306 0 = 338741 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 261 113 112 53 50 256 338741 = 2692513 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 261 113 112 53 50 206 2692513 = 9426471 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 261 113 112 53 50 156 9426471 = 22854432 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 261 113 112 53 50 106 22854432 = 44329532 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 261 113 112 53 50 56 44329532 = 67863602 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 261 113 112 53 50 6 67863602 = 74628977 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 261 113 112 53 6 0 74628977 = 74643383 := by decide +kernel
private theorem hTR_o8 : triRankFastB 261 355 113 112 53 = 74643383 := by
  apply triRankFastB_of_chunk
  rw [show 355 + 1 = 50 + 306 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 306 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 553 0 0 = (710860, 9233136) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 525 710860 9233136 = (5068997, 77770111) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 497 5068997 77770111 = (16002259, 283642298) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 469 16002259 283642298 = (35871147, 722349856) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 441 35871147 722349856 = (60642214, 1491461149) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 413 60642214 1491461149 = (83551800, 2659812681) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 385 83551800 2659812681 = (104126660, 4223745679) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 357 104126660 4223745679 = (122149152, 6090380981) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 329 122149152 6090380981 = (137589934, 8120720663) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 301 137589934 8120720663 = (150449004, 10170189161) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 273 150449004 10170189161 = (160726362, 12094210603) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 245 160726362 12094210603 = (168422008, 13748209117) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 217 168422008 13748209117 = (173543877, 14989648053) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 189 173543877 14989648053 = (176299329, 15732560557) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 161 176299329 15732560557 = (177275493, 16022841332) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 133 177275493 16022841332 = (177369829, 16053530955) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 105 177369829 16053530955 = (177369829, 16053530955) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 77 177369829 16053530955 = (177369829, 16053530955) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 49 177369829 16053530955 = (177369829, 16053530955) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 28 21 177369829 16053530955 = (177369829, 16053530955) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 355 113 112 53 468 10 57 cML_o8 rIL_o8 3293 21 0 177369829 16053530955 = (177369829, 16053530955) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 355 113 112 53 468 10 = (177369829, 16053530955) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 113 + 468 = 28 + 553 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 553 = 28 + 525 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 525 = 28 + 497 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 497 = 28 + 469 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 469 = 28 + 441 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 441 = 28 + 413 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 413 = 28 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 385 = 28 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 357 = 28 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 329 = 28 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 301 = 28 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 273 = 28 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 245 = 28 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 217 = 28 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 189 = 28 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 161 = 28 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 133 = 28 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 105 = 28 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 77 = 28 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 49 = 28 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 3341 3500 1 ⟨261, 355, 113, 112, 53, 10, 202392⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206]
private theorem hMF_o9 : cFastB 93 93 44 378 93 93 = 2250 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem hML_o9 : buildCMid 93 93 44 378 (nmin (285 + 1) 93) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 2250 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 285 93 93 44 = (538875, 88894500, 32429265) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 210 93 93 44 50 236 0 = 317771 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 210 93 93 44 50 186 317771 = 2448507 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 210 93 93 44 50 136 2448507 = 8352936 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 210 93 93 44 50 86 8352936 = 19538811 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 210 93 93 44 50 36 19538811 = 31243236 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 210 93 93 44 36 0 31243236 = 32793351 := by decide +kernel
private theorem hTR_o9 : triRankFastB 210 285 93 93 44 = 32793351 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 50 + 236 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 236 = 50 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 186 = 50 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 136 = 50 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 86 = 50 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  exact hTR_o9_5
private theorem hPK_o9_0 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 431 0 0 = (1585451, 7923711) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 391 1585451 7923711 = (11190991, 94046301) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 351 11190991 94046301 = (30497635, 405482590) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 311 30497635 405482590 = (48549266, 1100581323) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 271 48549266 1100581323 = (63335631, 2195642768) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 231 63335631 2195642768 = (74529191, 3466952268) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 191 74529191 3466952268 = (82122751, 4627546568) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 151 82122751 4627546568 = (86162382, 5399268905) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 111 86162382 5399268905 = (87312032, 5660781718) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 71 87312032 5660781718 = (87342596, 5668820739) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 31 87342596 5668820739 = (87342596, 5668820739) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 31 0 87342596 5668820739 = (87342596, 5668820739) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 285 93 93 44 378 1 = (87342596, 5668820739) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 93 + 378 = 40 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 431 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  exact hPK_o9_11
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 3341 3500 1 ⟨210, 285, 93, 93, 44, 1, 761⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 40 31 0 0 = (47510, 491651) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 31 0 47510 491651 = (51623, 623879) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 3341 3500 2 ⟨33, 45, 13, 13, 6, 1, 82⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627]
private theorem hMF_h1 : cFastB 49 49 23 199 49 49 = 648 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 23 199 (nmin (150 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 648 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 150 49 49 23 = (81972, 7116876, 2589680) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 111 49 49 23 80 71 0 = 706194 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 111 49 49 23 71 0 706194 = 2662449 := by decide +kernel
private theorem hTR_h1 : triRankFastB 111 150 49 49 23 = 2662449 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 150 49 49 23 199 13 25 cML_h1 rIL_h1 648 40 208 0 0 = (710801, 12103740) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 150 49 49 23 199 13 25 cML_h1 rIL_h1 648 40 168 710801 12103740 = (3111093, 83198104) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 150 49 49 23 199 13 25 cML_h1 rIL_h1 648 40 128 3111093 83198104 = (4615613, 183266944) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 150 49 49 23 199 13 25 cML_h1 rIL_h1 648 40 88 4615613 183266944 = (5100493, 233141240) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 150 49 49 23 199 13 25 cML_h1 rIL_h1 648 40 48 5100493 233141240 = (5106398, 233944942) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 150 49 49 23 199 13 25 cML_h1 rIL_h1 648 40 8 5106398 233944942 = (5106398, 233944942) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 150 49 49 23 199 13 25 cML_h1 rIL_h1 648 8 0 5106398 233944942 = (5106398, 233944942) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 150 49 49 23 199 13 = (5106398, 233944942) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 199 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 3341 3500 2 ⟨111, 150, 49, 49, 23, 13, 153⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
