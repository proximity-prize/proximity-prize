import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m204_278_89_89_42_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061, 2063]
private def rIL_m204_278_89_89_42_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052]
private theorem hMF_m204_278_89_89_42_3 : cFastB 89 89 42 367 89 89 = 2064 := by decide +kernel
private theorem hsB_m204_278_89_89_42_3 : Nat.sqrt 2064 = 45 := by decide +kernel
private theorem hML_m204_278_89_89_42_3 : buildCMid 89 89 42 367 (nmin (278 + 1) 89) 0 = cML_m204_278_89_89_42_3 := by decide +kernel
private theorem hRL_m204_278_89_89_42_3 : buildRInf 3 2064 200 1 = rIL_m204_278_89_89_42_3 := by decide +kernel
theorem hTS_m204_278_89_89_42_3 : triStatsFast 278 89 89 42 = (484008, 77689304, 27882834) := by decide +kernel
private theorem hTR_m204_278_89_89_42_3_0 : triRankChunk 204 89 89 42 80 199 0 = 1105026 := by decide +kernel
private theorem hTR_m204_278_89_89_42_3_1 : triRankChunk 204 89 89 42 80 119 1105026 = 9321815 := by decide +kernel
private theorem hTR_m204_278_89_89_42_3_2 : triRankChunk 204 89 89 42 80 39 9321815 = 26683003 := by decide +kernel
private theorem hTR_m204_278_89_89_42_3_3 : triRankChunk 204 89 89 42 39 0 26683003 = 28553833 := by decide +kernel
theorem hTR_m204_278_89_89_42_3 : triRankFastB 204 278 89 89 42 = 28553833 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_m204_278_89_89_42_3_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_m204_278_89_89_42_3_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_m204_278_89_89_42_3_2]
  exact hTR_m204_278_89_89_42_3_3
private theorem hPK_m204_278_89_89_42_3_0 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 416 0 0 = (1531901, 10721212) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_1 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 376 1531901 10721212 = (10785091, 112247882) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_2 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 336 10785091 112247882 = (28161126, 453840908) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_3 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 296 28161126 453840908 = (43652773, 1169705034) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_4 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 256 43652773 1169705034 = (55980591, 2204925969) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_5 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 216 55980591 2204925969 = (65006391, 3319845409) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_6 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 176 65006391 3319845409 = (70729830, 4250327264) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_7 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 136 70729830 4250327264 = (73283670, 4761525622) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_8 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 96 73283670 4761525622 = (73694310, 4858031682) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_9 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 56 73694310 4858031682 = (73694310, 4858031682) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_10 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 40 16 73694310 4858031682 = (73694310, 4858031682) := by decide +kernel
private theorem hPK_m204_278_89_89_42_3_11 : pluckerChunk 278 89 89 42 367 3 45 cML_m204_278_89_89_42_3 rIL_m204_278_89_89_42_3 2064 16 0 73694310 4858031682 = (73694310, 4858031682) := by decide +kernel
theorem hPK_m204_278_89_89_42_3 : pluckerUGFast 278 89 89 42 367 3 = (73694310, 4858031682) := by
  apply pluckerUGFast_of_chunk hMF_m204_278_89_89_42_3 hsB_m204_278_89_89_42_3 hML_m204_278_89_89_42_3 hRL_m204_278_89_89_42_3
  rw [show 89 + 367 = 40 + 416 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_0]
  rw [show 416 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_1]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_2]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_3]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_4]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_5]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_6]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_7]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_8]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_9]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m204_278_89_89_42_3_10]
  exact hPK_m204_278_89_89_42_3_11

private def cML_m193_263_84_84_39_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_m193_263_84_84_39_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803]
private theorem hMF_m193_263_84_84_39_1 : cFastB 84 84 39 347 84 84 = 1840 := by decide +kernel
private theorem hsB_m193_263_84_84_39_1 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_m193_263_84_84_39_1 : buildCMid 84 84 39 347 (nmin (263 + 1) 84) 0 = cML_m193_263_84_84_39_1 := by decide +kernel
private theorem hRL_m193_263_84_84_39_1 : buildRInf 1 1840 200 1 = rIL_m193_263_84_84_39_1 := by decide +kernel
theorem hTS_m193_263_84_84_39_1 : triStatsFast 263 84 84 39 = (408480, 62008460, 22185520) := by decide +kernel
private theorem hTR_m193_263_84_84_39_1_0 : triRankChunk 193 84 84 39 80 184 0 = 1042633 := by decide +kernel
private theorem hTR_m193_263_84_84_39_1_1 : triRankChunk 193 84 84 39 80 104 1042633 = 8784540 := by decide +kernel
private theorem hTR_m193_263_84_84_39_1_2 : triRankChunk 193 84 84 39 80 24 8784540 = 22358970 := by decide +kernel
private theorem hTR_m193_263_84_84_39_1_3 : triRankChunk 193 84 84 39 24 0 22358970 = 22815920 := by decide +kernel
theorem hTR_m193_263_84_84_39_1 : triRankFastB 193 263 84 84 39 = 22815920 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_m193_263_84_84_39_1_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_m193_263_84_84_39_1_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_m193_263_84_84_39_1_2]
  exact hTR_m193_263_84_84_39_1_3
private theorem hPK_m193_263_84_84_39_1_0 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 391 0 0 = (1454551, 7272753) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_1 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 351 1454551 7272753 = (10198791, 85811943) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_2 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 311 10198791 85811943 = (25093986, 364888910) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_3 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 271 25093986 364888910 = (37977854, 959854537) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_4 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 231 37977854 959854537 = (48012063, 1806108943) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_5 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 191 48012063 1806108943 = (55102303, 2683770983) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_6 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 151 55102303 2683770983 = (59252044, 3357974442) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_7 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 111 59252044 3357974442 = (60733794, 3653201495) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_8 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 71 60733794 3653201495 = (60835708, 3676953033) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_9 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 40 31 60835708 3676953033 = (60835708, 3676953033) := by decide +kernel
private theorem hPK_m193_263_84_84_39_1_10 : pluckerChunk 263 84 84 39 347 1 42 cML_m193_263_84_84_39_1 rIL_m193_263_84_84_39_1 1840 31 0 60835708 3676953033 = (60835708, 3676953033) := by decide +kernel
theorem hPK_m193_263_84_84_39_1 : pluckerUGFast 263 84 84 39 347 1 = (60835708, 3676953033) := by
  apply pluckerUGFast_of_chunk hMF_m193_263_84_84_39_1 hsB_m193_263_84_84_39_1 hML_m193_263_84_84_39_1 hRL_m193_263_84_84_39_1
  rw [show 84 + 347 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_0]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_1]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_2]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_3]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_4]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_5]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_6]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_7]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_8]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_m193_263_84_84_39_1_9]
  exact hPK_m193_263_84_84_39_1_10

private def cML_m188_256_82_82_39_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1019, 1057, 1094, 1130, 1165, 1199, 1232, 1264, 1295, 1325, 1354, 1382, 1409, 1435, 1460, 1484, 1507, 1529, 1550, 1570, 1589, 1607, 1624, 1640, 1655, 1669, 1682, 1694, 1705, 1715, 1724, 1732, 1739, 1745, 1750, 1754, 1757, 1759]
private def rIL_m188_256_82_82_39_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719]
private theorem hMF_m188_256_82_82_39_1 : cFastB 82 82 39 338 82 82 = 1760 := by decide +kernel
private theorem hsB_m188_256_82_82_39_1 : Nat.sqrt 1760 = 41 := by decide +kernel
private theorem hML_m188_256_82_82_39_1 : buildCMid 82 82 39 338 (nmin (256 + 1) 82) 0 = cML_m188_256_82_82_39_1 := by decide +kernel
private theorem hRL_m188_256_82_82_39_1 : buildRInf 1 1760 200 1 = rIL_m188_256_82_82_39_1 := by decide +kernel
theorem hTS_m188_256_82_82_39_1 : triStatsFast 256 82 82 39 = (380160, 56194600, 20178800) := by decide +kernel
private theorem hTR_m188_256_82_82_39_1_0 : triRankChunk 188 82 82 39 80 177 0 = 1037402 := by decide +kernel
private theorem hTR_m188_256_82_82_39_1_1 : triRankChunk 188 82 82 39 80 97 1037402 = 8659060 := by decide +kernel
private theorem hTR_m188_256_82_82_39_1_2 : triRankChunk 188 82 82 39 80 17 8659060 = 20525596 := by decide +kernel
private theorem hTR_m188_256_82_82_39_1_3 : triRankChunk 188 82 82 39 17 0 20525596 = 20696140 := by decide +kernel
theorem hTR_m188_256_82_82_39_1 : triRankFastB 188 256 82 82 39 = 20696140 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_m188_256_82_82_39_1_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_m188_256_82_82_39_1_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_m188_256_82_82_39_1_2]
  exact hTR_m188_256_82_82_39_1_3
private theorem hPK_m188_256_82_82_39_1_0 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 380 0 0 = (1412901, 7065630) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_1 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 340 1412901 7065630 = (9883091, 83191920) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_2 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 300 9883091 83191920 = (23702306, 352104307) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_3 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 260 23702306 352104307 = (35469288, 916854138) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_4 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 220 35469288 916854138 = (44486088, 1696956538) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_5 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 180 44486088 1696956538 = (50686888, 2477506938) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_6 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 140 50686888 2477506938 = (54083452, 3035430786) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_7 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 100 54083452 3035430786 = (55079112, 3234944328) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_8 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 60 55079112 3234944328 = (55106208, 3241306818) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_9 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 40 20 55106208 3241306818 = (55106208, 3241306818) := by decide +kernel
private theorem hPK_m188_256_82_82_39_1_10 : pluckerChunk 256 82 82 39 338 1 41 cML_m188_256_82_82_39_1 rIL_m188_256_82_82_39_1 1760 20 0 55106208 3241306818 = (55106208, 3241306818) := by decide +kernel
theorem hPK_m188_256_82_82_39_1 : pluckerUGFast 256 82 82 39 338 1 = (55106208, 3241306818) := by
  apply pluckerUGFast_of_chunk hMF_m188_256_82_82_39_1 hsB_m188_256_82_82_39_1 hML_m188_256_82_82_39_1 hRL_m188_256_82_82_39_1
  rw [show 82 + 338 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m188_256_82_82_39_1_9]
  exact hPK_m188_256_82_82_39_1_10

private def cML_m166_226_72_72_36_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_m166_226_72_72_36_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891, 936, 982, 1028, 1075, 1122, 1170, 1218, 1267, 1316, 1366]
private theorem hMF_m166_226_72_72_36_27 : cFastB 72 72 36 298 72 72 = 1369 := by decide +kernel
private theorem hsB_m166_226_72_72_36_27 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem hML_m166_226_72_72_36_27 : buildCMid 72 72 36 298 (nmin (226 + 1) 72) 0 = cML_m166_226_72_72_36_27 := by decide +kernel
private theorem hRL_m166_226_72_72_36_27 : buildRInf 27 1369 200 1 = rIL_m166_226_72_72_36_27 := by decide +kernel
theorem hTS_m166_226_72_72_36_27 : triStatsFast 226 72 72 36 = (261479, 34097683, 12196458) := by decide +kernel
private theorem hTR_m166_226_72_72_36_27_0 : triRankChunk 166 72 72 36 80 147 0 = 919005 := by decide +kernel
private theorem hTR_m166_226_72_72_36_27_1 : triRankChunk 166 72 72 36 80 67 919005 = 7553005 := by decide +kernel
private theorem hTR_m166_226_72_72_36_27_2 : triRankChunk 166 72 72 36 67 0 7553005 = 12592986 := by decide +kernel
theorem hTR_m166_226_72_72_36_27 : triRankFastB 166 226 72 72 36 = 12592986 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_m166_226_72_72_36_27_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_m166_226_72_72_36_27_1]
  exact hTR_m166_226_72_72_36_27_2
private theorem hPK_m166_226_72_72_36_27_0 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 330 0 0 = (1079701, 33480872) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_1 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 290 1079701 33480872 = (7180645, 251957482) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_2 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 250 7180645 251957482 = (14189900, 689397101) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_3 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 210 14189900 689397101 = (19009000, 1181586461) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_4 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 170 19009000 1181586461 = (21637700, 1553320959) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_5 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 130 21637700 1553320959 = (22251245, 1662480163) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_6 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 90 22251245 1662480163 = (22251771, 1662595216) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_7 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 50 22251771 1662595216 = (22251771, 1662595216) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_8 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 40 10 22251771 1662595216 = (22251771, 1662595216) := by decide +kernel
private theorem hPK_m166_226_72_72_36_27_9 : pluckerChunk 226 72 72 36 298 27 37 cML_m166_226_72_72_36_27 rIL_m166_226_72_72_36_27 1369 10 0 22251771 1662595216 = (22251771, 1662595216) := by decide +kernel
theorem hPK_m166_226_72_72_36_27 : pluckerUGFast 226 72 72 36 298 27 = (22251771, 1662595216) := by
  apply pluckerUGFast_of_chunk hMF_m166_226_72_72_36_27 hsB_m166_226_72_72_36_27 hML_m166_226_72_72_36_27 hRL_m166_226_72_72_36_27
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m166_226_72_72_36_27_8]
  exact hPK_m166_226_72_72_36_27_9

private def cML_m160_218_69_69_32_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_m160_218_69_69_32_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232]
private theorem hMF_m160_218_69_69_32_16 : cFastB 69 69 32 287 69 69 = 1254 := by decide +kernel
private theorem hsB_m160_218_69_69_32_16 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_m160_218_69_69_32_16 : buildCMid 69 69 32 287 (nmin (218 + 1) 69) 0 = cML_m160_218_69_69_32_16 := by decide +kernel
private theorem hRL_m160_218_69_69_32_16 : buildRInf 16 1254 200 1 = rIL_m160_218_69_69_32_16 := by decide +kernel
theorem hTS_m160_218_69_69_32_16 : triStatsFast 218 69 69 32 = (231363, 29077334, 10315294) := by decide +kernel
private theorem hTR_m160_218_69_69_32_16_0 : triRankChunk 160 69 69 32 80 139 0 = 864581 := by decide +kernel
private theorem hTR_m160_218_69_69_32_16_1 : triRankChunk 160 69 69 32 80 59 864581 = 7094939 := by decide +kernel
private theorem hTR_m160_218_69_69_32_16_2 : triRankChunk 160 69 69 32 59 0 7094939 = 10743650 := by decide +kernel
theorem hTR_m160_218_69_69_32_16 : triRankFastB 160 218 69 69 32 = 10743650 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_69_69_32_16_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_69_69_32_16_1]
  exact hTR_m160_218_69_69_32_16_2
private theorem hPK_m160_218_69_69_32_16_0 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 316 0 0 = (1097551, 21960678) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_1 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 276 1097551 21960678 = (7146000, 174484730) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_2 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 236 7146000 174484730 = (13765795, 517481006) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_3 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 196 13765795 517481006 = (18385755, 939339666) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_4 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 156 18385755 939339666 = (20999315, 1280358325) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_5 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 116 20999315 1280358325 = (21727941, 1402094830) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_6 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 76 21727941 1402094830 = (21735621, 1403652866) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_7 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 40 36 21735621 1403652866 = (21735621, 1403652866) := by decide +kernel
private theorem hPK_m160_218_69_69_32_16_8 : pluckerChunk 218 69 69 32 287 16 35 cML_m160_218_69_69_32_16 rIL_m160_218_69_69_32_16 1254 36 0 21735621 1403652866 = (21735621, 1403652866) := by decide +kernel
theorem hPK_m160_218_69_69_32_16 : pluckerUGFast 218 69 69 32 287 16 = (21735621, 1403652866) := by
  apply pluckerUGFast_of_chunk hMF_m160_218_69_69_32_16 hsB_m160_218_69_69_32_16 hML_m160_218_69_69_32_16 hRL_m160_218_69_69_32_16
  rw [show 69 + 287 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_16_7]
  exact hPK_m160_218_69_69_32_16_8

private def cML_m149_203_64_64_29_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_m149_203_64_64_29_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_m149_203_64_64_29_48 : cFastB 64 64 29 267 64 64 = 1080 := by decide +kernel
private theorem hsB_m149_203_64_64_29_48 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_m149_203_64_64_29_48 : buildCMid 64 64 29 267 (nmin (203 + 1) 64) 0 = cML_m149_203_64_64_29_48 := by decide +kernel
private theorem hRL_m149_203_64_64_29_48 : buildRInf 48 1080 200 1 = rIL_m149_203_64_64_29_48 := by decide +kernel
theorem hTS_m149_203_64_64_29_48 : triStatsFast 203 64 64 29 = (185760, 21728070, 7667240) := by decide +kernel
private theorem hTR_m149_203_64_64_29_48_0 : triRankChunk 149 64 64 29 80 124 0 = 802985 := by decide +kernel
private theorem hTR_m149_203_64_64_29_48_1 : triRankChunk 149 64 64 29 80 44 802985 = 6344899 := by decide +kernel
private theorem hTR_m149_203_64_64_29_48_2 : triRankChunk 149 64 64 29 44 0 6344899 = 8043054 := by decide +kernel
theorem hTR_m149_203_64_64_29_48 : triRankFastB 149 203 64 64 29 = 8043054 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_64_64_29_48_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_64_64_29_48_1]
  exact hTR_m149_203_64_64_29_48_2
private theorem hPK_m149_203_64_64_29_48_0 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 291 0 0 = (817901, 42548077) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_1 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 251 817901 42548077 = (4830543, 279777562) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_2 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 211 4830543 279777562 = (8299103, 594336562) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_3 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 171 8299103 594336562 = (10039702, 820047287) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_4 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 131 10039702 820047287 = (10305086, 863676401) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_5 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 91 10305086 863676401 = (10305086, 863676401) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_6 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 51 10305086 863676401 = (10305086, 863676401) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_7 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 40 11 10305086 863676401 = (10305086, 863676401) := by decide +kernel
private theorem hPK_m149_203_64_64_29_48_8 : pluckerChunk 203 64 64 29 267 48 32 cML_m149_203_64_64_29_48 rIL_m149_203_64_64_29_48 1080 11 0 10305086 863676401 = (10305086, 863676401) := by decide +kernel
theorem hPK_m149_203_64_64_29_48 : pluckerUGFast 203 64 64 29 267 48 = (10305086, 863676401) := by
  apply pluckerUGFast_of_chunk hMF_m149_203_64_64_29_48 hsB_m149_203_64_64_29_48 hML_m149_203_64_64_29_48 hRL_m149_203_64_64_29_48
  rw [show 64 + 267 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_64_64_29_48_7]
  exact hPK_m149_203_64_64_29_48_8

private def cML_m146_199_62_62_27_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_m146_199_62_62_27_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 971]
private theorem hMF_m146_199_62_62_27_34 : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem hsB_m146_199_62_62_27_34 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_m146_199_62_62_27_34 : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_m146_199_62_62_27_34 := by decide +kernel
private theorem hRL_m146_199_62_62_27_34 : buildRInf 34 1008 200 1 = rIL_m146_199_62_62_27_34 := by decide +kernel
theorem hTS_m146_199_62_62_27_34 : triStatsFast 199 62 62 27 = (170352, 19503204, 6788586) := by decide +kernel
private theorem hTR_m146_199_62_62_27_34_0 : triRankChunk 146 62 62 27 80 120 0 = 755882 := by decide +kernel
private theorem hTR_m146_199_62_62_27_34_1 : triRankChunk 146 62 62 27 80 40 755882 = 5941783 := by decide +kernel
private theorem hTR_m146_199_62_62_27_34_2 : triRankChunk 146 62 62 27 40 0 5941783 = 7239969 := by decide +kernel
theorem hTR_m146_199_62_62_27_34 : triRankFastB 146 199 62 62 27 = 7239969 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_62_62_27_34_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_62_62_27_34_1]
  exact hTR_m146_199_62_62_27_34_2
private theorem hPK_m146_199_62_62_27_34_0 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 283 0 0 = (877401, 33356853) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_1 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 243 877401 33356853 = (5074660, 225839284) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_2 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 203 5074660 225839284 = (8680820, 509358724) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_3 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 163 8680820 509358724 = (10674180, 744295763) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_4 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 123 10674180 744295763 = (11148529, 817225100) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_5 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 83 11148529 817225100 = (11148566, 817232348) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_6 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 43 11148566 817232348 = (11148566, 817232348) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_7 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 40 3 11148566 817232348 = (11148566, 817232348) := by decide +kernel
private theorem hPK_m146_199_62_62_27_34_8 : pluckerChunk 199 62 62 27 261 34 31 cML_m146_199_62_62_27_34 rIL_m146_199_62_62_27_34 1008 3 0 11148566 817232348 = (11148566, 817232348) := by decide +kernel
theorem hPK_m146_199_62_62_27_34 : pluckerUGFast 199 62 62 27 261 34 = (11148566, 817232348) := by
  apply pluckerUGFast_of_chunk hMF_m146_199_62_62_27_34 hsB_m146_199_62_62_27_34 hML_m146_199_62_62_27_34 hRL_m146_199_62_62_27_34
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_62_62_27_34_7]
  exact hPK_m146_199_62_62_27_34_8

private def cML_m138_188_58_58_26_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_m138_188_58_58_26_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem hMF_m138_188_58_58_26_28 : cFastB 58 58 26 246 58 58 = 891 := by decide +kernel
private theorem hsB_m138_188_58_58_26_28 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_m138_188_58_58_26_28 : buildCMid 58 58 26 246 (nmin (188 + 1) 58) 0 = cML_m138_188_58_58_26_28 := by decide +kernel
private theorem hRL_m138_188_58_58_26_28 : buildRInf 28 891 200 1 = rIL_m138_188_58_58_26_28 := by decide +kernel
theorem hTS_m138_188_58_58_26_28 : triStatsFast 188 58 58 26 = (142560, 15400341, 5328522) := by decide +kernel
private theorem hTR_m138_188_58_58_26_28_0 : triRankChunk 138 58 58 26 80 109 0 = 709104 := by decide +kernel
private theorem hTR_m138_188_58_58_26_28_1 : triRankChunk 138 58 58 26 80 29 709104 = 5216943 := by decide +kernel
private theorem hTR_m138_188_58_58_26_28_2 : triRankChunk 138 58 58 26 29 0 5216943 = 5742417 := by decide +kernel
theorem hTR_m138_188_58_58_26_28 : triRankFastB 138 188 58 58 26 = 5742417 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_26_28_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_26_28_1]
  exact hTR_m138_188_58_58_26_28_2
private theorem hPK_m138_188_58_58_26_28_0 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 40 264 0 0 = (847651, 27141252) := by decide +kernel
private theorem hPK_m138_188_58_58_26_28_1 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 40 224 847651 27141252 = (4588351, 181784362) := by decide +kernel
private theorem hPK_m138_188_58_58_26_28_2 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 40 184 4588351 181784362 = (7547011, 406306022) := by decide +kernel
private theorem hPK_m138_188_58_58_26_28_3 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 40 144 7547011 406306022 = (9080071, 582400356) := by decide +kernel
private theorem hPK_m138_188_58_58_26_28_4 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 40 104 9080071 582400356 = (9345780, 622073685) := by decide +kernel
private theorem hPK_m138_188_58_58_26_28_5 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 40 64 9345780 622073685 = (9345780, 622073685) := by decide +kernel
private theorem hPK_m138_188_58_58_26_28_6 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 40 24 9345780 622073685 = (9345780, 622073685) := by decide +kernel
private theorem hPK_m138_188_58_58_26_28_7 : pluckerChunk 188 58 58 26 246 28 29 cML_m138_188_58_58_26_28 rIL_m138_188_58_58_26_28 891 24 0 9345780 622073685 = (9345780, 622073685) := by decide +kernel
theorem hPK_m138_188_58_58_26_28 : pluckerUGFast 188 58 58 26 246 28 = (9345780, 622073685) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_58_58_26_28 hsB_m138_188_58_58_26_28 hML_m138_188_58_58_26_28 hRL_m138_188_58_58_26_28
  rw [show 58 + 246 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_28_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_28_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_28_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_28_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_28_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_28_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_26_28_6]
  exact hPK_m138_188_58_58_26_28_7

private def cML_m134_183_57_57_26_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m134_183_57_57_26_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861]
private theorem hMF_m134_183_57_57_26_30 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem hsB_m134_183_57_57_26_30 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m134_183_57_57_26_30 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_m134_183_57_57_26_30 := by decide +kernel
private theorem hRL_m134_183_57_57_26_30 : buildRInf 30 864 200 1 = rIL_m134_183_57_57_26_30 := by decide +kernel
theorem hTS_m134_183_57_57_26_30 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem hTR_m134_183_57_57_26_30_0 : triRankChunk 134 57 57 26 80 104 0 = 705315 := by decide +kernel
private theorem hTR_m134_183_57_57_26_30_1 : triRankChunk 134 57 57 26 80 24 705315 = 4925975 := by decide +kernel
private theorem hTR_m134_183_57_57_26_30_2 : triRankChunk 134 57 57 26 24 0 4925975 = 5229525 := by decide +kernel
theorem hTR_m134_183_57_57_26_30 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_57_57_26_30_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_57_57_26_30_1]
  exact hTR_m134_183_57_57_26_30_2
private theorem hPK_m134_183_57_57_26_30_0 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 40 257 0 0 = (806001, 27421581) := by decide +kernel
private theorem hPK_m134_183_57_57_26_30_1 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 40 217 806001 27421581 = (4257347, 178406430) := by decide +kernel
private theorem hPK_m134_183_57_57_26_30_2 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 40 177 4257347 178406430 = (6871027, 383970350) := by decide +kernel
private theorem hPK_m134_183_57_57_26_30_3 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 40 137 6871027 383970350 = (8102457, 528386102) := by decide +kernel
private theorem hPK_m134_183_57_57_26_30_4 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 40 97 8102457 528386102 = (8235449, 548446759) := by decide +kernel
private theorem hPK_m134_183_57_57_26_30_5 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 40 57 8235449 548446759 = (8235449, 548446759) := by decide +kernel
private theorem hPK_m134_183_57_57_26_30_6 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 40 17 8235449 548446759 = (8235449, 548446759) := by decide +kernel
private theorem hPK_m134_183_57_57_26_30_7 : pluckerChunk 183 57 57 26 240 30 29 cML_m134_183_57_57_26_30 rIL_m134_183_57_57_26_30 864 17 0 8235449 548446759 = (8235449, 548446759) := by decide +kernel
theorem hPK_m134_183_57_57_26_30 : pluckerUGFast 183 57 57 26 240 30 = (8235449, 548446759) := by
  apply pluckerUGFast_of_chunk hMF_m134_183_57_57_26_30 hsB_m134_183_57_57_26_30 hML_m134_183_57_57_26_30 hRL_m134_183_57_57_26_30
  rw [show 57 + 240 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_30_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_30_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_30_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_30_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_30_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_30_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_57_57_26_30_6]
  exact hPK_m134_183_57_57_26_30_7

private def cML_m131_179_54_54_21_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_m131_179_54_54_21_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740]
private theorem hMF_m131_179_54_54_21_24 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem hsB_m131_179_54_54_21_24 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem hML_m131_179_54_54_21_24 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_m131_179_54_54_21_24 := by decide +kernel
private theorem hRL_m131_179_54_54_21_24 : buildRInf 24 748 200 1 = rIL_m131_179_54_54_21_24 := by decide +kernel
theorem hTS_m131_179_54_54_21_24 : triStatsFast 179 54 54 21 = (114444, 11736681, 3918585) := by decide +kernel
private theorem hTR_m131_179_54_54_21_24_0 : triRankChunk 131 54 54 21 80 100 0 = 610956 := by decide +kernel
private theorem hTR_m131_179_54_54_21_24_1 : triRankChunk 131 54 54 21 80 20 610956 = 4200234 := by decide +kernel
private theorem hTR_m131_179_54_54_21_24_2 : triRankChunk 131 54 54 21 20 0 4200234 = 4380029 := by decide +kernel
theorem hTR_m131_179_54_54_21_24 : triRankFastB 131 179 54 54 21 = 4380029 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_179_54_54_21_24_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_179_54_54_21_24_1]
  exact hTR_m131_179_54_54_21_24_2
private theorem hPK_m131_179_54_54_21_24_0 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 40 247 0 0 = (817901, 22918453) := by decide +kernel
private theorem hPK_m131_179_54_54_21_24_1 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 40 207 817901 22918453 = (3971290, 146992714) := by decide +kernel
private theorem hPK_m131_179_54_54_21_24_2 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 40 167 3971290 146992714 = (6249290, 319285234) := by decide +kernel
private theorem hPK_m131_179_54_54_21_24_3 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 40 127 6249290 319285234 = (7330529, 442838695) := by decide +kernel
private theorem hPK_m131_179_54_54_21_24_4 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 40 87 7330529 442838695 = (7449144, 460356808) := by decide +kernel
private theorem hPK_m131_179_54_54_21_24_5 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 40 47 7449144 460356808 = (7449144, 460356808) := by decide +kernel
private theorem hPK_m131_179_54_54_21_24_6 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 40 7 7449144 460356808 = (7449144, 460356808) := by decide +kernel
private theorem hPK_m131_179_54_54_21_24_7 : pluckerChunk 179 54 54 21 233 24 27 cML_m131_179_54_54_21_24 rIL_m131_179_54_54_21_24 748 7 0 7449144 460356808 = (7449144, 460356808) := by decide +kernel
theorem hPK_m131_179_54_54_21_24 : pluckerUGFast 179 54 54 21 233 24 = (7449144, 460356808) := by
  apply pluckerUGFast_of_chunk hMF_m131_179_54_54_21_24 hsB_m131_179_54_54_21_24 hML_m131_179_54_54_21_24 hRL_m131_179_54_54_21_24
  rw [show 54 + 233 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_24_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_24_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_24_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_24_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_24_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_24_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_179_54_54_21_24_6]
  exact hPK_m131_179_54_54_21_24_7

private def cML_m120_164_51_51_24_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_m120_164_51_51_24_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672]
private theorem hMF_m120_164_51_51_24_27 : cFastB 51 51 24 215 51 51 = 700 := by decide +kernel
private theorem hsB_m120_164_51_51_24_27 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_m120_164_51_51_24_27 : buildCMid 51 51 24 215 (nmin (164 + 1) 51) 0 = cML_m120_164_51_51_24_27 := by decide +kernel
private theorem hRL_m120_164_51_51_24_27 : buildRInf 27 700 200 1 = rIL_m120_164_51_51_24_27 := by decide +kernel
theorem hTS_m120_164_51_51_24_27 : triStatsFast 164 51 51 24 = (97650, 9211300, 3217100) := by decide +kernel
private theorem hTR_m120_164_51_51_24_27_0 : triRankChunk 120 51 51 24 80 85 0 = 644109 := by decide +kernel
private theorem hTR_m120_164_51_51_24_27_1 : triRankChunk 120 51 51 24 80 5 644109 = 3399989 := by decide +kernel
private theorem hTR_m120_164_51_51_24_27_2 : triRankChunk 120 51 51 24 5 0 3399989 = 3404084 := by decide +kernel
theorem hTR_m120_164_51_51_24_27 : triRankFastB 120 164 51 51 24 = 3404084 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_51_51_24_27_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_51_51_24_27_1]
  exact hTR_m120_164_51_51_24_27_2
private theorem hPK_m120_164_51_51_24_27_0 : pluckerChunk 164 51 51 24 215 27 26 cML_m120_164_51_51_24_27 rIL_m120_164_51_51_24_27 700 40 226 0 0 = (710801, 22054954) := by decide +kernel
private theorem hPK_m120_164_51_51_24_27_1 : pluckerChunk 164 51 51 24 215 27 26 cML_m120_164_51_51_24_27 rIL_m120_164_51_51_24_27 700 40 186 710801 22054954 = (3244074, 132136137) := by decide +kernel
private theorem hPK_m120_164_51_51_24_27_2 : pluckerChunk 164 51 51 24 215 27 26 cML_m120_164_51_51_24_27 rIL_m120_164_51_51_24_27 700 40 146 3244074 132136137 = (4850434, 261243577) := by decide +kernel
private theorem hPK_m120_164_51_51_24_27_3 : pluckerChunk 164 51 51 24 215 27 26 cML_m120_164_51_51_24_27 rIL_m120_164_51_51_24_27 700 40 106 4850434 261243577 = (5354284, 320120102) := by decide +kernel
private theorem hPK_m120_164_51_51_24_27_4 : pluckerChunk 164 51 51 24 215 27 26 cML_m120_164_51_51_24_27 rIL_m120_164_51_51_24_27 700 40 66 5354284 320120102 = (5357381, 320591341) := by decide +kernel
private theorem hPK_m120_164_51_51_24_27_5 : pluckerChunk 164 51 51 24 215 27 26 cML_m120_164_51_51_24_27 rIL_m120_164_51_51_24_27 700 40 26 5357381 320591341 = (5357381, 320591341) := by decide +kernel
private theorem hPK_m120_164_51_51_24_27_6 : pluckerChunk 164 51 51 24 215 27 26 cML_m120_164_51_51_24_27 rIL_m120_164_51_51_24_27 700 26 0 5357381 320591341 = (5357381, 320591341) := by decide +kernel
theorem hPK_m120_164_51_51_24_27 : pluckerUGFast 164 51 51 24 215 27 = (5357381, 320591341) := by
  apply pluckerUGFast_of_chunk hMF_m120_164_51_51_24_27 hsB_m120_164_51_51_24_27 hML_m120_164_51_51_24_27 hRL_m120_164_51_51_24_27
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_27_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_27_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_27_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_27_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_27_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_51_51_24_27_5]
  exact hPK_m120_164_51_51_24_27_6

private def cML_m112_153_47_47_19_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_m112_153_47_47_19_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem hMF_m112_153_47_47_19_16 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem hsB_m112_153_47_47_19_16 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem hML_m112_153_47_47_19_16 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_m112_153_47_47_19_16 := by decide +kernel
private theorem hRL_m112_153_47_47_19_16 : buildRInf 16 580 200 1 = rIL_m112_153_47_47_19_16 := by decide +kernel
theorem hTS_m112_153_47_47_19_16 : triStatsFast 153 47 47 19 = (75690, 6649700, 2264320) := by decide +kernel
private theorem hTR_m112_153_47_47_19_16_0 : triRankChunk 112 47 47 19 80 74 0 = 574622 := by decide +kernel
private theorem hTR_m112_153_47_47_19_16_1 : triRankChunk 112 47 47 19 74 0 574622 = 2471961 := by decide +kernel
theorem hTR_m112_153_47_47_19_16 : triRankFastB 112 153 47 47 19 = 2471961 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_m112_153_47_47_19_16_0]
  exact hTR_m112_153_47_47_19_16_1
private theorem hPK_m112_153_47_47_19_16_0 : pluckerChunk 153 47 47 19 200 16 24 cML_m112_153_47_47_19_16 rIL_m112_153_47_47_19_16 580 40 207 0 0 = (710801, 14236143) := by decide +kernel
private theorem hPK_m112_153_47_47_19_16_1 : pluckerChunk 153 47 47 19 200 16 24 cML_m112_153_47_47_19_16 rIL_m112_153_47_47_19_16 580 40 167 710801 14236143 = (2868938, 88795242) := by decide +kernel
private theorem hPK_m112_153_47_47_19_16_2 : pluckerChunk 153 47 47 19 200 16 24 cML_m112_153_47_47_19_16 rIL_m112_153_47_47_19_16 580 40 127 2868938 88795242 = (4169498, 183131762) := by decide +kernel
private theorem hPK_m112_153_47_47_19_16_3 : pluckerChunk 153 47 47 19 200 16 24 cML_m112_153_47_47_19_16 rIL_m112_153_47_47_19_16 580 40 87 4169498 183131762 = (4559478, 225467310) := by decide +kernel
private theorem hPK_m112_153_47_47_19_16_4 : pluckerChunk 153 47 47 19 200 16 24 cML_m112_153_47_47_19_16 rIL_m112_153_47_47_19_16 580 40 47 4559478 225467310 = (4561106, 225700553) := by decide +kernel
private theorem hPK_m112_153_47_47_19_16_5 : pluckerChunk 153 47 47 19 200 16 24 cML_m112_153_47_47_19_16 rIL_m112_153_47_47_19_16 580 40 7 4561106 225700553 = (4561106, 225700553) := by decide +kernel
private theorem hPK_m112_153_47_47_19_16_6 : pluckerChunk 153 47 47 19 200 16 24 cML_m112_153_47_47_19_16 rIL_m112_153_47_47_19_16 580 7 0 4561106 225700553 = (4561106, 225700553) := by decide +kernel
theorem hPK_m112_153_47_47_19_16 : pluckerUGFast 153 47 47 19 200 16 = (4561106, 225700553) := by
  apply pluckerUGFast_of_chunk hMF_m112_153_47_47_19_16 hsB_m112_153_47_47_19_16 hML_m112_153_47_47_19_16 hRL_m112_153_47_47_19_16
  rw [show 47 + 200 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_16_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_16_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_16_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_16_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_16_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m112_153_47_47_19_16_5]
  exact hPK_m112_153_47_47_19_16_6

private def cML_m97_132_40_40_16_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_m97_132_40_40_16_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem hMF_m97_132_40_40_16_12 : cFastB 40 40 16 172 40 40 = 425 := by decide +kernel
private theorem hsB_m97_132_40_40_16_12 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem hML_m97_132_40_40_16_12 : buildCMid 40 40 16 172 (nmin (132 + 1) 40) 0 = cML_m97_132_40_40_16_12 := by decide +kernel
private theorem hRL_m97_132_40_40_16_12 : buildRInf 12 425 200 1 = rIL_m97_132_40_40_16_12 := by decide +kernel
theorem hTS_m97_132_40_40_16_12 : triStatsFast 132 40 40 16 = (48025, 3633750, 1220192) := by decide +kernel
private theorem hTR_m97_132_40_40_16_12_0 : triRankChunk 97 40 40 16 80 53 0 = 498793 := by decide +kernel
private theorem hTR_m97_132_40_40_16_12_1 : triRankChunk 97 40 40 16 53 0 498793 = 1370468 := by decide +kernel
theorem hTR_m97_132_40_40_16_12 : triRankFastB 97 132 40 40 16 = 1370468 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_m97_132_40_40_16_12_0]
  exact hTR_m97_132_40_40_16_12_1
private theorem hPK_m97_132_40_40_16_12_0 : pluckerChunk 132 40 40 16 172 12 20 cML_m97_132_40_40_16_12 rIL_m97_132_40_40_16_12 425 40 172 0 0 = (606012, 9749582) := by decide +kernel
private theorem hPK_m97_132_40_40_16_12_1 : pluckerChunk 132 40 40 16 172 12 20 cML_m97_132_40_40_16_12 rIL_m97_132_40_40_16_12 425 40 132 606012 9749582 = (1907337, 55270816) := by decide +kernel
private theorem hPK_m97_132_40_40_16_12_2 : pluckerChunk 132 40 40 16 172 12 20 cML_m97_132_40_40_16_12 rIL_m97_132_40_40_16_12 425 40 92 1907337 55270816 = (2529877, 100858170) := by decide +kernel
private theorem hPK_m97_132_40_40_16_12_3 : pluckerChunk 132 40 40 16 172 12 20 cML_m97_132_40_40_16_12 rIL_m97_132_40_40_16_12 425 40 52 2529877 100858170 = (2597074, 107917621) := by decide +kernel
private theorem hPK_m97_132_40_40_16_12_4 : pluckerChunk 132 40 40 16 172 12 20 cML_m97_132_40_40_16_12 rIL_m97_132_40_40_16_12 425 40 12 2597074 107917621 = (2597074, 107917621) := by decide +kernel
private theorem hPK_m97_132_40_40_16_12_5 : pluckerChunk 132 40 40 16 172 12 20 cML_m97_132_40_40_16_12 rIL_m97_132_40_40_16_12 425 12 0 2597074 107917621 = (2597074, 107917621) := by decide +kernel
theorem hPK_m97_132_40_40_16_12 : pluckerUGFast 132 40 40 16 172 12 = (2597074, 107917621) := by
  apply pluckerUGFast_of_chunk hMF_m97_132_40_40_16_12 hsB_m97_132_40_40_16_12 hML_m97_132_40_40_16_12 hRL_m97_132_40_40_16_12
  rw [show 40 + 172 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_12_0]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_12_1]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_12_2]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_12_3]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_40_40_16_12_4]
  exact hPK_m97_132_40_40_16_12_5

private def cML_m85_116_35_35_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_m85_116_35_35_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem hMF_m85_116_35_35_15_15 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem hsB_m85_116_35_35_15_15 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem hML_m85_116_35_35_15_15 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_m85_116_35_35_15_15 := by decide +kernel
private theorem hRL_m85_116_35_35_15_15 : buildRInf 15 336 200 1 = rIL_m85_116_35_35_15_15 := by decide +kernel
theorem hTS_m85_116_35_35_15_15 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem hTR_m85_116_35_35_15_15_0 : triRankChunk 85 35 35 15 80 37 0 = 442886 := by decide +kernel
private theorem hTR_m85_116_35_35_15_15_1 : triRankChunk 85 35 35 15 37 0 442886 = 834270 := by decide +kernel
theorem hTR_m85_116_35_35_15_15 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_m85_116_35_35_15_15_0]
  exact hTR_m85_116_35_35_15_15_1
private theorem hPK_m85_116_35_35_15_15_0 : pluckerChunk 116 35 35 15 151 15 18 cML_m85_116_35_35_15_15 rIL_m85_116_35_35_15_15 336 40 146 0 0 = (476956, 9322105) := by decide +kernel
private theorem hPK_m85_116_35_35_15_15_1 : pluckerChunk 116 35 35 15 151 15 18 cML_m85_116_35_35_15_15 rIL_m85_116_35_35_15_15 336 40 106 476956 9322105 = (1218916, 40607945) := by decide +kernel
private theorem hPK_m85_116_35_35_15_15_2 : pluckerChunk 116 35 35 15 151 15 18 cML_m85_116_35_35_15_15 rIL_m85_116_35_35_15_15 336 40 66 1218916 40607945 = (1431416, 57043937) := by decide +kernel
private theorem hPK_m85_116_35_35_15_15_3 : pluckerChunk 116 35 35 15 151 15 18 cML_m85_116_35_35_15_15 rIL_m85_116_35_35_15_15 336 40 26 1431416 57043937 = (1431502, 57053578) := by decide +kernel
private theorem hPK_m85_116_35_35_15_15_4 : pluckerChunk 116 35 35 15 151 15 18 cML_m85_116_35_35_15_15 rIL_m85_116_35_35_15_15 336 26 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
theorem hPK_m85_116_35_35_15_15 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk hMF_m85_116_35_35_15_15 hsB_m85_116_35_35_15_15 hML_m85_116_35_35_15_15 hRL_m85_116_35_35_15_15
  rw [show 35 + 151 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_15_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_15_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_15_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_15_3]
  exact hPK_m85_116_35_35_15_15_4

private def cML_m77_105_32_32_14_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_m77_105_32_32_14_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272]
private theorem hMF_m77_105_32_32_14_8 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem hsB_m77_105_32_32_14_8 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_m77_105_32_32_14_8 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_m77_105_32_32_14_8 := by decide +kernel
private theorem hRL_m77_105_32_32_14_8 : buildRInf 8 285 200 1 = rIL_m77_105_32_32_14_8 := by decide +kernel
theorem hTS_m77_105_32_32_14_8 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem hTR_m77_105_32_32_14_8_0 : triRankChunk 77 32 32 14 80 26 0 = 409294 := by decide +kernel
private theorem hTR_m77_105_32_32_14_8_1 : triRankChunk 77 32 32 14 26 0 409294 = 580040 := by decide +kernel
theorem hTR_m77_105_32_32_14_8 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_m77_105_32_32_14_8_0]
  exact hTR_m77_105_32_32_14_8_1
private theorem hPK_m77_105_32_32_14_8_0 : pluckerChunk 105 32 32 14 137 8 16 cML_m77_105_32_32_14_8 rIL_m77_105_32_32_14_8 285 40 129 0 0 = (429798, 5591379) := by decide +kernel
private theorem hPK_m77_105_32_32_14_8_1 : pluckerChunk 105 32 32 14 137 8 16 cML_m77_105_32_32_14_8 rIL_m77_105_32_32_14_8 285 40 89 429798 5591379 = (1012272, 26836167) := by decide +kernel
private theorem hPK_m77_105_32_32_14_8_2 : pluckerChunk 105 32 32 14 137 8 16 cML_m77_105_32_32_14_8 rIL_m77_105_32_32_14_8 285 40 49 1012272 26836167 = (1154482, 36853300) := by decide +kernel
private theorem hPK_m77_105_32_32_14_8_3 : pluckerChunk 105 32 32 14 137 8 16 cML_m77_105_32_32_14_8 rIL_m77_105_32_32_14_8 285 40 9 1154482 36853300 = (1154482, 36853300) := by decide +kernel
private theorem hPK_m77_105_32_32_14_8_4 : pluckerChunk 105 32 32 14 137 8 16 cML_m77_105_32_32_14_8 rIL_m77_105_32_32_14_8 285 9 0 1154482 36853300 = (1154482, 36853300) := by decide +kernel
theorem hPK_m77_105_32_32_14_8 : pluckerUGFast 105 32 32 14 137 8 = (1154482, 36853300) := by
  apply pluckerUGFast_of_chunk hMF_m77_105_32_32_14_8 hsB_m77_105_32_32_14_8 hML_m77_105_32_32_14_8 hRL_m77_105_32_32_14_8
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_8_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_8_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_8_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_32_32_14_8_3]
  exact hPK_m77_105_32_32_14_8_4

private def cML_m72_98_29_29_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_m72_98_29_29_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem hMF_m72_98_29_29_13_13 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem hsB_m72_98_29_29_13_13 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem hML_m72_98_29_29_13_13 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_m72_98_29_29_13_13 := by decide +kernel
private theorem hRL_m72_98_29_29_13_13 : buildRInf 13 238 200 1 = rIL_m72_98_29_29_13_13 := by decide +kernel
theorem hTS_m72_98_29_29_13_13 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem hTR_m72_98_29_29_13_13_0 : triRankChunk 72 29 29 13 80 19 0 = 353118 := by decide +kernel
private theorem hTR_m72_98_29_29_13_13_1 : triRankChunk 72 29 29 13 19 0 353118 = 428781 := by decide +kernel
theorem hTR_m72_98_29_29_13_13 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_m72_98_29_29_13_13_0]
  exact hTR_m72_98_29_29_13_13_1
private theorem hPK_m72_98_29_29_13_13_0 : pluckerChunk 98 29 29 13 127 13 15 cML_m72_98_29_29_13_13 rIL_m72_98_29_29_13_13 238 40 116 0 0 = (334480, 6363950) := by decide +kernel
private theorem hPK_m72_98_29_29_13_13_1 : pluckerChunk 98 29 29 13 127 13 15 cML_m72_98_29_29_13_13 rIL_m72_98_29_29_13_13 238 40 76 334480 6363950 = (686040, 21923330) := by decide +kernel
private theorem hPK_m72_98_29_29_13_13_2 : pluckerChunk 98 29 29 13 127 13 15 cML_m72_98_29_29_13_13 rIL_m72_98_29_29_13_13 238 40 36 686040 21923330 = (722302, 24643746) := by decide +kernel
private theorem hPK_m72_98_29_29_13_13_3 : pluckerChunk 98 29 29 13 127 13 15 cML_m72_98_29_29_13_13 rIL_m72_98_29_29_13_13 238 36 0 722302 24643746 = (722302, 24643746) := by decide +kernel
theorem hPK_m72_98_29_29_13_13 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := by
  apply pluckerUGFast_of_chunk hMF_m72_98_29_29_13_13 hsB_m72_98_29_29_13_13 hML_m72_98_29_29_13_13 hRL_m72_98_29_29_13_13
  rw [show 29 + 127 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_13_0]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_13_1]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_13_2]
  exact hPK_m72_98_29_29_13_13_3

private def cML_m65_89_26_26_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_m65_89_26_26_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem hMF_m65_89_26_26_13_13 : cFastB 26 26 13 115 26 26 = 196 := by decide +kernel
private theorem hsB_m65_89_26_26_13_13 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem hML_m65_89_26_26_13_13 : buildCMid 26 26 13 115 (nmin (89 + 1) 26) 0 = cML_m65_89_26_26_13_13 := by decide +kernel
private theorem hRL_m65_89_26_26_13_13 : buildRInf 13 196 200 1 = rIL_m65_89_26_26_13_13 := by decide +kernel
theorem hTS_m65_89_26_26_13_13 : triStatsFast 89 26 26 13 = (15092, 766507, 252889) := by decide +kernel
private theorem hTR_m65_89_26_26_13_13_0 : triRankChunk 65 26 26 13 80 10 0 = 276382 := by decide +kernel
private theorem hTR_m65_89_26_26_13_13_1 : triRankChunk 65 26 26 13 10 0 276382 = 289197 := by decide +kernel
theorem hTR_m65_89_26_26_13_13 : triRankFastB 65 89 26 26 13 = 289197 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m65_89_26_26_13_13_0]
  exact hTR_m65_89_26_26_13_13_1
private theorem hPK_m65_89_26_26_13_13_0 : pluckerChunk 89 26 26 13 115 13 14 cML_m65_89_26_26_13_13 rIL_m65_89_26_26_13_13 196 40 101 0 0 = (259779, 5182596) := by decide +kernel
private theorem hPK_m65_89_26_26_13_13_1 : pluckerChunk 89 26 26 13 115 13 14 cML_m65_89_26_26_13_13 rIL_m65_89_26_26_13_13 196 40 61 259779 5182596 = (469795, 14752310) := by decide +kernel
private theorem hPK_m65_89_26_26_13_13_2 : pluckerChunk 89 26 26 13 115 13 14 cML_m65_89_26_26_13_13 rIL_m65_89_26_26_13_13 196 40 21 469795 14752310 = (475722, 15198513) := by decide +kernel
private theorem hPK_m65_89_26_26_13_13_3 : pluckerChunk 89 26 26 13 115 13 14 cML_m65_89_26_26_13_13 rIL_m65_89_26_26_13_13 196 21 0 475722 15198513 = (475722, 15198513) := by decide +kernel
theorem hPK_m65_89_26_26_13_13 : pluckerUGFast 89 26 26 13 115 13 = (475722, 15198513) := by
  apply pluckerUGFast_of_chunk hMF_m65_89_26_26_13_13 hsB_m65_89_26_26_13_13 hML_m65_89_26_26_13_13 hRL_m65_89_26_26_13_13
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_13_13_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_13_13_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_13_13_2]
  exact hPK_m65_89_26_26_13_13_3

private def cML_m45_61_18_18_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_m45_61_18_18_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem hMF_m45_61_18_18_8_2 : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem hsB_m45_61_18_18_8_2 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_m45_61_18_18_8_2 : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_m45_61_18_18_8_2 := by decide +kernel
private theorem hRL_m45_61_18_18_8_2 : buildRInf 2 99 200 1 = rIL_m45_61_18_18_8_2 := by decide +kernel
theorem hTS_m45_61_18_18_8_2 : triStatsFast 61 18 18 8 = (5247, 182820, 60201) := by decide +kernel
private theorem hTR_m45_61_18_18_8_2_0 : triRankChunk 45 18 18 8 62 0 0 = 70838 := by decide +kernel
theorem hTR_m45_61_18_18_8_2 : triRankFastB 45 61 18 18 8 = 70838 := by
  apply triRankFastB_of_chunk
  exact hTR_m45_61_18_18_8_2_0
private theorem hPK_m45_61_18_18_8_2_0 : pluckerChunk 61 18 18 8 79 2 9 cML_m45_61_18_18_8_2 rIL_m45_61_18_18_8_2 99 40 57 0 0 = (117462, 1227822) := by decide +kernel
private theorem hPK_m45_61_18_18_8_2_1 : pluckerChunk 61 18 18 8 79 2 9 cML_m45_61_18_18_8_2 rIL_m45_61_18_18_8_2 99 40 17 117462 1227822 = (159218, 2655784) := by decide +kernel
private theorem hPK_m45_61_18_18_8_2_2 : pluckerChunk 61 18 18 8 79 2 9 cML_m45_61_18_18_8_2 rIL_m45_61_18_18_8_2 99 17 0 159218 2655784 = (159218, 2655784) := by decide +kernel
theorem hPK_m45_61_18_18_8_2 : pluckerUGFast 61 18 18 8 79 2 = (159218, 2655784) := by
  apply pluckerUGFast_of_chunk hMF_m45_61_18_18_8_2 hsB_m45_61_18_18_8_2 hML_m45_61_18_18_8_2 hRL_m45_61_18_18_8_2
  rw [show 18 + 79 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_m45_61_18_18_8_2_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_m45_61_18_18_8_2_1]
  exact hPK_m45_61_18_18_8_2_2

end Koala7039
