import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m216_294_95_94_44_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337]
private def rIL_m216_294_95_94_44_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259, 2307]
private theorem hMF_m216_294_95_94_44_5 : cFastB 95 94 44 389 94 95 = 2339 := by decide +kernel
private theorem hsB_m216_294_95_94_44_5 : Nat.sqrt 2339 = 48 := by decide +kernel
private theorem hML_m216_294_95_94_44_5 : buildCMid 95 94 44 389 (nmin (294 + 1) 94) 0 = cML_m216_294_95_94_44_5 := by decide +kernel
private theorem hRL_m216_294_95_94_44_5 : buildRInf 5 2339 200 1 = rIL_m216_294_95_94_44_5 := by decide +kernel
theorem hTS_m216_294_95_94_44_5 : triStatsFast 294 95 94 44 = (578950, 98390080, 35553110) := by decide +kernel
private theorem hTR_m216_294_95_94_44_5_0 : triRankChunk 216 95 94 44 50 245 0 = 299896 := by decide +kernel
private theorem hTR_m216_294_95_94_44_5_1 : triRankChunk 216 95 94 44 50 195 299896 = 2386468 := by decide +kernel
private theorem hTR_m216_294_95_94_44_5_2 : triRankChunk 216 95 94 44 50 145 2386468 = 8260149 := by decide +kernel
private theorem hTR_m216_294_95_94_44_5_3 : triRankChunk 216 95 94 44 50 95 8260149 = 19551638 := by decide +kernel
private theorem hTR_m216_294_95_94_44_5_4 : triRankChunk 216 95 94 44 50 45 19551638 = 33189713 := by decide +kernel
private theorem hTR_m216_294_95_94_44_5_5 : triRankChunk 216 95 94 44 45 0 33189713 = 36157058 := by decide +kernel
theorem hTR_m216_294_95_94_44_5 : triRankFastB 216 294 95 94 44 = 36157058 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 50 + 245 by decide, triRankChunk_add, Nat.zero_add, hTR_m216_294_95_94_44_5_0]
  rw [show 245 = 50 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_m216_294_95_94_44_5_1]
  rw [show 195 = 50 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_m216_294_95_94_44_5_2]
  rw [show 145 = 50 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_m216_294_95_94_44_5_3]
  rw [show 95 = 50 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_m216_294_95_94_44_5_4]
  exact hTR_m216_294_95_94_44_5_5
private theorem hPK_m216_294_95_94_44_5_0 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 444 0 0 = (1615201, 14532460) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_1 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 404 1615201 14532460 = (11416491, 141583710) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_2 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 364 11416491 141583710 = (31584990, 553474000) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_3 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 324 31584990 553474000 = (50460847, 1408326751) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_4 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 284 50460847 1408326751 = (65819517, 2672336546) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_5 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 244 65819517 2672336546 = (77438137, 4088878726) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_6 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 204 77438137 4088878726 = (85314357, 5358894506) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_7 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 164 85314357 5358894506 = (89488347, 6191884606) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_8 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 124 89488347 6191884606 = (90661347, 6468972264) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_9 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 84 90661347 6468972264 = (90691283, 6477118379) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_10 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 44 90691283 6477118379 = (90691283, 6477118379) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_11 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 40 4 90691283 6477118379 = (90691283, 6477118379) := by decide +kernel
private theorem hPK_m216_294_95_94_44_5_12 : pluckerChunk 294 95 94 44 389 5 48 cML_m216_294_95_94_44_5 rIL_m216_294_95_94_44_5 2339 4 0 90691283 6477118379 = (90691283, 6477118379) := by decide +kernel
theorem hPK_m216_294_95_94_44_5 : pluckerUGFast 294 95 94 44 389 5 = (90691283, 6477118379) := by
  apply pluckerUGFast_of_chunk hMF_m216_294_95_94_44_5 hsB_m216_294_95_94_44_5 hML_m216_294_95_94_44_5 hRL_m216_294_95_94_44_5
  rw [show 95 + 389 = 40 + 444 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_0]
  rw [show 444 = 40 + 404 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_1]
  rw [show 404 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_2]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_3]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_4]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_5]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_6]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_7]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_8]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_9]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_10]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_m216_294_95_94_44_5_11]
  exact hPK_m216_294_95_94_44_5_12

private def cML_m189_257_83_83_40_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1024, 1063, 1101, 1138, 1174, 1209, 1243, 1276, 1308, 1339, 1369, 1398, 1426, 1453, 1479, 1504, 1528, 1551, 1573, 1594, 1614, 1633, 1651, 1668, 1684, 1699, 1713, 1726, 1738, 1749, 1759, 1768, 1776, 1783, 1789, 1794, 1798, 1801, 1803]
private def rIL_m189_257_83_83_40_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791]
private theorem hMF_m189_257_83_83_40_22 : cFastB 83 83 40 340 83 83 = 1804 := by decide +kernel
private theorem hsB_m189_257_83_83_40_22 : Nat.sqrt 1804 = 42 := by decide +kernel
private theorem hML_m189_257_83_83_40_22 : buildCMid 83 83 40 340 (nmin (257 + 1) 83) 0 = cML_m189_257_83_83_40_22 := by decide +kernel
private theorem hRL_m189_257_83_83_40_22 : buildRInf 22 1804 200 1 = rIL_m189_257_83_83_40_22 := by decide +kernel
theorem hTS_m189_257_83_83_40_22 : triStatsFast 257 83 83 40 = (390566, 58020248, 20990934) := by decide +kernel
private theorem hTR_m189_257_83_83_40_22_0 : triRankChunk 189 83 83 40 80 178 0 = 1083149 := by decide +kernel
private theorem hTR_m189_257_83_83_40_22_1 : triRankChunk 189 83 83 40 80 98 1083149 = 8907229 := by decide +kernel
private theorem hTR_m189_257_83_83_40_22_2 : triRankChunk 189 83 83 40 80 18 8907229 = 21183670 := by decide +kernel
private theorem hTR_m189_257_83_83_40_22_3 : triRankChunk 189 83 83 40 18 0 21183670 = 21384595 := by decide +kernel
theorem hTR_m189_257_83_83_40_22 : triRankFastB 189 257 83 83 40 = 21384595 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_m189_257_83_83_40_22_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_m189_257_83_83_40_22_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m189_257_83_83_40_22_2]
  exact hTR_m189_257_83_83_40_22_3
private theorem hPK_m189_257_83_83_40_22_0 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 383 0 0 = (1293901, 33645771) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_1 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 343 1293901 33645771 = (8981091, 264309051) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_2 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 303 8981091 264309051 = (21159411, 835839673) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_3 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 263 21159411 835839673 = (30549691, 1641326873) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_4 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 223 30549691 1641326873 = (37053571, 2457674873) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_5 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 183 37053571 2457674873 = (40671090, 3053976899) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_6 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 143 40671090 3053976899 = (41647794, 3251560092) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_7 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 103 41647794 3251560092 = (41659452, 3254356783) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_8 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 63 41659452 3254356783 = (41659452, 3254356783) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_9 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 40 23 41659452 3254356783 = (41659452, 3254356783) := by decide +kernel
private theorem hPK_m189_257_83_83_40_22_10 : pluckerChunk 257 83 83 40 340 22 42 cML_m189_257_83_83_40_22 rIL_m189_257_83_83_40_22 1804 23 0 41659452 3254356783 = (41659452, 3254356783) := by decide +kernel
theorem hPK_m189_257_83_83_40_22 : pluckerUGFast 257 83 83 40 340 22 = (41659452, 3254356783) := by
  apply pluckerUGFast_of_chunk hMF_m189_257_83_83_40_22 hsB_m189_257_83_83_40_22 hML_m189_257_83_83_40_22 hRL_m189_257_83_83_40_22
  rw [show 83 + 340 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_40_22_9]
  exact hPK_m189_257_83_83_40_22_10

private def cML_m169_230_74_74_36_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_m169_230_74_74_36_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904, 951, 999, 1047, 1096, 1145, 1195, 1245, 1296, 1347, 1399]
private theorem hMF_m169_230_74_74_36_29 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem hsB_m169_230_74_74_36_29 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem hML_m169_230_74_74_36_29 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_m169_230_74_74_36_29 := by decide +kernel
private theorem hRL_m169_230_74_74_36_29 : buildRInf 29 1443 200 1 = rIL_m169_230_74_74_36_29 := by decide +kernel
theorem hTS_m169_230_74_74_36_29 : triStatsFast 230 74 74 36 = (279942, 37198616, 13412944) := by decide +kernel
private theorem hTR_m169_230_74_74_36_29_0 : triRankChunk 169 74 74 36 80 151 0 = 964199 := by decide +kernel
private theorem hTR_m169_230_74_74_36_29_1 : triRankChunk 169 74 74 36 80 71 964199 = 7865925 := by decide +kernel
private theorem hTR_m169_230_74_74_36_29_2 : triRankChunk 169 74 74 36 71 0 7865925 = 13707202 := by decide +kernel
theorem hTR_m169_230_74_74_36_29 : triRankFastB 169 230 74 74 36 = 13707202 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_m169_230_74_74_36_29_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_m169_230_74_74_36_29_1]
  exact hTR_m169_230_74_74_36_29_2
private theorem hPK_m169_230_74_74_36_29_0 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 338 0 0 = (1091601, 36032652) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_1 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 298 1091601 36032652 = (7348791, 270564987) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_2 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 258 7348791 270564987 = (14889671, 744208879) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_3 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 218 14889671 744208879 = (20121971, 1280856259) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_4 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 178 20121971 1280856259 = (23045471, 1695828313) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_5 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 138 23045471 1695828313 = (23804431, 1831664068) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_6 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 98 23804431 1831664068 = (23807151, 1832258126) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_7 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 58 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_8 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 40 18 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
private theorem hPK_m169_230_74_74_36_29_9 : pluckerChunk 230 74 74 36 304 29 37 cML_m169_230_74_74_36_29 rIL_m169_230_74_74_36_29 1443 18 0 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
theorem hPK_m169_230_74_74_36_29 : pluckerUGFast 230 74 74 36 304 29 = (23807151, 1832258126) := by
  apply pluckerUGFast_of_chunk hMF_m169_230_74_74_36_29 hsB_m169_230_74_74_36_29 hML_m169_230_74_74_36_29 hRL_m169_230_74_74_36_29
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_29_8]
  exact hPK_m169_230_74_74_36_29_9

private def cML_m167_227_73_73_35_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_m167_227_73_73_35_77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387]
private theorem hMF_m167_227_73_73_35_77 : cFastB 73 73 35 300 73 73 = 1404 := by decide +kernel
private theorem hsB_m167_227_73_73_35_77 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_m167_227_73_73_35_77 : buildCMid 73 73 35 300 (nmin (227 + 1) 73) 0 = cML_m167_227_73_73_35_77 := by decide +kernel
private theorem hRL_m167_227_73_73_35_77 : buildRInf 77 1404 200 1 = rIL_m167_227_73_73_35_77 := by decide +kernel
theorem hTS_m167_227_73_73_35_77 : triStatsFast 227 73 73 35 = (268866, 35258418, 12701454) := by decide +kernel
private theorem hTR_m167_227_73_73_35_77_0 : triRankChunk 167 73 73 35 80 148 0 = 958140 := by decide +kernel
private theorem hTR_m167_227_73_73_35_77_1 : triRankChunk 167 73 73 35 80 68 958140 = 7767655 := by decide +kernel
private theorem hTR_m167_227_73_73_35_77_2 : triRankChunk 167 73 73 35 68 0 7767655 = 13032809 := by decide +kernel
theorem hTR_m167_227_73_73_35_77 : triRankFastB 167 227 73 73 35 = 13032809 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_73_73_35_77_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_73_73_35_77_1]
  exact hTR_m167_227_73_73_35_77_2
private theorem hPK_m167_227_73_73_35_77_0 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 333 0 0 = (788151, 63858261) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_1 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 293 788151 63858261 = (5048976, 429378421) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_2 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 253 5048976 429378421 = (9476723, 924374986) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_3 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 213 9476723 924374986 = (11658668, 1253635802) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_4 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 173 11658668 1253635802 = (11980189, 1313574982) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_5 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 133 11980189 1313574982 = (11980189, 1313574982) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_6 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 93 11980189 1313574982 = (11980189, 1313574982) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_7 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 53 11980189 1313574982 = (11980189, 1313574982) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_8 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 40 13 11980189 1313574982 = (11980189, 1313574982) := by decide +kernel
private theorem hPK_m167_227_73_73_35_77_9 : pluckerChunk 227 73 73 35 300 77 37 cML_m167_227_73_73_35_77 rIL_m167_227_73_73_35_77 1404 13 0 11980189 1313574982 = (11980189, 1313574982) := by decide +kernel
theorem hPK_m167_227_73_73_35_77 : pluckerUGFast 227 73 73 35 300 77 = (11980189, 1313574982) := by
  apply pluckerUGFast_of_chunk hMF_m167_227_73_73_35_77 hsB_m167_227_73_73_35_77 hML_m167_227_73_73_35_77 hRL_m167_227_73_73_35_77
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_73_73_35_77_8]
  exact hPK_m167_227_73_73_35_77_9

private def cML_m160_218_69_69_32_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_m160_218_69_69_32_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem hMF_m160_218_69_69_32_41 : cFastB 69 69 32 287 69 69 = 1254 := by decide +kernel
private theorem hsB_m160_218_69_69_32_41 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_m160_218_69_69_32_41 : buildCMid 69 69 32 287 (nmin (218 + 1) 69) 0 = cML_m160_218_69_69_32_41 := by decide +kernel
private theorem hRL_m160_218_69_69_32_41 : buildRInf 41 1254 200 1 = rIL_m160_218_69_69_32_41 := by decide +kernel
theorem hTS_m160_218_69_69_32_41 : triStatsFast 218 69 69 32 = (231363, 29077334, 10315294) := by decide +kernel
private theorem hTR_m160_218_69_69_32_41_0 : triRankChunk 160 69 69 32 80 139 0 = 864581 := by decide +kernel
private theorem hTR_m160_218_69_69_32_41_1 : triRankChunk 160 69 69 32 80 59 864581 = 7094939 := by decide +kernel
private theorem hTR_m160_218_69_69_32_41_2 : triRankChunk 160 69 69 32 59 0 7094939 = 10743650 := by decide +kernel
theorem hTR_m160_218_69_69_32_41 : triRankFastB 160 218 69 69 32 = 10743650 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_69_69_32_41_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_69_69_32_41_1]
  exact hTR_m160_218_69_69_32_41_2
private theorem hPK_m160_218_69_69_32_41_0 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 316 0 0 = (948801, 42709728) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_1 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 276 948801 42709728 = (6056564, 301288136) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_2 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 236 6056564 301288136 = (11285964, 717193756) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_3 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 196 11285964 717193756 = (14508964, 1101014576) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_4 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 156 14508964 1101014576 = (15743054, 1295128109) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_5 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 116 15743054 1295128109 = (15795056, 1305144378) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_6 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 76 15795056 1305144378 = (15795056, 1305144378) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_7 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 40 36 15795056 1305144378 = (15795056, 1305144378) := by decide +kernel
private theorem hPK_m160_218_69_69_32_41_8 : pluckerChunk 218 69 69 32 287 41 35 cML_m160_218_69_69_32_41 rIL_m160_218_69_69_32_41 1254 36 0 15795056 1305144378 = (15795056, 1305144378) := by decide +kernel
theorem hPK_m160_218_69_69_32_41 : pluckerUGFast 218 69 69 32 287 41 = (15795056, 1305144378) := by
  apply pluckerUGFast_of_chunk hMF_m160_218_69_69_32_41 hsB_m160_218_69_69_32_41 hML_m160_218_69_69_32_41 hRL_m160_218_69_69_32_41
  rw [show 69 + 287 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_69_69_32_41_7]
  exact hPK_m160_218_69_69_32_41_8

private def cML_m149_203_65_65_29_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_m149_203_65_65_29_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_m149_203_65_65_29_47 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem hsB_m149_203_65_65_29_47 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_m149_203_65_65_29_47 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_m149_203_65_65_29_47 := by decide +kernel
private theorem hRL_m149_203_65_65_29_47 : buildRInf 47 1110 200 1 = rIL_m149_203_65_65_29_47 := by decide +kernel
theorem hTS_m149_203_65_65_29_47 : triStatsFast 203 65 65 29 = (190365, 22310630, 7966565) := by decide +kernel
private theorem hTR_m149_203_65_65_29_47_0 : triRankChunk 149 65 65 29 80 124 0 = 837844 := by decide +kernel
private theorem hTR_m149_203_65_65_29_47_1 : triRankChunk 149 65 65 29 80 44 837844 = 6518010 := by decide +kernel
private theorem hTR_m149_203_65_65_29_47_2 : triRankChunk 149 65 65 29 44 0 6518010 = 8220065 := by decide +kernel
theorem hTR_m149_203_65_65_29_47 : triRankFastB 149 203 65 65 29 = 8220065 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_65_65_29_47_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_m149_203_65_65_29_47_1]
  exact hTR_m149_203_65_65_29_47_2
private theorem hPK_m149_203_65_65_29_47_0 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 293 0 0 = (823851, 42033465) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_1 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 253 823851 42033465 = (4926282, 279213996) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_2 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 213 4926282 279213996 = (8551322, 601384696) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_3 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 173 8551322 601384696 = (10400378, 837934994) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_4 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 133 10400378 837934994 = (10705987, 887726016) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_5 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 93 10705987 887726016 = (10705987, 887726016) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_6 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 53 10705987 887726016 = (10705987, 887726016) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_7 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 40 13 10705987 887726016 = (10705987, 887726016) := by decide +kernel
private theorem hPK_m149_203_65_65_29_47_8 : pluckerChunk 203 65 65 29 268 47 33 cML_m149_203_65_65_29_47 rIL_m149_203_65_65_29_47 1110 13 0 10705987 887726016 = (10705987, 887726016) := by decide +kernel
theorem hPK_m149_203_65_65_29_47 : pluckerUGFast 203 65 65 29 268 47 = (10705987, 887726016) := by
  apply pluckerUGFast_of_chunk hMF_m149_203_65_65_29_47 hsB_m149_203_65_65_29_47 hML_m149_203_65_65_29_47 hRL_m149_203_65_65_29_47
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m149_203_65_65_29_47_7]
  exact hPK_m149_203_65_65_29_47_8

private def cML_m146_199_63_63_29_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_m146_199_63_63_29_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_m146_199_63_63_29_48 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem hsB_m146_199_63_63_29_48 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_m146_199_63_63_29_48 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_m146_199_63_63_29_48 := by decide +kernel
private theorem hRL_m146_199_63_63_29_48 : buildRInf 48 1050 200 1 = rIL_m146_199_63_63_29_48 := by decide +kernel
theorem hTS_m146_199_63_63_29_48 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem hTR_m146_199_63_63_29_48_0 : triRankChunk 146 63 63 29 80 120 0 = 799413 := by decide +kernel
private theorem hTR_m146_199_63_63_29_48_1 : triRankChunk 146 63 63 29 80 40 799413 = 6184594 := by decide +kernel
private theorem hTR_m146_199_63_63_29_48_2 : triRankChunk 146 63 63 29 40 0 6184594 = 7497069 := by decide +kernel
theorem hTR_m146_199_63_63_29_48 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_29_48_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_29_48_1]
  exact hTR_m146_199_63_63_29_48_2
private theorem hPK_m146_199_63_63_29_48_0 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 285 0 0 = (794101, 41311121) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_1 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 245 794101 41311121 = (4611631, 268218801) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_2 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 205 4611631 268218801 = (7801191, 559918701) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_3 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 165 7801191 559918701 = (9311161, 756554503) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_4 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 125 9311161 756554503 = (9484978, 785142480) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_5 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 85 9484978 785142480 = (9484978, 785142480) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_6 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 45 9484978 785142480 = (9484978, 785142480) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_7 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 40 5 9484978 785142480 = (9484978, 785142480) := by decide +kernel
private theorem hPK_m146_199_63_63_29_48_8 : pluckerChunk 199 63 63 29 262 48 32 cML_m146_199_63_63_29_48 rIL_m146_199_63_63_29_48 1050 5 0 9484978 785142480 = (9484978, 785142480) := by decide +kernel
theorem hPK_m146_199_63_63_29_48 : pluckerUGFast 199 63 63 29 262 48 = (9484978, 785142480) := by
  apply pluckerUGFast_of_chunk hMF_m146_199_63_63_29_48 hsB_m146_199_63_63_29_48 hML_m146_199_63_63_29_48 hRL_m146_199_63_63_29_48
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_48_7]
  exact hPK_m146_199_63_63_29_48_8

private def cML_m138_188_59_59_25_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_m138_188_59_59_25_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907]
private theorem hMF_m138_188_59_59_25_21 : cFastB 59 59 25 247 59 59 = 910 := by decide +kernel
private theorem hsB_m138_188_59_59_25_21 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem hML_m138_188_59_59_25_21 : buildCMid 59 59 25 247 (nmin (188 + 1) 59) 0 = cML_m138_188_59_59_25_21 := by decide +kernel
private theorem hRL_m138_188_59_59_25_21 : buildRInf 21 910 200 1 = rIL_m138_188_59_59_25_21 := by decide +kernel
theorem hTS_m138_188_59_59_25_21 : triStatsFast 188 59 59 25 = (145145, 15712515, 5485545) := by decide +kernel
private theorem hTR_m138_188_59_59_25_21_0 : triRankChunk 138 59 59 25 80 109 0 = 734479 := by decide +kernel
private theorem hTR_m138_188_59_59_25_21_1 : triRankChunk 138 59 59 25 80 29 734479 = 5305141 := by decide +kernel
private theorem hTR_m138_188_59_59_25_21_2 : triRankChunk 138 59 59 25 29 0 5305141 = 5829951 := by decide +kernel
theorem hTR_m138_188_59_59_25_21 : triRankFastB 138 188 59 59 25 = 5829951 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_25_21_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_25_21_1]
  exact hTR_m138_188_59_59_25_21_2
private theorem hPK_m138_188_59_59_25_21_0 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 40 266 0 0 = (889301, 22247818) := by decide +kernel
private theorem hPK_m138_188_59_59_25_21_1 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 40 226 889301 22247818 = (4904501, 157960162) := by decide +kernel
private theorem hPK_m138_188_59_59_25_21_2 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 40 186 4904501 157960162 = (8208061, 381679862) := by decide +kernel
private theorem hPK_m138_188_59_59_25_21_3 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 40 146 8208061 381679862 = (10055621, 579212362) := by decide +kernel
private theorem hPK_m138_188_59_59_25_21_4 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 40 106 10055621 579212362 = (10520586, 645599083) := by decide +kernel
private theorem hPK_m138_188_59_59_25_21_5 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 40 66 10520586 645599083 = (10521012, 645676311) := by decide +kernel
private theorem hPK_m138_188_59_59_25_21_6 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 40 26 10521012 645676311 = (10521012, 645676311) := by decide +kernel
private theorem hPK_m138_188_59_59_25_21_7 : pluckerChunk 188 59 59 25 247 21 30 cML_m138_188_59_59_25_21 rIL_m138_188_59_59_25_21 910 26 0 10521012 645676311 = (10521012, 645676311) := by decide +kernel
theorem hPK_m138_188_59_59_25_21 : pluckerUGFast 188 59 59 25 247 21 = (10521012, 645676311) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_59_59_25_21 hsB_m138_188_59_59_25_21 hML_m138_188_59_59_25_21 hRL_m138_188_59_59_25_21
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_21_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_21_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_21_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_21_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_21_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_21_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_21_6]
  exact hPK_m138_188_59_59_25_21_7

private def cML_m135_184_57_57_26_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m135_184_57_57_26_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861]
private theorem hMF_m135_184_57_57_26_30 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem hsB_m135_184_57_57_26_30 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m135_184_57_57_26_30 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_m135_184_57_57_26_30 := by decide +kernel
private theorem hRL_m135_184_57_57_26_30 : buildRInf 30 864 200 1 = rIL_m135_184_57_57_26_30 := by decide +kernel
theorem hTS_m135_184_57_57_26_30 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem hTR_m135_184_57_57_26_30_0 : triRankChunk 135 57 57 26 80 105 0 = 705315 := by decide +kernel
private theorem hTR_m135_184_57_57_26_30_1 : triRankChunk 135 57 57 26 80 25 705315 = 4979316 := by decide +kernel
private theorem hTR_m135_184_57_57_26_30_2 : triRankChunk 135 57 57 26 25 0 4979316 = 5321541 := by decide +kernel
theorem hTR_m135_184_57_57_26_30 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_30_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_30_1]
  exact hTR_m135_184_57_57_26_30_2
private theorem hPK_m135_184_57_57_26_30_0 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 40 258 0 0 = (811951, 27623720) := by decide +kernel
private theorem hPK_m135_184_57_57_26_30_1 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 40 218 811951 27623720 = (4293887, 179957125) := by decide +kernel
private theorem hPK_m135_184_57_57_26_30_2 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 40 178 4293887 179957125 = (6942127, 388281445) := by decide +kernel
private theorem hPK_m135_184_57_57_26_30_3 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 40 138 6942127 388281445 = (8208048, 536831702) := by decide +kernel
private theorem hPK_m135_184_57_57_26_30_4 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 40 98 8208048 536831702 = (8355043, 559024934) := by decide +kernel
private theorem hPK_m135_184_57_57_26_30_5 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 40 58 8355043 559024934 = (8355043, 559024934) := by decide +kernel
private theorem hPK_m135_184_57_57_26_30_6 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 40 18 8355043 559024934 = (8355043, 559024934) := by decide +kernel
private theorem hPK_m135_184_57_57_26_30_7 : pluckerChunk 184 57 57 26 241 30 29 cML_m135_184_57_57_26_30 rIL_m135_184_57_57_26_30 864 18 0 8355043 559024934 = (8355043, 559024934) := by decide +kernel
theorem hPK_m135_184_57_57_26_30 : pluckerUGFast 184 57 57 26 241 30 = (8355043, 559024934) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_57_57_26_30 hsB_m135_184_57_57_26_30 hML_m135_184_57_57_26_30 hRL_m135_184_57_57_26_30
  rw [show 57 + 241 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_30_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_30_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_30_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_30_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_30_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_30_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_30_6]
  exact hPK_m135_184_57_57_26_30_7

private def cML_m130_177_55_55_25_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_m130_177_55_55_25_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781]
private theorem hMF_m130_177_55_55_25_24 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem hsB_m130_177_55_55_25_24 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_m130_177_55_55_25_24 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_m130_177_55_55_25_24 := by decide +kernel
private theorem hRL_m130_177_55_55_25_24 : buildRInf 24 806 200 1 = rIL_m130_177_55_55_25_24 := by decide +kernel
theorem hTS_m130_177_55_55_25_24 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem hTR_m130_177_55_55_25_24_0 : triRankChunk 130 55 55 25 80 98 0 = 692798 := by decide +kernel
private theorem hTR_m130_177_55_55_25_24_1 : triRankChunk 130 55 55 25 80 18 692798 = 4468750 := by decide +kernel
private theorem hTR_m130_177_55_55_25_24_2 : triRankChunk 130 55 55 25 18 0 4468750 = 4602415 := by decide +kernel
theorem hTR_m130_177_55_55_25_24 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_24_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_24_1]
  exact hTR_m130_177_55_55_25_24_2
private theorem hPK_m130_177_55_55_25_24_0 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 40 247 0 0 = (806001, 22585575) := by decide +kernel
private theorem hPK_m130_177_55_55_25_24_1 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 40 207 806001 22585575 = (4096739, 149457125) := by decide +kernel
private theorem hPK_m130_177_55_55_25_24_2 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 40 167 4096739 149457125 = (6514259, 328911385) := by decide +kernel
private theorem hPK_m130_177_55_55_25_24_3 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 40 127 6514259 328911385 = (7642329, 456114477) := by decide +kernel
private theorem hPK_m130_177_55_55_25_24_4 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 40 87 7642329 456114477 = (7757689, 472963294) := by decide +kernel
private theorem hPK_m130_177_55_55_25_24_5 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 40 47 7757689 472963294 = (7757689, 472963294) := by decide +kernel
private theorem hPK_m130_177_55_55_25_24_6 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 40 7 7757689 472963294 = (7757689, 472963294) := by decide +kernel
private theorem hPK_m130_177_55_55_25_24_7 : pluckerChunk 177 55 55 25 232 24 28 cML_m130_177_55_55_25_24 rIL_m130_177_55_55_25_24 806 7 0 7757689 472963294 = (7757689, 472963294) := by decide +kernel
theorem hPK_m130_177_55_55_25_24 : pluckerUGFast 177 55 55 25 232 24 = (7757689, 472963294) := by
  apply pluckerUGFast_of_chunk hMF_m130_177_55_55_25_24 hsB_m130_177_55_55_25_24 hML_m130_177_55_55_25_24 hRL_m130_177_55_55_25_24
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_24_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_24_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_24_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_24_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_24_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_24_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_24_6]
  exact hPK_m130_177_55_55_25_24_7

private def cML_m125_171_53_53_24_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_m125_171_53_53_24_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711]
private theorem hMF_m125_171_53_53_24_26 : cFastB 53 53 24 224 53 53 = 750 := by decide +kernel
private theorem hsB_m125_171_53_53_24_26 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_m125_171_53_53_24_26 : buildCMid 53 53 24 224 (nmin (171 + 1) 53) 0 = cML_m125_171_53_53_24_26 := by decide +kernel
private theorem hRL_m125_171_53_53_24_26 : buildRInf 26 750 200 1 = rIL_m125_171_53_53_24_26 := by decide +kernel
theorem hTS_m125_171_53_53_24_26 : triStatsFast 171 53 53 24 = (109125, 10728500, 3727825) := by decide +kernel
private theorem hTR_m125_171_53_53_24_26_0 : triRankChunk 125 53 53 24 80 92 0 = 653633 := by decide +kernel
private theorem hTR_m125_171_53_53_24_26_1 : triRankChunk 125 53 53 24 80 12 653633 = 3916187 := by decide +kernel
private theorem hTR_m125_171_53_53_24_26_2 : triRankChunk 125 53 53 24 12 0 3916187 = 3958684 := by decide +kernel
theorem hTR_m125_171_53_53_24_26 : triRankFastB 125 171 53 53 24 = 3958684 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_m125_171_53_53_24_26_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_m125_171_53_53_24_26_1]
  exact hTR_m125_171_53_53_24_26_2
private theorem hPK_m125_171_53_53_24_26_0 : pluckerChunk 171 53 53 24 224 26 27 cML_m125_171_53_53_24_26 rIL_m125_171_53_53_24_26 750 40 237 0 0 = (758401, 22770865) := by decide +kernel
private theorem hPK_m125_171_53_53_24_26_1 : pluckerChunk 171 53 53 24 224 26 27 cML_m125_171_53_53_24_26 rIL_m125_171_53_53_24_26 750 40 197 758401 22770865 = (3654617, 143034784) := by decide +kernel
private theorem hPK_m125_171_53_53_24_26_2 : pluckerChunk 171 53 53 24 224 26 27 cML_m125_171_53_53_24_26 rIL_m125_171_53_53_24_26 750 40 157 3654617 143034784 = (5637777, 297548564) := by decide +kernel
private theorem hPK_m125_171_53_53_24_26_3 : pluckerChunk 171 53 53 24 224 26 27 cML_m125_171_53_53_24_26 rIL_m125_171_53_53_24_26 750 40 117 5637777 297548564 = (6424101, 388516546) := by decide +kernel
private theorem hPK_m125_171_53_53_24_26_4 : pluckerChunk 171 53 53 24 224 26 27 cML_m125_171_53_53_24_26 rIL_m125_171_53_53_24_26 750 40 77 6424101 388516546 = (6455906, 393253206) := by decide +kernel
private theorem hPK_m125_171_53_53_24_26_5 : pluckerChunk 171 53 53 24 224 26 27 cML_m125_171_53_53_24_26 rIL_m125_171_53_53_24_26 750 40 37 6455906 393253206 = (6455906, 393253206) := by decide +kernel
private theorem hPK_m125_171_53_53_24_26_6 : pluckerChunk 171 53 53 24 224 26 27 cML_m125_171_53_53_24_26 rIL_m125_171_53_53_24_26 750 37 0 6455906 393253206 = (6455906, 393253206) := by decide +kernel
theorem hPK_m125_171_53_53_24_26 : pluckerUGFast 171 53 53 24 224 26 = (6455906, 393253206) := by
  apply pluckerUGFast_of_chunk hMF_m125_171_53_53_24_26 hsB_m125_171_53_53_24_26 hML_m125_171_53_53_24_26 hRL_m125_171_53_53_24_26
  rw [show 53 + 224 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_26_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_26_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_26_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_26_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_26_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_26_5]
  exact hPK_m125_171_53_53_24_26_6

private def cML_m114_156_46_46_18_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 398, 415, 431, 446, 460, 473, 485, 496, 506, 515, 523, 530, 536, 541, 545, 548, 550]
private def rIL_m114_156_46_46_18_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem hMF_m114_156_46_46_18_18 : cFastB 46 46 18 202 46 46 = 551 := by decide +kernel
private theorem hsB_m114_156_46_46_18_18 : Nat.sqrt 551 = 23 := by decide +kernel
private theorem hML_m114_156_46_46_18_18 : buildCMid 46 46 18 202 (nmin (156 + 1) 46) 0 = cML_m114_156_46_46_18_18 := by decide +kernel
private theorem hRL_m114_156_46_46_18_18 : buildRInf 18 551 200 1 = rIL_m114_156_46_46_18_18 := by decide +kernel
theorem hTS_m114_156_46_46_18_18 : triStatsFast 156 46 46 18 = (73834, 6580593, 2154828) := by decide +kernel
private theorem hTR_m114_156_46_46_18_18_0 : triRankChunk 114 46 46 18 80 77 0 = 519614 := by decide +kernel
private theorem hTR_m114_156_46_46_18_18_1 : triRankChunk 114 46 46 18 77 0 519614 = 2466456 := by decide +kernel
theorem hTR_m114_156_46_46_18_18 : triRankFastB 114 156 46 46 18 = 2466456 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_m114_156_46_46_18_18_0]
  exact hTR_m114_156_46_46_18_18_1
private theorem hPK_m114_156_46_46_18_18_0 : pluckerChunk 156 46 46 18 202 18 23 cML_m114_156_46_46_18_18 rIL_m114_156_46_46_18_18 551 40 208 0 0 = (716375, 15783671) := by decide +kernel
private theorem hPK_m114_156_46_46_18_18_1 : pluckerChunk 156 46 46 18 202 18 23 cML_m114_156_46_46_18_18 rIL_m114_156_46_46_18_18 551 40 168 716375 15783671 = (2789392, 93455491) := by decide +kernel
private theorem hPK_m114_156_46_46_18_18_2 : pluckerChunk 156 46 46 18 202 18 23 cML_m114_156_46_46_18_18 rIL_m114_156_46_46_18_18 551 40 128 2789392 93455491 = (4030092, 187541951) := by decide +kernel
private theorem hPK_m114_156_46_46_18_18_3 : pluckerChunk 156 46 46 18 202 18 23 cML_m114_156_46_46_18_18 rIL_m114_156_46_46_18_18 551 40 88 4030092 187541951 = (4403828, 229356173) := by decide +kernel
private theorem hPK_m114_156_46_46_18_18_4 : pluckerChunk 156 46 46 18 202 18 23 cML_m114_156_46_46_18_18 rIL_m114_156_46_46_18_18 551 40 48 4403828 229356173 = (4405105, 229543785) := by decide +kernel
private theorem hPK_m114_156_46_46_18_18_5 : pluckerChunk 156 46 46 18 202 18 23 cML_m114_156_46_46_18_18 rIL_m114_156_46_46_18_18 551 40 8 4405105 229543785 = (4405105, 229543785) := by decide +kernel
private theorem hPK_m114_156_46_46_18_18_6 : pluckerChunk 156 46 46 18 202 18 23 cML_m114_156_46_46_18_18 rIL_m114_156_46_46_18_18 551 8 0 4405105 229543785 = (4405105, 229543785) := by decide +kernel
theorem hPK_m114_156_46_46_18_18 : pluckerUGFast 156 46 46 18 202 18 = (4405105, 229543785) := by
  apply pluckerUGFast_of_chunk hMF_m114_156_46_46_18_18 hsB_m114_156_46_46_18_18 hML_m114_156_46_46_18_18 hRL_m114_156_46_46_18_18
  rw [show 46 + 202 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_18_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_18_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_18_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_18_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_18_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_46_46_18_18_5]
  exact hPK_m114_156_46_46_18_18_6

private def cML_m96_131_39_39_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_m96_131_39_39_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem hMF_m96_131_39_39_15_15 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem hsB_m96_131_39_39_15_15 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem hML_m96_131_39_39_15_15 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_m96_131_39_39_15_15 := by decide +kernel
private theorem hRL_m96_131_39_39_15_15 : buildRInf 15 400 200 1 = rIL_m96_131_39_39_15_15 := by decide +kernel
theorem hTS_m96_131_39_39_15_15 : triStatsFast 131 39 39 15 = (45000, 3371600, 1109200) := by decide +kernel
private theorem hTR_m96_131_39_39_15_15_0 : triRankChunk 96 39 39 15 80 52 0 = 466150 := by decide +kernel
private theorem hTR_m96_131_39_39_15_15_1 : triRankChunk 96 39 39 15 52 0 466150 = 1270550 := by decide +kernel
theorem hTR_m96_131_39_39_15_15 : triRankFastB 96 131 39 39 15 = 1270550 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_m96_131_39_39_15_15_0]
  exact hTR_m96_131_39_39_15_15_1
private theorem hPK_m96_131_39_39_15_15_0 : pluckerChunk 131 39 39 15 170 15 20 cML_m96_131_39_39_15_15 rIL_m96_131_39_39_15_15 400 40 169 0 0 = (578651, 11075351) := by decide +kernel
private theorem hPK_m96_131_39_39_15_15_1 : pluckerChunk 131 39 39 15 170 15 20 cML_m96_131_39_39_15_15 rIL_m96_131_39_39_15_15 400 40 129 578651 11075351 = (1724217, 56129154) := by decide +kernel
private theorem hPK_m96_131_39_39_15_15_2 : pluckerChunk 131 39 39 15 170 15 20 cML_m96_131_39_39_15_15 rIL_m96_131_39_39_15_15 400 40 89 1724217 56129154 = (2229913, 95230148) := by decide +kernel
private theorem hPK_m96_131_39_39_15_15_3 : pluckerChunk 131 39 39 15 170 15 20 cML_m96_131_39_39_15_15 rIL_m96_131_39_39_15_15 400 40 49 2229913 95230148 = (2263263, 98856883) := by decide +kernel
private theorem hPK_m96_131_39_39_15_15_4 : pluckerChunk 131 39 39 15 170 15 20 cML_m96_131_39_39_15_15 rIL_m96_131_39_39_15_15 400 40 9 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem hPK_m96_131_39_39_15_15_5 : pluckerChunk 131 39 39 15 170 15 20 cML_m96_131_39_39_15_15 rIL_m96_131_39_39_15_15 400 9 0 2263263 98856883 = (2263263, 98856883) := by decide +kernel
theorem hPK_m96_131_39_39_15_15 : pluckerUGFast 131 39 39 15 170 15 = (2263263, 98856883) := by
  apply pluckerUGFast_of_chunk hMF_m96_131_39_39_15_15 hsB_m96_131_39_39_15_15 hML_m96_131_39_39_15_15 hRL_m96_131_39_39_15_15
  rw [show 39 + 170 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_15_0]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_15_1]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_15_2]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_15_3]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_15_4]
  exact hPK_m96_131_39_39_15_15_5

private def cML_m88_120_36_36_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_m88_120_36_36_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_m88_120_36_36_14_14 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem hsB_m88_120_36_36_14_14 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_m88_120_36_36_14_14 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_m88_120_36_36_14_14 := by decide +kernel
private theorem hRL_m88_120_36_36_14_14 : buildRInf 14 345 200 1 = rIL_m88_120_36_36_14_14 := by decide +kernel
theorem hTS_m88_120_36_36_14_14 : triStatsFast 120 36 36 14 = (35535, 2441105, 809075) := by decide +kernel
private theorem hTR_m88_120_36_36_14_14_0 : triRankChunk 88 36 36 14 80 41 0 = 441070 := by decide +kernel
private theorem hTR_m88_120_36_36_14_14_1 : triRankChunk 88 36 36 14 41 0 441070 = 920045 := by decide +kernel
theorem hTR_m88_120_36_36_14_14 : triRankFastB 88 120 36 36 14 = 920045 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_m88_120_36_36_14_14_0]
  exact hTR_m88_120_36_36_14_14_1
private theorem hPK_m88_120_36_36_14_14_0 : pluckerChunk 120 36 36 14 156 14 18 cML_m88_120_36_36_14_14 rIL_m88_120_36_36_14_14 345 40 152 0 0 = (506819, 9346305) := by decide +kernel
private theorem hPK_m88_120_36_36_14_14_1 : pluckerChunk 120 36 36 14 156 14 18 cML_m88_120_36_36_14_14 rIL_m88_120_36_36_14_14 345 40 112 506819 9346305 = (1341508, 43234593) := by decide +kernel
private theorem hPK_m88_120_36_36_14_14_2 : pluckerChunk 120 36 36 14 156 14 18 cML_m88_120_36_36_14_14 rIL_m88_120_36_36_14_14 345 40 72 1341508 43234593 = (1626609, 65188685) := by decide +kernel
private theorem hPK_m88_120_36_36_14_14_3 : pluckerChunk 120 36 36 14 156 14 18 cML_m88_120_36_36_14_14 rIL_m88_120_36_36_14_14 345 40 32 1626609 65188685 = (1629023, 65452399) := by decide +kernel
private theorem hPK_m88_120_36_36_14_14_4 : pluckerChunk 120 36 36 14 156 14 18 cML_m88_120_36_36_14_14 rIL_m88_120_36_36_14_14 345 32 0 1629023 65452399 = (1629023, 65452399) := by decide +kernel
theorem hPK_m88_120_36_36_14_14 : pluckerUGFast 120 36 36 14 156 14 = (1629023, 65452399) := by
  apply pluckerUGFast_of_chunk hMF_m88_120_36_36_14_14 hsB_m88_120_36_36_14_14 hML_m88_120_36_36_14_14 hRL_m88_120_36_36_14_14
  rw [show 36 + 156 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_14_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_14_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_14_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_14_3]
  exact hPK_m88_120_36_36_14_14_4

private def cML_m76_104_31_31_14_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_m76_104_31_31_14_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261]
private theorem hMF_m76_104_31_31_14_6 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem hsB_m76_104_31_31_14_6 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_m76_104_31_31_14_6 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_m76_104_31_31_14_6 := by decide +kernel
private theorem hRL_m76_104_31_31_14_6 : buildRInf 6 270 200 1 = rIL_m76_104_31_31_14_6 := by decide +kernel
theorem hTS_m76_104_31_31_14_6 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem hTR_m76_104_31_31_14_6_0 : triRankChunk 76 31 31 14 80 25 0 = 385725 := by decide +kernel
private theorem hTR_m76_104_31_31_14_6_1 : triRankChunk 76 31 31 14 25 0 385725 = 538946 := by decide +kernel
theorem hTR_m76_104_31_31_14_6 : triRankFastB 76 104 31 31 14 = 538946 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m76_104_31_31_14_6_0]
  exact hTR_m76_104_31_31_14_6_1
private theorem hPK_m76_104_31_31_14_6_0 : pluckerChunk 104 31 31 14 135 6 16 cML_m76_104_31_31_14_6 rIL_m76_104_31_31_14_6 270 40 126 0 0 = (426341, 4734238) := by decide +kernel
private theorem hPK_m76_104_31_31_14_6_1 : pluckerChunk 104 31 31 14 135 6 16 cML_m76_104_31_31_14_6 rIL_m76_104_31_31_14_6 270 40 86 426341 4734238 = (993173, 24340426) := by decide +kernel
private theorem hPK_m76_104_31_31_14_6_2 : pluckerChunk 104 31 31 14 135 6 16 cML_m76_104_31_31_14_6 rIL_m76_104_31_31_14_6 270 40 46 993173 24340426 = (1140434, 34476219) := by decide +kernel
private theorem hPK_m76_104_31_31_14_6_3 : pluckerChunk 104 31 31 14 135 6 16 cML_m76_104_31_31_14_6 rIL_m76_104_31_31_14_6 270 40 6 1140434 34476219 = (1140443, 34477142) := by decide +kernel
private theorem hPK_m76_104_31_31_14_6_4 : pluckerChunk 104 31 31 14 135 6 16 cML_m76_104_31_31_14_6 rIL_m76_104_31_31_14_6 270 6 0 1140443 34477142 = (1140443, 34477142) := by decide +kernel
theorem hPK_m76_104_31_31_14_6 : pluckerUGFast 104 31 31 14 135 6 = (1140443, 34477142) := by
  apply pluckerUGFast_of_chunk hMF_m76_104_31_31_14_6 hsB_m76_104_31_31_14_6 hML_m76_104_31_31_14_6 hRL_m76_104_31_31_14_6
  rw [show 31 + 135 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_6_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_6_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_6_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_14_6_3]
  exact hPK_m76_104_31_31_14_6_4

private def cML_m71_97_29_29_14_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 149, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_m71_97_29_29_14_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem hMF_m71_97_29_29_14_5 : cFastB 29 29 14 126 29 29 = 240 := by decide +kernel
private theorem hsB_m71_97_29_29_14_5 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_m71_97_29_29_14_5 : buildCMid 29 29 14 126 (nmin (97 + 1) 29) 0 = cML_m71_97_29_29_14_5 := by decide +kernel
private theorem hRL_m71_97_29_29_14_5 : buildRInf 5 240 200 1 = rIL_m71_97_29_29_14_5 := by decide +kernel
theorem hTS_m71_97_29_29_14_5 : triStatsFast 97 29 29 14 = (20040, 1112440, 374520) := by decide +kernel
private theorem hTR_m71_97_29_29_14_5_0 : triRankChunk 71 29 29 14 80 18 0 = 352913 := by decide +kernel
private theorem hTR_m71_97_29_29_14_5_1 : triRankChunk 71 29 29 14 18 0 352913 = 418556 := by decide +kernel
theorem hTR_m71_97_29_29_14_5 : triRankFastB 71 97 29 29 14 = 418556 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m71_97_29_29_14_5_0]
  exact hTR_m71_97_29_29_14_5_1
private theorem hPK_m71_97_29_29_14_5_0 : pluckerChunk 97 29 29 14 126 5 15 cML_m71_97_29_29_14_5 rIL_m71_97_29_29_14_5 240 40 115 0 0 = (374043, 3923745) := by decide +kernel
private theorem hPK_m71_97_29_29_14_5_1 : pluckerChunk 97 29 29 14 126 5 15 cML_m71_97_29_29_14_5 rIL_m71_97_29_29_14_5 240 40 75 374043 3923745 = (815857, 19237635) := by decide +kernel
private theorem hPK_m71_97_29_29_14_5_2 : pluckerChunk 97 29 29 14 126 5 15 cML_m71_97_29_29_14_5 rIL_m71_97_29_29_14_5 240 40 35 815857 19237635 = (901116, 24966637) := by decide +kernel
private theorem hPK_m71_97_29_29_14_5_3 : pluckerChunk 97 29 29 14 126 5 15 cML_m71_97_29_29_14_5 rIL_m71_97_29_29_14_5 240 35 0 901116 24966637 = (901116, 24966637) := by decide +kernel
theorem hPK_m71_97_29_29_14_5 : pluckerUGFast 97 29 29 14 126 5 = (901116, 24966637) := by
  apply pluckerUGFast_of_chunk hMF_m71_97_29_29_14_5 hsB_m71_97_29_29_14_5 hML_m71_97_29_29_14_5 hRL_m71_97_29_29_14_5
  rw [show 29 + 126 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_14_5_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_14_5_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_14_5_2]
  exact hPK_m71_97_29_29_14_5_3

private def cML_m63_86_25_25_12_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_m63_86_25_25_12_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem hMF_m63_86_25_25_12_4 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem hsB_m63_86_25_25_12_4 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem hML_m63_86_25_25_12_4 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_m63_86_25_25_12_4 := by decide +kernel
private theorem hRL_m63_86_25_25_12_4 : buildRInf 4 182 200 1 = rIL_m63_86_25_25_12_4 := by decide +kernel
theorem hTS_m63_86_25_25_12_4 : triStatsFast 86 25 25 12 = (13559, 665028, 218218) := by decide +kernel
private theorem hTR_m63_86_25_25_12_4_0 : triRankChunk 63 25 25 12 80 7 0 = 248247 := by decide +kernel
private theorem hTR_m63_86_25_25_12_4_1 : triRankChunk 63 25 25 12 7 0 248247 = 253161 := by decide +kernel
theorem hTR_m63_86_25_25_12_4 : triRankFastB 63 86 25 25 12 = 253161 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_m63_86_25_25_12_4_0]
  exact hTR_m63_86_25_25_12_4_1
private theorem hPK_m63_86_25_25_12_4_0 : pluckerChunk 86 25 25 12 111 4 13 cML_m63_86_25_25_12_4 rIL_m63_86_25_25_12_4 182 40 96 0 0 = (277672, 2929869) := by decide +kernel
private theorem hPK_m63_86_25_25_12_4_1 : pluckerChunk 86 25 25 12 111 4 13 cML_m63_86_25_25_12_4 rIL_m63_86_25_25_12_4 182 40 56 277672 2929869 = (528072, 12015969) := by decide +kernel
private theorem hPK_m63_86_25_25_12_4_2 : pluckerChunk 86 25 25 12 111 4 13 cML_m63_86_25_25_12_4 rIL_m63_86_25_25_12_4 182 40 16 528072 12015969 = (549288, 13420609) := by decide +kernel
private theorem hPK_m63_86_25_25_12_4_3 : pluckerChunk 86 25 25 12 111 4 13 cML_m63_86_25_25_12_4 rIL_m63_86_25_25_12_4 182 16 0 549288 13420609 = (549288, 13420609) := by decide +kernel
theorem hPK_m63_86_25_25_12_4 : pluckerUGFast 86 25 25 12 111 4 = (549288, 13420609) := by
  apply pluckerUGFast_of_chunk hMF_m63_86_25_25_12_4 hsB_m63_86_25_25_12_4 hML_m63_86_25_25_12_4 hRL_m63_86_25_25_12_4
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_4_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_4_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_4_2]
  exact hPK_m63_86_25_25_12_4_3

private def cML_m54_74_22_22_10_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_m54_74_22_22_10_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem hMF_m54_74_22_22_10_3 : cFastB 22 22 10 96 22 22 = 143 := by decide +kernel
private theorem hsB_m54_74_22_22_10_3 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_m54_74_22_22_10_3 : buildCMid 22 22 10 96 (nmin (74 + 1) 22) 0 = cML_m54_74_22_22_10_3 := by decide +kernel
private theorem hRL_m54_74_22_22_10_3 : buildRInf 3 143 200 1 = rIL_m54_74_22_22_10_3 := by decide +kernel
theorem hTS_m54_74_22_22_10_3 : triStatsFast 74 22 22 10 = (9152, 387244, 128920) := by decide +kernel
private theorem hTR_m54_74_22_22_10_3_0 : triRankChunk 54 22 22 10 75 0 0 = 145507 := by decide +kernel
theorem hTR_m54_74_22_22_10_3 : triRankFastB 54 74 22 22 10 = 145507 := by
  apply triRankFastB_of_chunk
  exact hTR_m54_74_22_22_10_3_0
private theorem hPK_m54_74_22_22_10_3_0 : pluckerChunk 74 22 22 10 96 3 11 cML_m54_74_22_22_10_3 rIL_m54_74_22_22_10_3 143 40 78 0 0 = (197318, 2042801) := by decide +kernel
private theorem hPK_m54_74_22_22_10_3_1 : pluckerChunk 74 22 22 10 96 3 11 cML_m54_74_22_22_10_3 rIL_m54_74_22_22_10_3 143 40 38 197318 2042801 = (325473, 6631279) := by decide +kernel
private theorem hPK_m54_74_22_22_10_3_2 : pluckerChunk 74 22 22 10 96 3 11 cML_m54_74_22_22_10_3 rIL_m54_74_22_22_10_3 143 38 0 325473 6631279 = (327058, 6733857) := by decide +kernel
theorem hPK_m54_74_22_22_10_3 : pluckerUGFast 74 22 22 10 96 3 = (327058, 6733857) := by
  apply pluckerUGFast_of_chunk hMF_m54_74_22_22_10_3 hsB_m54_74_22_22_10_3 hML_m54_74_22_22_10_3 hRL_m54_74_22_22_10_3
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_m54_74_22_22_10_3_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m54_74_22_22_10_3_1]
  exact hPK_m54_74_22_22_10_3_2

end Koala7039
