import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351]
private theorem hMF_o4 : cFastB 72 72 34 297 72 72 = 1365 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 72 72 34 297 (nmin (225 + 1) 72) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1365 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 225 72 72 34 = (259350, 33689110, 12076820) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 165 72 72 34 80 146 0 = 915951 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 165 72 72 34 80 66 915951 = 7528601 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 165 72 72 34 66 0 7528601 = 12378915 := by decide +kernel
private theorem hTR_o4 : triRankFastB 165 225 72 72 34 = 12378915 := by
  apply triRankFastB_of_chunk
  rw [show 225 + 1 = 80 + 146 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 146 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 329 0 0 = (1216551, 8522295) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 289 1216551 8522295 = (8206691, 87534793) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 249 8206691 87534793 = (17014454, 336657878) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 209 17014454 336657878 = (23846700, 771114838) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 169 23846700 771114838 = (28496960, 1249764898) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 129 28496960 1249764898 = (30967961, 1598895579) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 89 30967961 1598895579 = (31585471, 1707962825) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 49 31585471 1707962825 = (31590411, 1709008312) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 40 9 31590411 1709008312 = (31590411, 1709008312) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 225 72 72 34 297 3 36 cML_o4 rIL_o4 1365 9 0 31590411 1709008312 = (31590411, 1709008312) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 225 72 72 34 297 3 = (31590411, 1709008312) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 72 + 297 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 2601 2800 1 ⟨165, 225, 72, 72, 34, 3, 145887⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980]
private theorem hMF_o6 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 5 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 202 88 88 41 80 196 0 = 1099573 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 202 88 88 41 80 116 1099573 = 9240233 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 202 88 88 41 80 36 9240233 = 25880271 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 202 88 88 41 36 0 25880271 = 27362898 := by decide +kernel
private theorem hTR_o6 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 80 + 196 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 196 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 411 0 0 = (1502151, 13518069) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 371 1502151 13518069 = (10559591, 131044619) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 331 10559591 131044619 = (27168427, 506460033) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 291 27168427 506460033 = (41659868, 1253821344) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 251 41659868 1253821344 = (53004547, 2276256981) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 211 53004547 2276256981 = (61123627, 3328903701) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 171 61123627 3328903701 = (66017717, 4153830125) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 131 66017717 4153830125 = (67912427, 4543782272) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 91 67912427 4543782272 = (68096122, 4587883244) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 51 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 40 11 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 275 88 88 41 363 5 44 cML_o6 rIL_o6 2016 11 0 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 275 88 88 41 363 5 = (68096122, 4587883244) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 363 = 40 + 411 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 411 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 2601 2800 1 ⟨202, 275, 88, 88, 41, 5, 4314⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1518, 1565, 1611, 1656, 1700, 1743, 1785, 1826, 1866, 1905, 1943, 1980, 2016, 2051, 2085, 2118, 2150, 2181, 2211, 2240, 2268, 2295, 2321, 2346, 2370, 2393, 2415, 2436, 2456, 2475, 2493, 2510, 2526, 2541, 2555, 2568, 2580, 2591, 2601, 2610, 2618, 2625, 2631, 2636, 2640, 2643, 2645]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596]
private theorem hMF_o7 : cFastB 101 101 48 407 101 101 = 2646 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2646 = 51 := by decide +kernel
private theorem hML_o7 : buildCMid 101 101 48 407 (nmin (306 + 1) 101) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 2646 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 306 101 101 48 = (678699, 120392118, 44363718) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 226 101 101 48 50 257 0 = 376481 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 226 101 101 48 50 207 376481 = 2762720 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 226 101 101 48 50 157 2762720 = 9291300 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 226 101 101 48 50 107 9291300 = 21811041 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 226 101 101 48 50 57 21811041 = 38526156 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 226 101 101 48 50 7 38526156 = 44466891 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 226 101 101 48 7 0 44466891 = 44485497 := by decide +kernel
private theorem hTR_o7 : triRankFastB 226 306 101 101 48 = 44485497 := by
  apply triRankFastB_of_chunk
  rw [show 306 + 1 = 50 + 257 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 257 = 50 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 207 = 50 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 157 = 50 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 107 = 50 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 57 = 50 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 480 0 0 = (610515, 6709736) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 452 610515 6709736 = (4324799, 57732648) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 424 4324799 57732648 = (13554828, 213379357) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 396 13554828 213379357 = (29462093, 547006879) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 368 29462093 547006879 = (45863989, 1124548509) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 340 45863989 1124548509 = (60554647, 1975011412) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 312 60554647 1975011412 = (73241457, 3049663440) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 284 73241457 3049663440 = (83854773, 4244511458) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 256 83854773 4244511458 = (92393625, 5443520164) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 228 92393625 5443520164 = (98858013, 6530519574) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 200 98858013 6530519574 = (103248562, 7389471523) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 172 103248562 7389471523 = (105662253, 7927053157) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 144 105662253 7927053157 = (106535188, 8145221411) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 116 106535188 8145221411 = (106622803, 8169491272) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 88 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 60 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 32 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 28 4 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 306 101 101 48 407 8 51 cML_o7 rIL_o7 2646 4 0 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 306 101 101 48 407 8 = (106622803, 8169491272) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 101 + 407 = 28 + 480 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 480 = 28 + 452 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 452 = 28 + 424 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 424 = 28 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 396 = 28 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 368 = 28 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 340 = 28 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 312 = 28 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 284 = 28 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 256 = 28 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 228 = 28 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 200 = 28 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 172 = 28 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 144 = 28 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 116 = 28 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 88 = 28 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 60 = 28 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 32 = 28 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  exact hPK_o7_18
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 2601 2800 1 ⟨226, 306, 101, 101, 48, 8, 163621⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1696, 1748, 1799, 1849, 1898, 1946, 1993, 2039, 2084, 2128, 2171, 2213, 2254, 2294, 2333, 2371, 2408, 2444, 2479, 2513, 2546, 2578, 2609, 2639, 2668, 2696, 2723, 2749, 2774, 2798, 2821, 2843, 2864, 2884, 2903, 2921, 2938, 2954, 2969, 2983, 2996, 3008, 3019, 3029, 3038, 3046, 3053, 3059, 3064, 3068, 3071, 3073]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027]
private theorem hMF_o8 : cFastB 109 109 52 448 109 109 = 3074 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3074 = 55 := by decide +kernel
private theorem hML_o8 : buildCMid 109 109 52 448 (nmin (339 + 1) 109) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 3074 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 339 109 109 52 = (877627, 171882710, 61986627) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 249 109 109 52 50 290 0 = 339270 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 249 109 109 52 50 240 339270 = 2670745 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 249 109 109 52 50 190 2670745 = 9284039 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 249 109 109 52 50 140 9284039 = 22369150 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 249 109 109 52 50 90 22369150 = 42836315 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 249 109 109 52 50 40 42836315 = 60652233 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 249 109 109 52 40 0 60652233 = 63174963 := by decide +kernel
private theorem hTR_o8 : triRankFastB 249 339 109 109 52 = 63174963 := by
  apply triRankFastB_of_chunk
  rw [show 339 + 1 = 50 + 290 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 290 = 50 + 240 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 240 = 50 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 190 = 50 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 140 = 50 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 90 = 50 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 529 0 0 = (676700, 8789776) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 501 676700 8789776 = (4815653, 73893391) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 473 4815653 73893391 = (15169091, 268951818) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 445 15169091 268951818 = (33875464, 683386351) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 417 33875464 683386351 = (55617863, 1403997570) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 389 55617863 1403997570 = (75503599, 2484312095) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 361 75503599 2484312095 = (93139864, 3898530147) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 333 93139864 3898530147 = (108376428, 5543650925) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 305 108376428 5543650925 = (121202976, 7286479271) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 277 121202976 7286479271 = (131619508, 8992054289) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 249 131619508 8992054289 = (139626024, 10525415083) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 221 139626024 10525415083 = (145222674, 11751635851) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 193 145222674 11751635851 = (148487847, 12556027977) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 165 148487847 12556027977 = (149853785, 12929917542) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 137 149853785 12929917542 = (150088803, 13000787667) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 109 150088803 13000787667 = (150088850, 13000803435) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 81 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 53 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 28 25 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 339 109 109 52 448 10 55 cML_o8 rIL_o8 3074 25 0 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 339 109 109 52 448 10 = (150088850, 13000803435) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 109 + 448 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 2601 2800 1 ⟨249, 339, 109, 109, 52, 10, 127689⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755]
private theorem hMF_o9 : cFastB 83 83 38 340 83 83 = 1794 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o9 : buildCMid 83 83 38 340 (nmin (257 + 1) 83) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 2 1794 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 257 83 83 38 = (388401, 57697133, 20815808) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 189 83 83 38 80 178 0 = 1076522 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 189 83 83 38 80 98 1076522 = 8857364 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 189 83 83 38 80 18 8857364 = 21066135 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 189 83 83 38 18 0 21066135 = 21267060 := by decide +kernel
private theorem hTR_o9 : triRankFastB 189 257 83 83 38 = 21267060 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 383 0 0 = (1412901, 8478531) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 343 1412901 8478531 = (9882435, 93074813) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 303 9882435 93074813 = (23904873, 381572979) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 263 23904873 381572979 = (35818723, 972717556) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 223 35818723 972717556 = (44923883, 1776048616) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 183 44923883 1776048616 = (51158643, 2571534876) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 143 51158643 2571534876 = (54536791, 3132147711) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 103 54536791 3132147711 = (55497251, 3326239382) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 63 55497251 3326239382 = (55519672, 3331549443) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 40 23 55519672 3331549443 = (55519672, 3331549443) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 257 83 83 38 340 2 42 cML_o9 rIL_o9 1794 23 0 55519672 3331549443 = (55519672, 3331549443) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 257 83 83 38 340 2 = (55519672, 3331549443) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 83 + 340 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 2601 2800 1 ⟨189, 257, 83, 83, 38, 2, 1167⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 120 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 64 20 20 9 = (6600, 242990, 84205) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 47 20 20 9 65 0 0 = 91561 := by decide +kernel
private theorem hTR_h0 : triRankFastB 47 64 20 20 9 = 91561 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 40 64 0 0 = (151055, 1246078) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 40 24 151055 1246078 = (226455, 3652479) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 24 0 226455 3652479 = (226472, 3653534) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 64 20 20 9 84 1 = (226472, 3653534) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 2601 2800 2 ⟨47, 64, 20, 20, 9, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987]
private theorem hMF_zI : cFastB 62 62 27 260 62 62 = 1008 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_zI : buildCMid 62 62 27 260 (nmin (198 + 1) 62) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 13 1008 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 282 0 0 = (996401, 16951212) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 242 996401 16951212 = (5894319, 134526223) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 202 5894319 134526223 = (10431683, 381879415) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 162 10431683 381879415 = (13357403, 656730215) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 122 13357403 656730215 = (14673487, 830644342) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 82 14673487 830644342 = (14811982, 853585419) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 42 14811982 853585419 = (14811982, 853585419) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 40 2 14811982 853585419 = (14811982, 853585419) := by decide +kernel
private theorem hPK_zI_8 : pluckerChunk 198 62 62 27 260 13 31 cML_zI rIL_zI 1008 2 0 14811982 853585419 = (14811982, 853585419) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 198 62 62 27 260 13 = (14811982, 853585419) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 62 + 260 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_7]
  exact hPK_zI_8
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_vI : cFastB 62 62 27 260 62 62 = 1008 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_vI : buildCMid 62 62 27 260 (nmin (198 + 1) 62) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 47 1008 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 198 62 62 27 = (169344, 19302612, 6747384) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 145 62 62 27 80 119 0 = 755882 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 145 62 62 27 80 39 755882 = 5914551 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 145 62 62 27 39 0 5914551 = 7124049 := by decide +kernel
private theorem hTR_vI : triRankFastB 145 198 62 62 27 = 7124049 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 282 0 0 = (794101, 40517020) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 242 794101 40517020 = (4522489, 259925668) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 202 4522489 259925668 = (7564129, 538075828) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 162 7564129 538075828 = (8993379, 724145890) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 122 8993379 724145890 = (9150676, 749996526) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 82 9150676 749996526 = (9150676, 749996526) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 42 9150676 749996526 = (9150676, 749996526) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 40 2 9150676 749996526 = (9150676, 749996526) := by decide +kernel
private theorem hPK_vI_8 : pluckerChunk 198 62 62 27 260 47 31 cML_vI rIL_vI 1008 2 0 9150676 749996526 = (9150676, 749996526) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 198 62 62 27 260 47 = (9150676, 749996526) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 62 + 260 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_7]
  exact hPK_vI_8

theorem win4_skewI :
    skewCheck win4.lo win4.hi 25000 win4.mI win4.skI = true := by
  change skewCheck 2601 2800 25000 13 ⟨145, 198, 62, 62, 27, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_zT : cFastB 37 37 14 160 37 37 = 360 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_zT : buildCMid 37 37 14 160 (nmin (123 + 1) 37) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 14 360 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 123 37 37 14 160 14 18 cML_zT rIL_zT 360 40 157 0 0 = (528145, 9680547) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 123 37 37 14 160 14 18 cML_zT rIL_zT 360 40 117 528145 9680547 = (1447114, 46335394) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 123 37 37 14 160 14 18 cML_zT rIL_zT 360 40 77 1447114 46335394 = (1791029, 72784805) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 123 37 37 14 160 14 18 cML_zT rIL_zT 360 40 37 1791029 72784805 = (1797974, 73538679) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 123 37 37 14 160 14 18 cML_zT rIL_zT 360 37 0 1797974 73538679 = (1797974, 73538679) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 123 37 37 14 160 14 = (1797974, 73538679) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 37 + 160 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  exact hPK_zT_4
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem hMF_vT : cFastB 37 37 14 160 37 37 = 360 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_vT : buildCMid 37 37 14 160 (nmin (123 + 1) 37) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 13 360 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 123 37 37 14 = (37980, 2675100, 885440) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 90 37 37 14 80 44 0 = 446330 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 90 37 37 14 44 0 446330 = 1002230 := by decide +kernel
private theorem hTR_vT : triRankFastB 90 123 37 37 14 = 1002230 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 123 37 37 14 160 13 18 cML_vT rIL_vT 360 40 157 0 0 = (533948, 9250642) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 123 37 37 14 160 13 18 cML_vT rIL_vT 360 40 117 533948 9250642 = (1469010, 45525340) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 123 37 37 14 160 13 18 cML_vT rIL_vT 360 40 77 1469010 45525340 = (1828795, 72855151) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 123 37 37 14 160 13 18 cML_vT rIL_vT 360 40 37 1828795 72855151 = (1838037, 73847614) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 123 37 37 14 160 13 18 cML_vT rIL_vT 360 37 0 1838037 73847614 = (1838037, 73847614) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 123 37 37 14 160 13 = (1838037, 73847614) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 37 + 160 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  exact hPK_vT_4

theorem win4_skewT :
    skewCheck win4.lo win4.hi 25000 win4.mT win4.skT = true := by
  change skewCheck 2601 2800 25000 14 ⟨90, 123, 37, 37, 14, 13, 125⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 659, 681, 702, 722, 741, 759, 776, 792, 807, 821, 834, 846, 857, 867, 876, 884, 891, 897, 902, 906, 909, 911]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894]
private theorem hMF_zU : cFastB 60 60 23 259 60 60 = 912 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 912 = 30 := by decide +kernel
private theorem hML_zU : buildCMid 60 60 23 259 (nmin (199 + 1) 60) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 23 912 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 40 279 0 0 = (942851, 25470821) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 40 239 942851 25470821 = (5223545, 178491464) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 40 199 5223545 178491464 = (8855745, 431179904) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 40 159 8855745 431179904 = (11028745, 668012344) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 40 119 11028745 668012344 = (11763281, 775511002) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 40 79 11763281 775511002 = (11776116, 777842101) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 40 39 11776116 777842101 = (11776116, 777842101) := by decide +kernel
private theorem hPK_zU_7 : pluckerChunk 199 60 60 23 259 23 30 cML_zU rIL_zU 912 39 0 11776116 777842101 = (11776116, 777842101) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 199 60 60 23 259 23 = (11776116, 777842101) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 60 + 259 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_6]
  exact hPK_zU_7
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 659, 681, 702, 722, 741, 759, 776, 792, 807, 821, 834, 846, 857, 867, 876, 884, 891, 897, 902, 906, 909, 911]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_vU : cFastB 60 60 23 259 60 60 = 912 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 912 = 30 := by decide +kernel
private theorem hML_vU : buildCMid 60 60 23 259 (nmin (199 + 1) 60) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 34 912 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 199 60 60 23 = (155040, 17675396, 5889792) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 146 60 60 23 80 120 0 = 664812 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 146 60 60 23 80 40 664812 = 5382497 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 146 60 60 23 40 0 5382497 = 6631986 := by decide +kernel
private theorem hTR_vU : triRankFastB 146 199 60 60 23 = 6631986 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 40 279 0 0 = (877401, 33356853) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 40 239 877401 33356853 = (4807119, 217590202) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 40 199 4807119 217590202 = (8026159, 477743762) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 40 159 8026159 477743762 = (9785999, 688988521) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 40 119 9785999 688988521 = (10180428, 750374442) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 40 79 10180428 750374442 = (10180428, 750374442) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 40 39 10180428 750374442 = (10180428, 750374442) := by decide +kernel
private theorem hPK_vU_7 : pluckerChunk 199 60 60 23 259 34 30 cML_vU rIL_vU 912 39 0 10180428 750374442 = (10180428, 750374442) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 199 60 60 23 259 34 = (10180428, 750374442) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 60 + 259 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_6]
  exact hPK_vU_7

theorem win4_skewU :
    skewCheck win4.lo win4.hi 25000 win4.mU win4.skU = true := by
  change skewCheck 2601 2800 25000 23 ⟨146, 199, 60, 60, 23, 34, 174⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
