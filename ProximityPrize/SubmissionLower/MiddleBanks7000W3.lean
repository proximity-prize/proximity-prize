import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314]
private theorem hMF_o4 : cFastB 71 71 33 291 71 71 = 1326 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 33 291 (nmin (220 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1326 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 220 71 71 33 = (245973, 31275257, 11280911) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 162 71 71 33 80 141 0 = 944384 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 162 71 71 33 80 61 944384 = 7543071 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 162 71 71 33 61 0 7543071 = 11575725 := by decide +kernel
private theorem hTR_o4 : triRankFastB 162 220 71 71 33 = 11575725 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 322 0 0 = (1186801, 8314850) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 282 1186801 8314850 = (7932440, 85182904) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 242 7932440 85182904 = (16207576, 325422399) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 202 16207576 325422399 = (22543174, 735448086) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 162 22543174 735448086 = (26758414, 1173866626) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 122 26758414 1173866626 = (28863559, 1472980844) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 82 28863559 1472980844 = (29286799, 1547724199) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 42 29286799 1547724199 = (29287015, 1547770558) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 40 2 29287015 1547770558 = (29287015, 1547770558) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 220 71 71 33 291 3 36 cML_o4 rIL_o4 1326 2 0 29287015 1547770558 = (29287015, 1547770558) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 220 71 71 33 291 3 = (29287015, 1547770558) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 2041 2600 1 ⟨162, 220, 71, 71, 33, 3, 109002⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 41 364 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 364 (nmin (276 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 276 88 88 41 = (469728, 74814936, 26738915) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 203 88 88 41 80 197 0 = 1099573 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 203 88 88 41 80 117 1099573 = 9240233 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 203 88 88 41 80 37 9240233 = 26074978 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 203 88 88 41 37 0 26074978 = 27683442 := by decide +kernel
private theorem hTR_o6 : triRankFastB 203 276 88 88 41 = 27683442 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 412 0 0 = (1502151, 15020220) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 372 1502151 15020220 = (10559591, 141604210) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 332 10559591 141604210 = (27143380, 537960776) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 292 27143380 537960776 = (41543198, 1311307259) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 252 41543198 1311307259 = (52781318, 2350596659) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 212 52781318 2350596659 = (60793838, 3408346859) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 172 60793838 3408346859 = (65581378, 4226630083) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 132 65581378 4226630083 = (67383708, 4601805597) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 92 67383708 4601805597 = (67540781, 4639888599) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 52 67540781 4639888599 = (67540781, 4639888599) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 40 12 67540781 4639888599 = (67540781, 4639888599) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 276 88 88 41 364 6 44 cML_o6 rIL_o6 2016 12 0 67540781 4639888599 = (67540781, 4639888599) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 276 88 88 41 364 6 = (67540781, 4639888599) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 364 = 40 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 412 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 2041 2600 1 ⟨203, 276, 88, 88, 41, 6, 8182⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917]
private theorem hMF_o7 : cFastB 86 86 40 354 86 86 = 1927 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 86 86 40 354 (nmin (268 + 1) 86) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 6 1927 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 268 86 86 40 = (435502, 67408387, 24217798) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 197 86 86 40 80 189 0 = 1091544 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 197 86 86 40 80 109 1091544 = 9098043 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 197 86 86 40 80 29 9098043 = 24071710 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 197 86 86 40 29 0 24071710 = 24862830 := by decide +kernel
private theorem hTR_o7 : triRankFastB 197 268 86 86 40 = 24862830 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 80 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 189 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 400 0 0 = (1454551, 14545508) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 360 1454551 14545508 = (10198791, 136805898) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 320 10198791 136805898 = (25557734, 516978967) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 280 25557734 516978967 = (38623824, 1244595890) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 240 38623824 1244595890 = (48650044, 2194065550) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 200 48650044 2194065550 = (55593064, 3125501610) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 160 55593064 3125501610 = (59458730, 3793389518) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 120 59458730 3793389518 = (60643960, 4041603952) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 80 60643960 4041603952 = (60686590, 4052009675) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 40 60686590 4052009675 = (60686590, 4052009675) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 268 86 86 40 354 6 43 cML_o7 rIL_o7 1927 40 0 60686590 4052009675 = (60686590, 4052009675) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 268 86 86 40 354 6 = (60686590, 4052009675) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 86 + 354 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 2041 2600 1 ⟨197, 268, 86, 86, 40, 6, 53258⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1794, 1846, 1898, 1950, 2002, 2054, 2105, 2155, 2204, 2252, 2299, 2345, 2390, 2434, 2477, 2519, 2560, 2600, 2639, 2677, 2714, 2750, 2785, 2819, 2852, 2884, 2915, 2945, 2974, 3002, 3029, 3055, 3080, 3104, 3127, 3149, 3170, 3190, 3209, 3227, 3244, 3260, 3275, 3289, 3302, 3314, 3325, 3335, 3344, 3352, 3359, 3365, 3370, 3374, 3377]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522, 2575, 2628, 2682, 2736, 2791, 2846, 2902, 2958, 3015, 3072, 3130, 3188, 3247, 3306, 3366]
private theorem hMF_o8 : cFastB 115 114 51 471 114 115 = 3379 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3379 = 58 := by decide +kernel
private theorem hML_o8 : buildCMid 115 114 51 471 (nmin (356 + 1) 114) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 3379 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 356 115 114 51 = (1012068, 208262549, 75026708) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 262 115 114 51 50 307 0 = 377146 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 262 115 114 51 50 257 377146 = 2849761 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 262 115 114 51 50 207 2849761 = 9814396 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 262 115 114 51 50 157 9814396 = 23612885 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 262 115 114 51 50 107 23612885 = 45643913 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 262 115 114 51 50 57 45643913 = 69650748 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 262 115 114 51 50 7 69650748 = 76773853 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 262 115 114 51 7 0 76773853 = 76795483 := by decide +kernel
private theorem hTR_o8 : triRankFastB 262 356 115 114 51 = 76795483 := by
  apply triRankFastB_of_chunk
  rw [show 356 + 1 = 50 + 307 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 307 = 50 + 257 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 257 = 50 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 207 = 50 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 157 = 50 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 107 = 50 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 57 = 50 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 558 0 0 = (708725, 10622876) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 530 708725 10622876 = (5053163, 87634142) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 502 5053163 87634142 = (15950186, 314624515) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 474 15950186 314624515 = (35732061, 791405877) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 446 35732061 791405877 = (60928681, 1617990885) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 418 60928681 1617990885 = (84245834, 2855716079) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 390 84245834 2855716079 = (105153671, 4491779664) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 362 105153671 4491779664 = (123438021, 6427692706) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 334 123438021 6427692706 = (139073235, 8519892228) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 306 139073235 8519892228 = (152059313, 10620026614) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 278 152059313 10620026614 = (162396255, 12579744248) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 250 162396255 12579744248 = (170084061, 14250693514) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 222 170084061 14250693514 = (175132605, 15487070656) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 194 175132605 15487070656 = (177777996, 16207512905) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 166 177777996 16207512905 = (178660759, 16472714771) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 138 178660759 16472714771 = (178728944, 16495125088) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 110 178728944 16495125088 = (178728944, 16495125088) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 82 178728944 16495125088 = (178728944, 16495125088) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 54 178728944 16495125088 = (178728944, 16495125088) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 28 26 178728944 16495125088 = (178728944, 16495125088) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 356 115 114 51 471 12 58 cML_o8 rIL_o8 3379 26 0 178728944 16495125088 = (178728944, 16495125088) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 356 115 114 51 471 12 = (178728944, 16495125088) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 115 + 471 = 28 + 558 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 558 = 28 + 530 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 530 = 28 + 502 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 502 = 28 + 474 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 474 = 28 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 446 = 28 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 418 = 28 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 390 = 28 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 362 = 28 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 334 = 28 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 306 = 28 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 278 = 28 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 250 = 28 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 222 = 28 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 194 = 28 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 166 = 28 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 138 = 28 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 110 = 28 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 82 = 28 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 54 = 28 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 2041 2600 1 ⟨262, 356, 115, 114, 51, 12, 188542⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1793, 1843, 1892, 1940, 1987, 2033, 2078, 2122, 2165, 2207, 2248, 2288, 2327, 2365, 2402, 2438, 2473, 2507, 2540, 2572, 2603, 2633, 2662, 2690, 2717, 2743, 2768, 2792, 2815, 2837, 2858, 2878, 2897, 2915, 2932, 2948, 2963, 2977, 2990, 3002, 3013, 3023, 3032, 3040, 3047, 3053, 3058, 3062, 3065]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050]
private theorem hMF_o9 : cFastB 109 108 51 443 108 109 = 3067 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3067 = 55 := by decide +kernel
private theorem hML_o9 : buildCMid 109 108 51 443 (nmin (334 + 1) 108) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 4 3067 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 334 109 108 51 = (860348, 166326047, 60669506) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 246 109 108 51 50 285 0 = 377141 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 246 109 108 51 50 235 377141 = 2828033 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 246 109 108 51 50 185 2828033 = 9644691 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 246 109 108 51 50 135 9644691 = 22992630 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 246 109 108 51 50 85 22992630 = 43524843 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 246 109 108 51 50 35 43524843 = 59544806 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 246 109 108 51 35 0 59544806 = 61258091 := by decide +kernel
private theorem hTR_o9 : triRankFastB 246 334 109 108 51 = 61258091 := by
  apply triRankFastB_of_chunk
  rw [show 334 + 1 = 50 + 285 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 285 = 50 + 235 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 235 = 50 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 185 = 50 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 135 = 50 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 85 = 50 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 524 0 0 = (678835, 4744476) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 496 678835 4744476 = (4831487, 45146764) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 468 4831487 45146764 = (15221164, 178542989) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 440 15221164 178542989 = (33988305, 481551177) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 412 33988305 481551177 = (55932150, 1036893739) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 384 55932150 1036893739 = (76313597, 1914856429) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 356 76313597 1914856429 = (94623741, 3137750401) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 328 94623741 3137750401 = (110583974, 4637200464) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 300 110583974 4637200464 = (124140216, 6288534414) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 272 124140216 6288534414 = (135291930, 7957178300) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 244 135291930 7957178300 = (144039116, 9508478554) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 216 144039116 9508478554 = (150381855, 10807799509) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 188 150381855 10807799509 = (154371960, 11733304232) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 160 154371960 11733304232 = (156321901, 12238168197) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 132 156321901 12238168197 = (156857310, 12391616835) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 104 156857310 12391616835 = (156874071, 12396897885) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 76 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 48 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 28 20 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 334 109 108 51 443 4 55 cML_o9 rIL_o9 3067 20 0 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 334 109 108 51 443 4 = (156874071, 12396897885) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 109 + 443 = 28 + 524 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 524 = 28 + 496 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 496 = 28 + 468 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 468 = 28 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 440 = 28 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 412 = 28 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 384 = 28 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 356 = 28 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 328 = 28 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 300 = 28 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 272 = 28 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 244 = 28 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 216 = 28 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 188 = 28 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 160 = 28 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 132 = 28 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 104 = 28 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 76 = 28 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 48 = 28 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  exact hPK_o9_19
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 2041 2600 1 ⟨246, 334, 109, 108, 51, 4, 939⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem hMF_h0 : cFastB 24 24 11 100 24 24 = 168 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 24 24 11 100 (nmin (76 + 1) 24) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 168 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 76 24 24 11 = (10920, 478114, 167778) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 56 24 24 11 77 0 0 = 180428 := by decide +kernel
private theorem hTR_h0 : triRankFastB 56 76 24 24 11 = 180428 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 76 24 24 11 100 1 12 cML_h0 rIL_h0 168 40 84 0 0 = (239521, 1675169) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 76 24 24 11 100 1 12 cML_h0 rIL_h0 168 40 44 239521 1675169 = (439235, 7807394) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 76 24 24 11 100 1 12 cML_h0 rIL_h0 168 40 4 439235 7807394 = (450014, 8451537) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 76 24 24 11 100 1 12 cML_h0 rIL_h0 168 4 0 450014 8451537 = (450014, 8451537) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 76 24 24 11 100 1 = (450014, 8451537) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 24 + 100 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 2041 2600 2 ⟨56, 76, 24, 24, 11, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922]
private theorem hMF_zI : cFastB 60 60 25 253 60 60 = 936 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 936 = 30 := by decide +kernel
private theorem hML_zI : buildCMid 60 60 25 253 (nmin (193 + 1) 60) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 12 936 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 40 273 0 0 = (972601, 15574655) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 40 233 972601 15574655 = (5532834, 123508668) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 40 193 5532834 123508668 = (9568679, 346246018) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 40 153 9568679 346246018 = (12107519, 586328058) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 40 113 12107519 586328058 = (13156834, 725212686) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 40 73 13156834 725212686 = (13232370, 737709190) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 40 33 13232370 737709190 = (13232370, 737709190) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 193 60 60 25 253 12 30 cML_zI rIL_zI 936 33 0 13232370 737709190 = (13232370, 737709190) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 193 60 60 25 253 12 = (13232370, 737709190) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 60 + 253 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  exact hPK_zI_7
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_vI : cFastB 60 60 25 253 60 60 = 936 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 936 = 30 := by decide +kernel
private theorem hML_vI : buildCMid 60 60 25 253 (nmin (193 + 1) 60) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 46 936 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 193 60 60 25 = (153504, 17038866, 5890560) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 142 60 60 25 80 114 0 = 737091 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 142 60 60 25 80 34 737091 = 5550399 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 142 60 60 25 34 0 5550399 = 6374274 := by decide +kernel
private theorem hTR_vI : triRankFastB 142 193 60 60 25 = 6374274 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 40 273 0 0 = (770301, 38533563) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 40 233 770301 38533563 = (4204536, 239962631) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 40 193 4204536 239962631 = (6845856, 483581351) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 40 153 6845856 483581351 = (7991361, 633237142) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 40 113 7991361 633237142 = (8074059, 646844582) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 40 73 8074059 646844582 = (8074059, 646844582) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 40 33 8074059 646844582 = (8074059, 646844582) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 193 60 60 25 253 46 30 cML_vI rIL_vI 936 33 0 8074059 646844582 = (8074059, 646844582) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 193 60 60 25 253 46 = (8074059, 646844582) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 60 + 253 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  exact hPK_vI_7

theorem win3_skewI :
    skewCheck win3.lo win3.hi 25000 win3.mI win3.skI = true := by
  change skewCheck 2041 2600 25000 12 ⟨142, 193, 60, 60, 25, 46, 140⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454]
private theorem hMF_zT : cFastB 42 42 19 180 42 42 = 480 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 480 = 21 := by decide +kernel
private theorem hML_zT : buildCMid 42 42 19 180 (nmin (138 + 1) 42) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 19 480 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 138 42 42 19 180 19 21 cML_zT rIL_zT 480 40 182 0 0 = (603701, 13908144) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 138 42 42 19 180 19 21 cML_zT rIL_zT 480 40 142 603701 13908144 = (2055605, 73054546) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 138 42 42 19 180 19 21 cML_zT rIL_zT 480 40 102 2055605 73054546 = (2745525, 127539490) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 138 42 42 19 180 19 21 cML_zT rIL_zT 480 40 62 2745525 127539490 = (2815216, 135268590) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 138 42 42 19 180 19 21 cML_zT rIL_zT 480 40 22 2815216 135268590 = (2815216, 135268590) := by decide +kernel
private theorem hPK_zT_5 : pluckerChunk 138 42 42 19 180 19 21 cML_zT rIL_zT 480 22 0 2815216 135268590 = (2815216, 135268590) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 138 42 42 19 180 19 = (2815216, 135268590) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 42 + 180 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_4]
  exact hPK_zT_5
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem hMF_vT : cFastB 42 42 19 180 42 42 = 480 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 480 = 21 := by decide +kernel
private theorem hML_vT : buildCMid 42 42 19 180 (nmin (138 + 1) 42) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 15 480 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 138 42 42 19 = (56640, 4483400, 1531620) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 101 42 42 19 80 59 0 = 529959 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 101 42 42 19 59 0 529959 = 1671199 := by decide +kernel
private theorem hTR_vT : triRankFastB 101 138 42 42 19 = 1671199 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 138 42 42 19 180 15 21 cML_vT rIL_vT 480 40 182 0 0 = (627501, 11944896) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 138 42 42 19 180 15 21 cML_vT rIL_vT 480 40 142 627501 11944896 = (2161426, 67971995) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 138 42 42 19 180 15 21 cML_vT rIL_vT 480 40 102 2161426 67971995 = (2934466, 125893115) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 138 42 42 19 180 15 21 cML_vT rIL_vT 480 40 62 2934466 125893115 = (3042746, 137521114) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 138 42 42 19 180 15 21 cML_vT rIL_vT 480 40 22 3042746 137521114 = (3042746, 137521114) := by decide +kernel
private theorem hPK_vT_5 : pluckerChunk 138 42 42 19 180 15 21 cML_vT rIL_vT 480 22 0 3042746 137521114 = (3042746, 137521114) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 138 42 42 19 180 15 = (3042746, 137521114) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 42 + 180 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_4]
  exact hPK_vT_5

theorem win3_skewT :
    skewCheck win3.lo win3.hi 25000 win3.mT win3.skT = true := by
  change skewCheck 2041 2600 25000 19 ⟨101, 138, 42, 42, 19, 15, 143⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_zU : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_zU : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 14 390 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 130 39 39 14 169 14 19 cML_zU rIL_zU 390 40 168 0 0 = (573015, 10435271) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 130 39 39 14 169 14 19 cML_zU rIL_zU 390 40 128 573015 10435271 = (1688090, 53320285) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 130 39 39 14 169 14 19 cML_zU rIL_zU 390 40 88 1688090 53320285 = (2179386, 90877683) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 130 39 39 14 169 14 19 cML_zU rIL_zU 390 40 48 2179386 90877683 = (2211416, 94334951) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 130 39 39 14 169 14 19 cML_zU rIL_zU 390 40 8 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 130 39 39 14 169 14 19 cML_zU rIL_zU 390 8 0 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 130 39 39 14 169 14 = (2211416, 94334951) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  exact hPK_zU_5
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377]
private theorem hMF_vU : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_vU : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 13 390 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 130 39 39 14 = (43485, 3235895, 1060695) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 95 39 39 14 80 51 0 = 454885 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 95 39 39 14 51 0 454885 = 1209665 := by decide +kernel
private theorem hTR_vU : triRankFastB 95 130 39 39 14 = 1209665 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  exact hTR_vU_1
private theorem hPK_vU_0 : pluckerChunk 130 39 39 14 169 13 19 cML_vU rIL_vU 390 40 168 0 0 = (578840, 9962121) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 130 39 39 14 169 13 19 cML_vU rIL_vU 390 40 128 578840 9962121 = (1711534, 52268564) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 130 39 39 14 169 13 19 cML_vU rIL_vU 390 40 88 1711534 52268564 = (2220619, 90656507) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 130 39 39 14 169 13 19 cML_vU rIL_vU 390 40 48 2220619 90656507 = (2258327, 94688292) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 130 39 39 14 169 13 19 cML_vU rIL_vU 390 40 8 2258327 94688292 = (2258327, 94688292) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 130 39 39 14 169 13 19 cML_vU rIL_vU 390 8 0 2258327 94688292 = (2258327, 94688292) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 130 39 39 14 169 13 = (2258327, 94688292) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  exact hPK_vU_5

theorem win3_skewU :
    skewCheck win3.lo win3.hi 25000 win3.mU win3.skU = true := by
  change skewCheck 2041 2600 25000 14 ⟨95, 130, 39, 39, 14, 13, 139⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
