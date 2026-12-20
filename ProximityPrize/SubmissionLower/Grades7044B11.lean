import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m213_290_93_93_44_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_m213_290_93_93_44_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241]
private theorem hMF_m213_290_93_93_44_6 : cFastB 93 93 44 383 93 93 = 2250 := by decide +kernel
private theorem hsB_m213_290_93_93_44_6 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem hML_m213_290_93_93_44_6 : buildCMid 93 93 44 383 (nmin (290 + 1) 93) 0 = cML_m213_290_93_93_44_6 := by decide +kernel
private theorem hRL_m213_290_93_93_44_6 : buildRInf 6 2250 200 1 = rIL_m213_290_93_93_44_6 := by decide +kernel
theorem hTS_m213_290_93_93_44_6 : triStatsFast 290 93 93 44 = (550125, 92134500, 33123990) := by decide +kernel
private theorem hTR_m213_290_93_93_44_6_0 : triRankChunk 213 93 93 44 50 241 0 = 283919 := by decide +kernel
private theorem hTR_m213_290_93_93_44_6_1 : triRankChunk 213 93 93 44 50 191 283919 = 2304530 := by decide +kernel
private theorem hTR_m213_290_93_93_44_6_2 : triRankChunk 213 93 93 44 50 141 2304530 = 8021786 := by decide +kernel
private theorem hTR_m213_290_93_93_44_6_3 : triRankChunk 213 93 93 44 50 91 8021786 = 18993563 := by decide +kernel
private theorem hTR_m213_290_93_93_44_6_4 : triRankChunk 213 93 93 44 50 41 18993563 = 31652772 := by decide +kernel
private theorem hTR_m213_290_93_93_44_6_5 : triRankChunk 213 93 93 44 41 0 31652772 = 33911175 := by decide +kernel
theorem hTR_m213_290_93_93_44_6 : triRankFastB 213 290 93 93 44 = 33911175 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 50 + 241 by decide, triRankChunk_add, Nat.zero_add, hTR_m213_290_93_93_44_6_0]
  rw [show 241 = 50 + 191 by decide, triRankChunk_add, Nat.zero_add, hTR_m213_290_93_93_44_6_1]
  rw [show 191 = 50 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_m213_290_93_93_44_6_2]
  rw [show 141 = 50 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_m213_290_93_93_44_6_3]
  rw [show 91 = 50 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_m213_290_93_93_44_6_4]
  exact hTR_m213_290_93_93_44_6_5
private theorem hPK_m213_290_93_93_44_6_0 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 436 0 0 = (1585451, 15850966) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_1 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 396 1585451 15850966 = (11190991, 150001256) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_2 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 356 11190991 150001256 = (30405666, 575037639) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_3 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 316 30405666 575037639 = (47954798, 1433967114) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_4 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 276 47954798 1433967114 = (62050408, 2657628524) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_5 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 236 62050408 2657628524 = (72546408, 3984718224) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_6 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 196 72546408 3984718224 = (79442408, 5127287924) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_7 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 156 79442408 5127287924 = (82811919, 5813843390) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_8 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 116 82811919 5813843390 = (83547909, 5990314806) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_9 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 76 83547909 5990314806 = (83550803, 5991120137) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_10 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 40 36 83550803 5991120137 = (83550803, 5991120137) := by decide +kernel
private theorem hPK_m213_290_93_93_44_6_11 : pluckerChunk 290 93 93 44 383 6 47 cML_m213_290_93_93_44_6 rIL_m213_290_93_93_44_6 2250 36 0 83550803 5991120137 = (83550803, 5991120137) := by decide +kernel
theorem hPK_m213_290_93_93_44_6 : pluckerUGFast 290 93 93 44 383 6 = (83550803, 5991120137) := by
  apply pluckerUGFast_of_chunk hMF_m213_290_93_93_44_6 hsB_m213_290_93_93_44_6 hML_m213_290_93_93_44_6 hRL_m213_290_93_93_44_6
  rw [show 93 + 383 = 40 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_0]
  rw [show 436 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_1]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_2]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_3]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_4]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_5]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_6]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_7]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_8]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_9]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m213_290_93_93_44_6_10]
  exact hPK_m213_290_93_93_44_6_11

private def cML_m190_259_83_83_39_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797, 1799]
private def rIL_m190_259_83_83_39_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761]
private theorem hMF_m190_259_83_83_39_1 : cFastB 83 83 39 342 83 83 = 1800 := by decide +kernel
private theorem hsB_m190_259_83_83_39_1 : Nat.sqrt 1800 = 42 := by decide +kernel
private theorem hML_m190_259_83_83_39_1 : buildCMid 83 83 39 342 (nmin (259 + 1) 83) 0 = cML_m190_259_83_83_39_1 := by decide +kernel
private theorem hRL_m190_259_83_83_39_1 : buildRInf 1 1800 200 1 = rIL_m190_259_83_83_39_1 := by decide +kernel
theorem hTS_m190_259_83_83_39_1 : triStatsFast 259 83 83 39 = (393300, 58821600, 21118640) := by decide +kernel
private theorem hTR_m190_259_83_83_39_1_0 : triRankChunk 190 83 83 39 80 180 0 = 1040190 := by decide +kernel
private theorem hTR_m190_259_83_83_39_1_1 : triRankChunk 190 83 83 39 80 100 1040190 = 8723620 := by decide +kernel
private theorem hTR_m190_259_83_83_39_1_2 : triRankChunk 190 83 83 39 80 20 8723620 = 21334365 := by decide +kernel
private theorem hTR_m190_259_83_83_39_1_3 : triRankChunk 190 83 83 39 20 0 21334365 = 21605020 := by decide +kernel
theorem hTR_m190_259_83_83_39_1 : triRankFastB 190 259 83 83 39 = 21605020 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_m190_259_83_83_39_1_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_m190_259_83_83_39_1_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_m190_259_83_83_39_1_2]
  exact hTR_m190_259_83_83_39_1_3
private theorem hPK_m190_259_83_83_39_1_0 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 385 0 0 = (1430751, 7154397) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_1 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 345 1430751 7154397 = (10018391, 84314787) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_2 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 305 10018391 84314787 = (24339266, 357635624) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_3 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 265 24339266 357635624 = (36623271, 935863751) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_4 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 225 36623271 935863751 = (46106426, 1745903583) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_5 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 185 46106426 1745903583 = (52709586, 2570115663) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_6 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 145 52709586 2570115663 = (56440072, 3179467774) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_7 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 105 56440072 3179467774 = (57641582, 3419505749) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_8 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 65 57641582 3419505749 = (57694187, 3431804236) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_9 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 40 25 57694187 3431804236 = (57694187, 3431804236) := by decide +kernel
private theorem hPK_m190_259_83_83_39_1_10 : pluckerChunk 259 83 83 39 342 1 42 cML_m190_259_83_83_39_1 rIL_m190_259_83_83_39_1 1800 25 0 57694187 3431804236 = (57694187, 3431804236) := by decide +kernel
theorem hPK_m190_259_83_83_39_1 : pluckerUGFast 259 83 83 39 342 1 = (57694187, 3431804236) := by
  apply pluckerUGFast_of_chunk hMF_m190_259_83_83_39_1 hsB_m190_259_83_83_39_1 hML_m190_259_83_83_39_1 hRL_m190_259_83_83_39_1
  rw [show 83 + 342 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_0]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_1]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_2]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_3]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_4]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_5]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_6]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_7]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_8]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m190_259_83_83_39_1_9]
  exact hPK_m190_259_83_83_39_1_10

private def cML_m170_231_74_74_37_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 778, 814, 849, 883, 916, 948, 979, 1009, 1038, 1066, 1093, 1119, 1144, 1168, 1191, 1213, 1234, 1254, 1273, 1291, 1308, 1324, 1339, 1353, 1366, 1378, 1389, 1399, 1408, 1416, 1423, 1429, 1434, 1438, 1441, 1443]
private def rIL_m170_231_74_74_37_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1140, 1197, 1255, 1313, 1372, 1431]
private theorem hMF_m170_231_74_74_37_37 : cFastB 74 74 37 305 74 74 = 1444 := by decide +kernel
private theorem hsB_m170_231_74_74_37_37 : Nat.sqrt 1444 = 38 := by decide +kernel
private theorem hML_m170_231_74_74_37_37 : buildCMid 74 74 37 305 (nmin (231 + 1) 74) 0 = cML_m170_231_74_74_37_37 := by decide +kernel
private theorem hRL_m170_231_74_74_37_37 : buildRInf 37 1444 200 1 = rIL_m170_231_74_74_37_37 := by decide +kernel
theorem hTS_m170_231_74_74_37_37 : triStatsFast 231 74 74 37 = (281580, 37558079, 13498303) := by decide +kernel
private theorem hTR_m170_231_74_74_37_37_0 : triRankChunk 170 74 74 37 80 152 0 = 964983 := by decide +kernel
private theorem hTR_m170_231_74_74_37_37_1 : triRankChunk 170 74 74 37 80 72 964983 = 7872063 := by decide +kernel
private theorem hTR_m170_231_74_74_37_37_2 : triRankChunk 170 74 74 37 72 0 7872063 = 13908735 := by decide +kernel
theorem hTR_m170_231_74_74_37_37 : triRankFastB 170 231 74 74 37 = 13908735 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_m170_231_74_74_37_37_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_m170_231_74_74_37_37_1]
  exact hTR_m170_231_74_74_37_37_2
private theorem hPK_m170_231_74_74_37_37_0 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 339 0 0 = (1049951, 43058937) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_1 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 299 1049951 43058937 = (7036865, 315601239) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_2 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 259 7036865 315601239 = (14157641, 822409986) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_3 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 219 14157641 822409986 = (18967921, 1355938986) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_4 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 179 18967921 1355938986 = (21467882, 1731354130) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_5 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 139 21467882 1731354130 = (21936865, 1818698053) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_6 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 99 21936865 1818698053 = (21936865, 1818698053) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_7 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 59 21936865 1818698053 = (21936865, 1818698053) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_8 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 40 19 21936865 1818698053 = (21936865, 1818698053) := by decide +kernel
private theorem hPK_m170_231_74_74_37_37_9 : pluckerChunk 231 74 74 37 305 37 38 cML_m170_231_74_74_37_37 rIL_m170_231_74_74_37_37 1444 19 0 21936865 1818698053 = (21936865, 1818698053) := by decide +kernel
theorem hPK_m170_231_74_74_37_37 : pluckerUGFast 231 74 74 37 305 37 = (21936865, 1818698053) := by
  apply pluckerUGFast_of_chunk hMF_m170_231_74_74_37_37 hsB_m170_231_74_74_37_37 hML_m170_231_74_74_37_37 hRL_m170_231_74_74_37_37
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_37_8]
  exact hPK_m170_231_74_74_37_37_9

private def cML_m168_228_73_73_34_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_m168_228_73_73_34_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_m168_228_73_73_34_5 : cFastB 73 73 34 301 73 73 = 1400 := by decide +kernel
private theorem hsB_m168_228_73_73_34_5 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_m168_228_73_73_34_5 : buildCMid 73 73 34 301 (nmin (228 + 1) 73) 0 = cML_m168_228_73_73_34_5 := by decide +kernel
private theorem hRL_m168_228_73_73_34_5 : buildRInf 5 1400 200 1 = rIL_m168_228_73_73_34_5 := by decide +kernel
theorem hTS_m168_228_73_73_34_5 : triStatsFast 228 73 73 34 = (269500, 35476700, 12714450) := by decide +kernel
private theorem hTR_m168_228_73_73_34_5_0 : triRankChunk 168 73 73 34 80 149 0 = 955110 := by decide +kernel
private theorem hTR_m168_228_73_73_34_5_1 : triRankChunk 168 73 73 34 80 69 955110 = 7746790 := by decide +kernel
private theorem hTR_m168_228_73_73_34_5_2 : triRankChunk 168 73 73 34 69 0 7746790 = 13180055 := by decide +kernel
theorem hTR_m168_228_73_73_34_5 : triRankFastB 168 228 73 73 34 = 13180055 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_5_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_5_1]
  exact hTR_m168_228_73_73_34_5_2
private theorem hPK_m168_228_73_73_34_5_0 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 334 0 0 = (1222501, 11008786) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_1 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 294 1222501 11008786 = (8290861, 104875520) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_2 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 254 8290861 104875520 = (17303434, 385428696) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_3 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 214 17303434 385428696 = (24247837, 852582397) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_4 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 174 24247837 852582397 = (28953157, 1354460037) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_5 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 134 28953157 1354460037 = (31422982, 1712717114) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_6 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 94 31422982 1712717114 = (32010722, 1818745603) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_7 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 54 32010722 1818745603 = (32013870, 1819426095) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_8 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 40 14 32013870 1819426095 = (32013870, 1819426095) := by decide +kernel
private theorem hPK_m168_228_73_73_34_5_9 : pluckerChunk 228 73 73 34 301 5 37 cML_m168_228_73_73_34_5 rIL_m168_228_73_73_34_5 1400 14 0 32013870 1819426095 = (32013870, 1819426095) := by decide +kernel
theorem hPK_m168_228_73_73_34_5 : pluckerUGFast 228 73 73 34 301 5 = (32013870, 1819426095) := by
  apply pluckerUGFast_of_chunk hMF_m168_228_73_73_34_5 hsB_m168_228_73_73_34_5 hML_m168_228_73_73_34_5 hRL_m168_228_73_73_34_5
  rw [show 73 + 301 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_5_8]
  exact hPK_m168_228_73_73_34_5_9

private def cML_m163_222_70_70_32_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_m163_222_70_70_32_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266]
private theorem hMF_m163_222_70_70_32_22 : cFastB 70 70 32 292 70 70 = 1287 := by decide +kernel
private theorem hsB_m163_222_70_70_32_22 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_m163_222_70_70_32_22 : buildCMid 70 70 32 292 (nmin (222 + 1) 70) 0 = cML_m163_222_70_70_32_22 := by decide +kernel
private theorem hRL_m163_222_70_70_32_22 : buildRInf 22 1287 200 1 = rIL_m163_222_70_70_32_22 := by decide +kernel
theorem hTS_m163_222_70_70_32_22 : triStatsFast 222 70 70 32 = (241956, 30951492, 10935056) := by decide +kernel
private theorem hTR_m163_222_70_70_32_22_0 : triRankChunk 163 70 70 32 80 143 0 = 867745 := by decide +kernel
private theorem hTR_m163_222_70_70_32_22_1 : triRankChunk 163 70 70 32 80 63 867745 = 7184807 := by decide +kernel
private theorem hTR_m163_222_70_70_32_22_2 : triRankChunk 163 70 70 32 63 0 7184807 = 11459057 := by decide +kernel
theorem hTR_m163_222_70_70_32_22 : triRankFastB 163 222 70 70 32 = 11459057 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_70_70_32_22_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_70_70_32_22_1]
  exact hTR_m163_222_70_70_32_22_2
private theorem hPK_m163_222_70_70_32_22_0 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 322 0 0 = (1085651, 28236906) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_1 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 282 1085651 28236906 = (7107264, 216011053) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_2 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 242 7107264 216011053 = (13735401, 604443332) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_3 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 202 13735401 604443332 = (18305421, 1053588312) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_4 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 162 18305421 1053588312 = (20816241, 1398837166) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_5 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 122 20816241 1398837166 = (21423985, 1504533775) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_6 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 82 21423985 1504533775 = (21425189, 1504790083) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_7 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 42 21425189 1504790083 = (21425189, 1504790083) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_8 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 40 2 21425189 1504790083 = (21425189, 1504790083) := by decide +kernel
private theorem hPK_m163_222_70_70_32_22_9 : pluckerChunk 222 70 70 32 292 22 35 cML_m163_222_70_70_32_22 rIL_m163_222_70_70_32_22 1287 2 0 21425189 1504790083 = (21425189, 1504790083) := by decide +kernel
theorem hPK_m163_222_70_70_32_22 : pluckerUGFast 222 70 70 32 292 22 = (21425189, 1504790083) := by
  apply pluckerUGFast_of_chunk hMF_m163_222_70_70_32_22 hsB_m163_222_70_70_32_22 hML_m163_222_70_70_32_22 hRL_m163_222_70_70_32_22
  rw [show 70 + 292 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_22_8]
  exact hPK_m163_222_70_70_32_22_9

private def cML_m150_204_66_66_31_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_m150_204_66_66_31_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_m150_204_66_66_31_5 : cFastB 66 66 31 270 66 66 = 1152 := by decide +kernel
private theorem hsB_m150_204_66_66_31_5 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_m150_204_66_66_31_5 : buildCMid 66 66 31 270 (nmin (204 + 1) 66) 0 = cML_m150_204_66_66_31_5 := by decide +kernel
private theorem hRL_m150_204_66_66_31_5 : buildRInf 5 1152 200 1 = rIL_m150_204_66_66_31_5 := by decide +kernel
theorem hTS_m150_204_66_66_31_5 : triStatsFast 204 66 66 31 = (198144, 23368800, 8449024) := by decide +kernel
private theorem hTR_m150_204_66_66_31_5_0 : triRankChunk 150 66 66 31 80 125 0 = 883101 := by decide +kernel
private theorem hTR_m150_204_66_66_31_5_1 : triRankChunk 150 66 66 31 80 45 883101 = 6787511 := by decide +kernel
private theorem hTR_m150_204_66_66_31_5_2 : triRankChunk 150 66 66 31 45 0 6787511 = 8617251 := by decide +kernel
theorem hTR_m150_204_66_66_31_5 : triRankFastB 150 204 66 66 31 = 8617251 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_m150_204_66_66_31_5_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_m150_204_66_66_31_5_1]
  exact hTR_m150_204_66_66_31_5_2
private theorem hPK_m150_204_66_66_31_5_0 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 296 0 0 = (1079701, 9727450) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_1 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 256 1079701 9727450 = (6847807, 91232173) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_2 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 216 6847807 91232173 = (13040561, 319209805) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_3 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 176 13040561 319209805 = (17444961, 649018285) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_4 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 136 17444961 649018285 = (20006161, 940420365) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_5 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 96 20006161 940420365 = (20834726, 1064759670) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_6 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 56 20834726 1064759670 = (20862197, 1069783941) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_7 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 40 16 20862197 1069783941 = (20862197, 1069783941) := by decide +kernel
private theorem hPK_m150_204_66_66_31_5_8 : pluckerChunk 204 66 66 31 270 5 33 cML_m150_204_66_66_31_5 rIL_m150_204_66_66_31_5 1152 16 0 20862197 1069783941 = (20862197, 1069783941) := by decide +kernel
theorem hPK_m150_204_66_66_31_5 : pluckerUGFast 204 66 66 31 270 5 = (20862197, 1069783941) := by
  apply pluckerUGFast_of_chunk hMF_m150_204_66_66_31_5 hsB_m150_204_66_66_31_5 hML_m150_204_66_66_31_5 hRL_m150_204_66_66_31_5
  rw [show 66 + 270 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m150_204_66_66_31_5_7]
  exact hPK_m150_204_66_66_31_5_8

private def cML_m146_199_63_63_29_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_m146_199_63_63_29_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem hMF_m146_199_63_63_29_9 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem hsB_m146_199_63_63_29_9 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_m146_199_63_63_29_9 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_m146_199_63_63_29_9 := by decide +kernel
private theorem hRL_m146_199_63_63_29_9 : buildRInf 9 1050 200 1 = rIL_m146_199_63_63_29_9 := by decide +kernel
theorem hTS_m146_199_63_63_29_9 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem hTR_m146_199_63_63_29_9_0 : triRankChunk 146 63 63 29 80 120 0 = 799413 := by decide +kernel
private theorem hTR_m146_199_63_63_29_9_1 : triRankChunk 146 63 63 29 80 40 799413 = 6184594 := by decide +kernel
private theorem hTR_m146_199_63_63_29_9_2 : triRankChunk 146 63 63 29 40 0 6184594 = 7497069 := by decide +kernel
theorem hTR_m146_199_63_63_29_9 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_29_9_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_29_9_1]
  exact hTR_m146_199_63_63_29_9_2
private theorem hPK_m146_199_63_63_29_9_0 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 285 0 0 = (1026151, 13351553) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_1 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 245 1026151 13351553 = (6224680, 113221941) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_2 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 205 6224680 113221941 = (11287856, 351111549) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_3 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 165 11287856 351111549 = (14680256, 643448449) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_4 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 125 14680256 643448449 = (16393281, 856987847) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_5 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 85 16393281 856987847 = (16703751, 906332899) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_6 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 45 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_7 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 40 5 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem hPK_m146_199_63_63_29_9_8 : pluckerChunk 199 63 63 29 262 9 32 cML_m146_199_63_63_29_9 rIL_m146_199_63_63_29_9 1050 5 0 16703751 906332899 = (16703751, 906332899) := by decide +kernel
theorem hPK_m146_199_63_63_29_9 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := by
  apply pluckerUGFast_of_chunk hMF_m146_199_63_63_29_9 hsB_m146_199_63_63_29_9 hML_m146_199_63_63_29_9 hRL_m146_199_63_63_29_9
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_29_9_7]
  exact hPK_m146_199_63_63_29_9_8

private def cML_m140_191_58_58_23_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m140_191_58_58_23_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem hMF_m140_191_58_58_23_23 : cFastB 58 58 23 249 58 58 = 864 := by decide +kernel
private theorem hsB_m140_191_58_58_23_23 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m140_191_58_58_23_23 : buildCMid 58 58 23 249 (nmin (191 + 1) 58) 0 = cML_m140_191_58_58_23_23 := by decide +kernel
private theorem hRL_m140_191_58_58_23_23 : buildRInf 23 864 200 1 = rIL_m140_191_58_58_23_23 := by decide +kernel
theorem hTS_m140_191_58_58_23_23 : triStatsFast 191 58 58 23 = (140832, 15424200, 5194156) := by decide +kernel
private theorem hTR_m140_191_58_58_23_23_0 : triRankChunk 140 58 58 23 80 112 0 = 661643 := by decide +kernel
private theorem hTR_m140_191_58_58_23_23_1 : triRankChunk 140 58 58 23 80 32 661643 = 5077016 := by decide +kernel
private theorem hTR_m140_191_58_58_23_23_2 : triRankChunk 140 58 58 23 32 0 5077016 = 5762358 := by decide +kernel
theorem hTR_m140_191_58_58_23_23 : triRankFastB 140 191 58 58 23 = 5762358 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_58_58_23_23_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_58_58_23_23_1]
  exact hTR_m140_191_58_58_23_23_2
private theorem hPK_m140_191_58_58_23_23_0 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 40 267 0 0 = (895251, 24186909) := by decide +kernel
private theorem hPK_m140_191_58_58_23_23_1 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 40 227 895251 24186909 = (4792912, 166332374) := by decide +kernel
private theorem hPK_m140_191_58_58_23_23_2 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 40 187 4792912 166332374 = (7933832, 389739134) := by decide +kernel
private theorem hPK_m140_191_58_58_23_23_3 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 40 147 7933832 389739134 = (9692352, 583792294) := by decide +kernel
private theorem hPK_m140_191_58_58_23_23_4 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 40 107 9692352 583792294 = (10133798, 648337195) := by decide +kernel
private theorem hPK_m140_191_58_58_23_23_5 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 40 67 10133798 648337195 = (10134027, 648379669) := by decide +kernel
private theorem hPK_m140_191_58_58_23_23_6 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 40 27 10134027 648379669 = (10134027, 648379669) := by decide +kernel
private theorem hPK_m140_191_58_58_23_23_7 : pluckerChunk 191 58 58 23 249 23 29 cML_m140_191_58_58_23_23 rIL_m140_191_58_58_23_23 864 27 0 10134027 648379669 = (10134027, 648379669) := by decide +kernel
theorem hPK_m140_191_58_58_23_23 : pluckerUGFast 191 58 58 23 249 23 = (10134027, 648379669) := by
  apply pluckerUGFast_of_chunk hMF_m140_191_58_58_23_23 hsB_m140_191_58_58_23_23 hML_m140_191_58_58_23_23 hRL_m140_191_58_58_23_23
  rw [show 58 + 249 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_23_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_23_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_23_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_23_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_23_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_23_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_23_6]
  exact hPK_m140_191_58_58_23_23_7

private def cML_m135_184_57_57_26_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m135_184_57_57_26_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem hMF_m135_184_57_57_26_12 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem hsB_m135_184_57_57_26_12 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m135_184_57_57_26_12 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_m135_184_57_57_26_12 := by decide +kernel
private theorem hRL_m135_184_57_57_26_12 : buildRInf 12 864 200 1 = rIL_m135_184_57_57_26_12 := by decide +kernel
theorem hTS_m135_184_57_57_26_12 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem hTR_m135_184_57_57_26_12_0 : triRankChunk 135 57 57 26 80 105 0 = 705315 := by decide +kernel
private theorem hTR_m135_184_57_57_26_12_1 : triRankChunk 135 57 57 26 80 25 705315 = 4979316 := by decide +kernel
private theorem hTR_m135_184_57_57_26_12_2 : triRankChunk 135 57 57 26 25 0 4979316 = 5321541 := by decide +kernel
theorem hTR_m135_184_57_57_26_12 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_12_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_12_1]
  exact hTR_m135_184_57_57_26_12_2
private theorem hPK_m135_184_57_57_26_12_0 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 40 258 0 0 = (919051, 14719304) := by decide +kernel
private theorem hPK_m135_184_57_57_26_12_1 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 40 218 919051 14719304 = (4989280, 115019436) := by decide +kernel
private theorem hPK_m135_184_57_57_26_12_2 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 40 178 4989280 115019436 = (8359337, 309894449) := by decide +kernel
private theorem hPK_m135_184_57_57_26_12_3 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 40 138 8359337 309894449 = (10347057, 502731769) := by decide +kernel
private theorem hPK_m135_184_57_57_26_12_4 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 40 98 10347057 502731769 = (10988413, 588394818) := by decide +kernel
private theorem hPK_m135_184_57_57_26_12_5 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 40 58 10988413 588394818 = (11000663, 590440650) := by decide +kernel
private theorem hPK_m135_184_57_57_26_12_6 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 40 18 11000663 590440650 = (11000663, 590440650) := by decide +kernel
private theorem hPK_m135_184_57_57_26_12_7 : pluckerChunk 184 57 57 26 241 12 29 cML_m135_184_57_57_26_12 rIL_m135_184_57_57_26_12 864 18 0 11000663 590440650 = (11000663, 590440650) := by decide +kernel
theorem hPK_m135_184_57_57_26_12 : pluckerUGFast 184 57 57 26 241 12 = (11000663, 590440650) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_57_57_26_12 hsB_m135_184_57_57_26_12 hML_m135_184_57_57_26_12 hRL_m135_184_57_57_26_12
  rw [show 57 + 241 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_12_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_12_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_12_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_12_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_12_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_12_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_12_6]
  exact hPK_m135_184_57_57_26_12_7

private def cML_m130_177_55_55_25_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_m130_177_55_55_25_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767]
private theorem hMF_m130_177_55_55_25_30 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem hsB_m130_177_55_55_25_30 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_m130_177_55_55_25_30 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_m130_177_55_55_25_30 := by decide +kernel
private theorem hRL_m130_177_55_55_25_30 : buildRInf 30 806 200 1 = rIL_m130_177_55_55_25_30 := by decide +kernel
theorem hTS_m130_177_55_55_25_30 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem hTR_m130_177_55_55_25_30_0 : triRankChunk 130 55 55 25 80 98 0 = 692798 := by decide +kernel
private theorem hTR_m130_177_55_55_25_30_1 : triRankChunk 130 55 55 25 80 18 692798 = 4468750 := by decide +kernel
private theorem hTR_m130_177_55_55_25_30_2 : triRankChunk 130 55 55 25 18 0 4468750 = 4602415 := by decide +kernel
theorem hTR_m130_177_55_55_25_30 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_30_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_30_1]
  exact hTR_m130_177_55_55_25_30_2
private theorem hPK_m130_177_55_55_25_30_0 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 40 247 0 0 = (770301, 26208747) := by decide +kernel
private theorem hPK_m130_177_55_55_25_30_1 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 40 207 770301 26208747 = (3883274, 165085348) := by decide +kernel
private theorem hPK_m130_177_55_55_25_30_2 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 40 167 3883274 165085348 = (6103034, 343259488) := by decide +kernel
private theorem hPK_m130_177_55_55_25_30_3 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 40 127 6103034 343259488 = (7034979, 453572536) := by decide +kernel
private theorem hPK_m130_177_55_55_25_30_4 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 40 87 7034979 453572536 = (7088793, 461732636) := by decide +kernel
private theorem hPK_m130_177_55_55_25_30_5 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 40 47 7088793 461732636 = (7088793, 461732636) := by decide +kernel
private theorem hPK_m130_177_55_55_25_30_6 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 40 7 7088793 461732636 = (7088793, 461732636) := by decide +kernel
private theorem hPK_m130_177_55_55_25_30_7 : pluckerChunk 177 55 55 25 232 30 28 cML_m130_177_55_55_25_30 rIL_m130_177_55_55_25_30 806 7 0 7088793 461732636 = (7088793, 461732636) := by decide +kernel
theorem hPK_m130_177_55_55_25_30 : pluckerUGFast 177 55 55 25 232 30 = (7088793, 461732636) := by
  apply pluckerUGFast_of_chunk hMF_m130_177_55_55_25_30 hsB_m130_177_55_55_25_30 hML_m130_177_55_55_25_30 hRL_m130_177_55_55_25_30
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_30_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_30_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_30_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_30_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_30_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_30_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_30_6]
  exact hPK_m130_177_55_55_25_30_7

private def cML_m124_169_52_52_21_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_m124_169_52_52_21_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem hMF_m124_169_52_52_21_21 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem hsB_m124_169_52_52_21_21 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_m124_169_52_52_21_21 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_m124_169_52_52_21_21 := by decide +kernel
private theorem hRL_m124_169_52_52_21_21 : buildRInf 21 704 200 1 = rIL_m124_169_52_52_21_21 := by decide +kernel
theorem hTS_m124_169_52_52_21_21 : triStatsFast 169 52 52 21 = (101376, 9839984, 3356848) := by decide +kernel
private theorem hTR_m124_169_52_52_21_21_0 : triRankChunk 124 52 52 21 80 90 0 = 630735 := by decide +kernel
private theorem hTR_m124_169_52_52_21_21_1 : triRankChunk 124 52 52 21 80 10 630735 = 3647314 := by decide +kernel
private theorem hTR_m124_169_52_52_21_21_2 : triRankChunk 124 52 52 21 10 0 3647314 = 3673109 := by decide +kernel
theorem hTR_m124_169_52_52_21_21 : triRankFastB 124 169 52 52 21 = 3673109 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_21_21_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_21_21_1]
  exact hTR_m124_169_52_52_21_21_2
private theorem hPK_m124_169_52_52_21_21_0 : pluckerChunk 169 52 52 21 221 21 26 cML_m124_169_52_52_21_21 rIL_m124_169_52_52_21_21 704 40 233 0 0 = (776251, 19424627) := by decide +kernel
private theorem hPK_m124_169_52_52_21_21_1 : pluckerChunk 169 52 52 21 221 21 26 cML_m124_169_52_52_21_21 rIL_m124_169_52_52_21_21 704 40 193 776251 19424627 = (3607393, 124500952) := by decide +kernel
private theorem hPK_m124_169_52_52_21_21_2 : pluckerChunk 169 52 52 21 221 21 26 cML_m124_169_52_52_21_21 rIL_m124_169_52_52_21_21 704 40 153 3607393 124500952 = (5540073, 267390472) := by decide +kernel
private theorem hPK_m124_169_52_52_21_21_3 : pluckerChunk 169 52 52 21 221 21 26 cML_m124_169_52_52_21_21 rIL_m124_169_52_52_21_21 704 40 113 5540073 267390472 = (6347649, 357793838) := by decide +kernel
private theorem hPK_m124_169_52_52_21_21_4 : pluckerChunk 169 52 52 21 221 21 26 cML_m124_169_52_52_21_21 rIL_m124_169_52_52_21_21 704 40 73 6347649 357793838 = (6392134, 364241618) := by decide +kernel
private theorem hPK_m124_169_52_52_21_21_5 : pluckerChunk 169 52 52 21 221 21 26 cML_m124_169_52_52_21_21 rIL_m124_169_52_52_21_21 704 40 33 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem hPK_m124_169_52_52_21_21_6 : pluckerChunk 169 52 52 21 221 21 26 cML_m124_169_52_52_21_21 rIL_m124_169_52_52_21_21 704 33 0 6392134 364241618 = (6392134, 364241618) := by decide +kernel
theorem hPK_m124_169_52_52_21_21 : pluckerUGFast 169 52 52 21 221 21 = (6392134, 364241618) := by
  apply pluckerUGFast_of_chunk hMF_m124_169_52_52_21_21 hsB_m124_169_52_52_21_21 hML_m124_169_52_52_21_21 hRL_m124_169_52_52_21_21
  rw [show 52 + 221 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_21_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_21_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_21_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_21_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_21_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_21_5]
  exact hPK_m124_169_52_52_21_21_6

private def cML_m114_156_47_47_18_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_m114_156_47_47_18_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem hMF_m114_156_47_47_18_18 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem hsB_m114_156_47_47_18_18 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem hML_m114_156_47_47_18_18 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_m114_156_47_47_18_18 := by decide +kernel
private theorem hRL_m114_156_47_47_18_18 : buildRInf 18 570 200 1 = rIL_m114_156_47_47_18_18 := by decide +kernel
theorem hTS_m114_156_47_47_18_18 : triStatsFast 156 47 47 18 = (76095, 6799625, 2261095) := by decide +kernel
private theorem hTR_m114_156_47_47_18_18_0 : triRankChunk 114 47 47 18 80 77 0 = 543433 := by decide +kernel
private theorem hTR_m114_156_47_47_18_18_1 : triRankChunk 114 47 47 18 77 0 543433 = 2532869 := by decide +kernel
theorem hTR_m114_156_47_47_18_18 : triRankFastB 114 156 47 47 18 = 2532869 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_m114_156_47_47_18_18_0]
  exact hTR_m114_156_47_47_18_18_1
private theorem hPK_m114_156_47_47_18_18_0 : pluckerChunk 156 47 47 18 203 18 23 cML_m114_156_47_47_18_18 rIL_m114_156_47_47_18_18 570 40 210 0 0 = (716375, 15783671) := by decide +kernel
private theorem hPK_m114_156_47_47_18_18_1 : pluckerChunk 156 47 47 18 203 18 23 cML_m114_156_47_47_18_18 rIL_m114_156_47_47_18_18 570 40 170 716375 15783671 = (2853808, 94647896) := by decide +kernel
private theorem hPK_m114_156_47_47_18_18_2 : pluckerChunk 156 47 47 18 203 18 23 cML_m114_156_47_47_18_18 rIL_m114_156_47_47_18_18 570 40 130 2853808 94647896 = (4145048, 191530396) := by decide +kernel
private theorem hPK_m114_156_47_47_18_18_3 : pluckerChunk 156 47 47 18 203 18 23 cML_m114_156_47_47_18_18 rIL_m114_156_47_47_18_18 570 40 90 4145048 191530396 = (4538924, 235333915) := by decide +kernel
private theorem hPK_m114_156_47_47_18_18_4 : pluckerChunk 156 47 47 18 203 18 23 cML_m114_156_47_47_18_18 rIL_m114_156_47_47_18_18 570 40 50 4538924 235333915 = (4540600, 235578891) := by decide +kernel
private theorem hPK_m114_156_47_47_18_18_5 : pluckerChunk 156 47 47 18 203 18 23 cML_m114_156_47_47_18_18 rIL_m114_156_47_47_18_18 570 40 10 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem hPK_m114_156_47_47_18_18_6 : pluckerChunk 156 47 47 18 203 18 23 cML_m114_156_47_47_18_18 rIL_m114_156_47_47_18_18 570 10 0 4540600 235578891 = (4540600, 235578891) := by decide +kernel
theorem hPK_m114_156_47_47_18_18 : pluckerUGFast 156 47 47 18 203 18 = (4540600, 235578891) := by
  apply pluckerUGFast_of_chunk hMF_m114_156_47_47_18_18 hsB_m114_156_47_47_18_18 hML_m114_156_47_47_18_18 hRL_m114_156_47_47_18_18
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_18_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_18_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_18_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_18_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_18_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_18_5]
  exact hPK_m114_156_47_47_18_18_6

private def cML_m96_131_39_39_15_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_m96_131_39_39_15_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377]
private theorem hMF_m96_131_39_39_15_13 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem hsB_m96_131_39_39_15_13 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem hML_m96_131_39_39_15_13 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_m96_131_39_39_15_13 := by decide +kernel
private theorem hRL_m96_131_39_39_15_13 : buildRInf 13 400 200 1 = rIL_m96_131_39_39_15_13 := by decide +kernel
theorem hTS_m96_131_39_39_15_13 : triStatsFast 131 39 39 15 = (45000, 3371600, 1109200) := by decide +kernel
private theorem hTR_m96_131_39_39_15_13_0 : triRankChunk 96 39 39 15 80 52 0 = 466150 := by decide +kernel
private theorem hTR_m96_131_39_39_15_13_1 : triRankChunk 96 39 39 15 52 0 466150 = 1270550 := by decide +kernel
theorem hTR_m96_131_39_39_15_13 : triRankFastB 96 131 39 39 15 = 1270550 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_m96_131_39_39_15_13_0]
  exact hTR_m96_131_39_39_15_13_1
private theorem hPK_m96_131_39_39_15_13_0 : pluckerChunk 131 39 39 15 170 13 20 cML_m96_131_39_39_15_13 rIL_m96_131_39_39_15_13 400 40 169 0 0 = (590411, 10118827) := by decide +kernel
private theorem hPK_m96_131_39_39_15_13_1 : pluckerChunk 131 39 39 15 170 13 20 cML_m96_131_39_39_15_13 rIL_m96_131_39_39_15_13 400 40 129 590411 10118827 = (1771692, 53987516) := by decide +kernel
private theorem hPK_m96_131_39_39_15_13_2 : pluckerChunk 131 39 39 15 170 13 20 cML_m96_131_39_39_15_13 rIL_m96_131_39_39_15_13 400 40 89 1771692 53987516 = (2313373, 94760009) := by decide +kernel
private theorem hPK_m96_131_39_39_15_13_3 : pluckerChunk 131 39 39 15 170 13 20 cML_m96_131_39_39_15_13 rIL_m96_131_39_39_15_13 400 40 49 2313373 94760009 = (2358737, 99604007) := by decide +kernel
private theorem hPK_m96_131_39_39_15_13_4 : pluckerChunk 131 39 39 15 170 13 20 cML_m96_131_39_39_15_13 rIL_m96_131_39_39_15_13 400 40 9 2358737 99604007 = (2358737, 99604007) := by decide +kernel
private theorem hPK_m96_131_39_39_15_13_5 : pluckerChunk 131 39 39 15 170 13 20 cML_m96_131_39_39_15_13 rIL_m96_131_39_39_15_13 400 9 0 2358737 99604007 = (2358737, 99604007) := by decide +kernel
theorem hPK_m96_131_39_39_15_13 : pluckerUGFast 131 39 39 15 170 13 = (2358737, 99604007) := by
  apply pluckerUGFast_of_chunk hMF_m96_131_39_39_15_13 hsB_m96_131_39_39_15_13 hML_m96_131_39_39_15_13 hRL_m96_131_39_39_15_13
  rw [show 39 + 170 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_13_0]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_13_1]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_13_2]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_13_3]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_m96_131_39_39_15_13_4]
  exact hPK_m96_131_39_39_15_13_5

private def cML_m88_120_36_36_14_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_m88_120_36_36_14_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331]
private theorem hMF_m88_120_36_36_14_11 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem hsB_m88_120_36_36_14_11 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_m88_120_36_36_14_11 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_m88_120_36_36_14_11 := by decide +kernel
private theorem hRL_m88_120_36_36_14_11 : buildRInf 11 345 200 1 = rIL_m88_120_36_36_14_11 := by decide +kernel
theorem hTS_m88_120_36_36_14_11 : triStatsFast 120 36 36 14 = (35535, 2441105, 809075) := by decide +kernel
private theorem hTR_m88_120_36_36_14_11_0 : triRankChunk 88 36 36 14 80 41 0 = 441070 := by decide +kernel
private theorem hTR_m88_120_36_36_14_11_1 : triRankChunk 88 36 36 14 41 0 441070 = 920045 := by decide +kernel
theorem hTR_m88_120_36_36_14_11 : triRankFastB 88 120 36 36 14 = 920045 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_m88_120_36_36_14_11_0]
  exact hTR_m88_120_36_36_14_11_1
private theorem hPK_m88_120_36_36_14_11_0 : pluckerChunk 120 36 36 14 156 11 18 cML_m88_120_36_36_14_11 rIL_m88_120_36_36_14_11 345 40 152 0 0 = (524174, 8080221) := by decide +kernel
private theorem hPK_m88_120_36_36_14_11_1 : pluckerChunk 120 36 36 14 156 11 18 cML_m88_120_36_36_14_11 rIL_m88_120_36_36_14_11 345 40 112 524174 8080221 = (1406093, 40934335) := by decide +kernel
private theorem hPK_m88_120_36_36_14_11_2 : pluckerChunk 120 36 36 14 156 11 18 cML_m88_120_36_36_14_11 rIL_m88_120_36_36_14_11 345 40 72 1406093 40934335 = (1737108, 65492206) := by decide +kernel
private theorem hPK_m88_120_36_36_14_11_3 : pluckerChunk 120 36 36 14 156 11 18 cML_m88_120_36_36_14_11 rIL_m88_120_36_36_14_11 345 40 32 1737108 65492206 = (1744358, 66256641) := by decide +kernel
private theorem hPK_m88_120_36_36_14_11_4 : pluckerChunk 120 36 36 14 156 11 18 cML_m88_120_36_36_14_11 rIL_m88_120_36_36_14_11 345 32 0 1744358 66256641 = (1744358, 66256641) := by decide +kernel
theorem hPK_m88_120_36_36_14_11 : pluckerUGFast 120 36 36 14 156 11 = (1744358, 66256641) := by
  apply pluckerUGFast_of_chunk hMF_m88_120_36_36_14_11 hsB_m88_120_36_36_14_11 hML_m88_120_36_36_14_11 hRL_m88_120_36_36_14_11
  rw [show 36 + 156 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_11_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_11_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_11_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_m88_120_36_36_14_11_3]
  exact hPK_m88_120_36_36_14_11_4

private def cML_m77_105_31_31_13_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_m77_105_31_31_13_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253]
private theorem hMF_m77_105_31_31_13_8 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem hsB_m77_105_31_31_13_8 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_m77_105_31_31_13_8 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_m77_105_31_31_13_8 := by decide +kernel
private theorem hRL_m77_105_31_31_13_8 : buildRInf 8 266 200 1 = rIL_m77_105_31_31_13_8 := by decide +kernel
theorem hTS_m77_105_31_31_13_8 : triStatsFast 105 31 31 13 = (24073, 1444247, 476126) := by decide +kernel
private theorem hTR_m77_105_31_31_13_8_0 : triRankChunk 77 31 31 13 80 26 0 = 381027 := by decide +kernel
private theorem hTR_m77_105_31_31_13_8_1 : triRankChunk 77 31 31 13 26 0 381027 = 547431 := by decide +kernel
theorem hTR_m77_105_31_31_13_8 : triRankFastB 77 105 31 31 13 = 547431 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_m77_105_31_31_13_8_0]
  exact hTR_m77_105_31_31_13_8_1
private theorem hPK_m77_105_31_31_13_8_0 : pluckerChunk 105 31 31 13 136 8 16 cML_m77_105_31_31_13_8 rIL_m77_105_31_31_13_8 266 40 127 0 0 = (416757, 5537669) := by decide +kernel
private theorem hPK_m77_105_31_31_13_8_1 : pluckerChunk 105 31 31 13 136 8 16 cML_m77_105_31_31_13_8 rIL_m77_105_31_31_13_8 266 40 87 416757 5537669 = (954302, 25705686) := by decide +kernel
private theorem hPK_m77_105_31_31_13_8_2 : pluckerChunk 105 31 31 13 136 8 16 cML_m77_105_31_31_13_8 rIL_m77_105_31_31_13_8 266 40 47 954302 25705686 = (1081926, 34805297) := by decide +kernel
private theorem hPK_m77_105_31_31_13_8_3 : pluckerChunk 105 31 31 13 136 8 16 cML_m77_105_31_31_13_8 rIL_m77_105_31_31_13_8 266 40 7 1081926 34805297 = (1081926, 34805297) := by decide +kernel
private theorem hPK_m77_105_31_31_13_8_4 : pluckerChunk 105 31 31 13 136 8 16 cML_m77_105_31_31_13_8 rIL_m77_105_31_31_13_8 266 7 0 1081926 34805297 = (1081926, 34805297) := by decide +kernel
theorem hPK_m77_105_31_31_13_8 : pluckerUGFast 105 31 31 13 136 8 = (1081926, 34805297) := by
  apply pluckerUGFast_of_chunk hMF_m77_105_31_31_13_8 hsB_m77_105_31_31_13_8 hML_m77_105_31_31_13_8 hRL_m77_105_31_31_13_8
  rw [show 31 + 136 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_8_0]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_8_1]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_8_2]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m77_105_31_31_13_8_3]
  exact hPK_m77_105_31_31_13_8_4

private def cML_m71_97_29_29_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 149, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_m71_97_29_29_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem hMF_m71_97_29_29_14_14 : cFastB 29 29 14 126 29 29 = 240 := by decide +kernel
private theorem hsB_m71_97_29_29_14_14 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_m71_97_29_29_14_14 : buildCMid 29 29 14 126 (nmin (97 + 1) 29) 0 = cML_m71_97_29_29_14_14 := by decide +kernel
private theorem hRL_m71_97_29_29_14_14 : buildRInf 14 240 200 1 = rIL_m71_97_29_29_14_14 := by decide +kernel
theorem hTS_m71_97_29_29_14_14 : triStatsFast 97 29 29 14 = (20040, 1112440, 374520) := by decide +kernel
private theorem hTR_m71_97_29_29_14_14_0 : triRankChunk 71 29 29 14 80 18 0 = 352913 := by decide +kernel
private theorem hTR_m71_97_29_29_14_14_1 : triRankChunk 71 29 29 14 18 0 352913 = 418556 := by decide +kernel
theorem hTR_m71_97_29_29_14_14 : triRankFastB 71 97 29 29 14 = 418556 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m71_97_29_29_14_14_0]
  exact hTR_m71_97_29_29_14_14_1
private theorem hPK_m71_97_29_29_14_14_0 : pluckerChunk 97 29 29 14 126 14 15 cML_m71_97_29_29_14_14 rIL_m71_97_29_29_14_14 240 40 115 0 0 = (325987, 6526004) := by decide +kernel
private theorem hPK_m71_97_29_29_14_14_1 : pluckerChunk 97 29 29 14 126 14 15 cML_m71_97_29_29_14_14 rIL_m71_97_29_29_14_14 240 40 75 325987 6526004 = (661427, 21639284) := by decide +kernel
private theorem hPK_m71_97_29_29_14_14_2 : pluckerChunk 97 29 29 14 126 14 15 cML_m71_97_29_29_14_14 rIL_m71_97_29_29_14_14 240 40 35 661427 21639284 = (690369, 23825110) := by decide +kernel
private theorem hPK_m71_97_29_29_14_14_3 : pluckerChunk 97 29 29 14 126 14 15 cML_m71_97_29_29_14_14 rIL_m71_97_29_29_14_14 240 35 0 690369 23825110 = (690369, 23825110) := by decide +kernel
theorem hPK_m71_97_29_29_14_14 : pluckerUGFast 97 29 29 14 126 14 = (690369, 23825110) := by
  apply pluckerUGFast_of_chunk hMF_m71_97_29_29_14_14 hsB_m71_97_29_29_14_14 hML_m71_97_29_29_14_14 hRL_m71_97_29_29_14_14
  rw [show 29 + 126 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_14_14_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_14_14_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_14_14_2]
  exact hPK_m71_97_29_29_14_14_3

private def cML_m63_86_25_25_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_m63_86_25_25_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166]
private theorem hMF_m63_86_25_25_12_12 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem hsB_m63_86_25_25_12_12 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem hML_m63_86_25_25_12_12 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_m63_86_25_25_12_12 := by decide +kernel
private theorem hRL_m63_86_25_25_12_12 : buildRInf 12 182 200 1 = rIL_m63_86_25_25_12_12 := by decide +kernel
theorem hTS_m63_86_25_25_12_12 : triStatsFast 86 25 25 12 = (13559, 665028, 218218) := by decide +kernel
private theorem hTR_m63_86_25_25_12_12_0 : triRankChunk 63 25 25 12 80 7 0 = 248247 := by decide +kernel
private theorem hTR_m63_86_25_25_12_12_1 : triRankChunk 63 25 25 12 7 0 248247 = 253161 := by decide +kernel
theorem hTR_m63_86_25_25_12_12 : triRankFastB 63 86 25 25 12 = 253161 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_m63_86_25_25_12_12_0]
  exact hTR_m63_86_25_25_12_12_1
private theorem hPK_m63_86_25_25_12_12_0 : pluckerChunk 86 25 25 12 111 12 13 cML_m63_86_25_25_12_12 rIL_m63_86_25_25_12_12 182 40 96 0 0 = (239683, 4619125) := by decide +kernel
private theorem hPK_m63_86_25_25_12_12_1 : pluckerChunk 86 25 25 12 111 12 13 cML_m63_86_25_25_12_12 rIL_m63_86_25_25_12_12 182 40 56 239683 4619125 = (417404, 12612628) := by decide +kernel
private theorem hPK_m63_86_25_25_12_12_2 : pluckerChunk 86 25 25 12 111 12 13 cML_m63_86_25_25_12_12 rIL_m63_86_25_25_12_12 182 40 16 417404 12612628 = (420324, 12830958) := by decide +kernel
private theorem hPK_m63_86_25_25_12_12_3 : pluckerChunk 86 25 25 12 111 12 13 cML_m63_86_25_25_12_12 rIL_m63_86_25_25_12_12 182 16 0 420324 12830958 = (420324, 12830958) := by decide +kernel
theorem hPK_m63_86_25_25_12_12 : pluckerUGFast 86 25 25 12 111 12 = (420324, 12830958) := by
  apply pluckerUGFast_of_chunk hMF_m63_86_25_25_12_12 hsB_m63_86_25_25_12_12 hML_m63_86_25_25_12_12 hRL_m63_86_25_25_12_12
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_12_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_12_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_12_2]
  exact hPK_m63_86_25_25_12_12_3

private def cML_m53_72_22_22_10_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_m53_72_22_22_10_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem hMF_m53_72_22_22_10_2 : cFastB 22 22 10 94 22 22 = 143 := by decide +kernel
private theorem hsB_m53_72_22_22_10_2 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_m53_72_22_22_10_2 : buildCMid 22 22 10 94 (nmin (72 + 1) 22) 0 = cML_m53_72_22_22_10_2 := by decide +kernel
private theorem hRL_m53_72_22_22_10_2 : buildRInf 2 143 200 1 = rIL_m53_72_22_22_10_2 := by decide +kernel
theorem hTS_m53_72_22_22_10_2 : triStatsFast 72 22 22 10 = (8866, 366223, 124784) := by decide +kernel
private theorem hTR_m53_72_22_22_10_2_0 : triRankChunk 53 22 22 10 73 0 0 = 139355 := by decide +kernel
theorem hTR_m53_72_22_22_10_2 : triRankFastB 53 72 22 22 10 = 139355 := by
  apply triRankFastB_of_chunk
  exact hTR_m53_72_22_22_10_2_0
private theorem hPK_m53_72_22_22_10_2_0 : pluckerChunk 72 22 22 10 94 2 11 cML_m53_72_22_22_10_2 rIL_m53_72_22_22_10_2 143 40 76 0 0 = (195142, 1757255) := by decide +kernel
private theorem hPK_m53_72_22_22_10_2_1 : pluckerChunk 72 22 22 10 94 2 11 cML_m53_72_22_22_10_2 rIL_m53_72_22_22_10_2 143 40 36 195142 1757255 = (322821, 6076502) := by decide +kernel
private theorem hPK_m53_72_22_22_10_2_2 : pluckerChunk 72 22 22 10 94 2 11 cML_m53_72_22_22_10_2 rIL_m53_72_22_22_10_2 143 36 0 322821 6076502 = (324491, 6181021) := by decide +kernel
theorem hPK_m53_72_22_22_10_2 : pluckerUGFast 72 22 22 10 94 2 = (324491, 6181021) := by
  apply pluckerUGFast_of_chunk hMF_m53_72_22_22_10_2 hsB_m53_72_22_22_10_2 hML_m53_72_22_22_10_2 hRL_m53_72_22_22_10_2
  rw [show 22 + 94 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m53_72_22_22_10_2_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m53_72_22_22_10_2_1]
  exact hPK_m53_72_22_22_10_2_2

end Koala7039
