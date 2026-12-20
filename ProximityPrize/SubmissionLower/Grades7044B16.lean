import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m201_274_88_88_41_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_m201_274_88_88_41_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_m201_274_88_88_41_6 : cFastB 88 88 41 362 88 88 = 2016 := by decide +kernel
private theorem hsB_m201_274_88_88_41_6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_m201_274_88_88_41_6 : buildCMid 88 88 41 362 (nmin (274 + 1) 88) 0 = cML_m201_274_88_88_41_6 := by decide +kernel
private theorem hRL_m201_274_88_88_41_6 : buildRInf 6 2016 200 1 = rIL_m201_274_88_88_41_6 := by decide +kernel
theorem hTS_m201_274_88_88_41_6 : triStatsFast 274 88 88 41 = (465696, 73704120, 26503533) := by decide +kernel
private theorem hTR_m201_274_88_88_41_6_0 : triRankChunk 201 88 88 41 80 195 0 = 1099573 := by decide +kernel
private theorem hTR_m201_274_88_88_41_6_1 : triRankChunk 201 88 88 41 80 115 1099573 = 9240233 := by decide +kernel
private theorem hTR_m201_274_88_88_41_6_2 : triRankChunk 201 88 88 41 80 35 9240233 = 25680735 := by decide +kernel
private theorem hTR_m201_274_88_88_41_6_3 : triRankChunk 201 88 88 41 35 0 25680735 = 27044370 := by decide +kernel
theorem hTR_m201_274_88_88_41_6 : triRankFastB 201 274 88 88 41 = 27044370 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 80 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_m201_274_88_88_41_6_0]
  rw [show 195 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_m201_274_88_88_41_6_1]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_m201_274_88_88_41_6_2]
  exact hTR_m201_274_88_88_41_6_3
private theorem hPK_m201_274_88_88_41_6_0 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 410 0 0 = (1490251, 14901542) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_1 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 370 1490251 14901542 = (10469391, 140404632) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_2 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 330 10469391 140404632 = (26894922, 532990646) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_3 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 290 26894922 532990646 = (41133460, 1297558525) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_4 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 250 41133460 1297558525 = (52210300, 2321745925) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_5 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 210 52210300 2321745925 = (60061540, 3357942925) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_6 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 170 60061540 3357942925 = (64688441, 4148345881) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_7 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 130 64688441 4148345881 = (66365831, 4497184859) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_8 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 90 66365831 4497184859 = (66492529, 4527879317) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_9 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 50 66492529 4527879317 = (66492529, 4527879317) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_10 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 40 10 66492529 4527879317 = (66492529, 4527879317) := by decide +kernel
private theorem hPK_m201_274_88_88_41_6_11 : pluckerChunk 274 88 88 41 362 6 44 cML_m201_274_88_88_41_6 rIL_m201_274_88_88_41_6 2016 10 0 66492529 4527879317 = (66492529, 4527879317) := by decide +kernel
theorem hPK_m201_274_88_88_41_6 : pluckerUGFast 274 88 88 41 362 6 = (66492529, 4527879317) := by
  apply pluckerUGFast_of_chunk hMF_m201_274_88_88_41_6 hsB_m201_274_88_88_41_6 hML_m201_274_88_88_41_6 hRL_m201_274_88_88_41_6
  rw [show 88 + 362 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_0]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_1]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_2]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_3]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_4]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_5]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_6]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_7]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_8]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_9]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m201_274_88_88_41_6_10]
  exact hPK_m201_274_88_88_41_6_11

private def cML_m200_272_88_88_41_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_m200_272_88_88_41_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971]
private theorem hMF_m200_272_88_88_41_2 : cFastB 88 88 41 360 88 88 = 2016 := by decide +kernel
private theorem hsB_m200_272_88_88_41_2 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_m200_272_88_88_41_2 : buildCMid 88 88 41 360 (nmin (272 + 1) 88) 0 = cML_m200_272_88_88_41_2 := by decide +kernel
private theorem hRL_m200_272_88_88_41_2 : buildRInf 2 2016 200 1 = rIL_m200_272_88_88_41_2 := by decide +kernel
theorem hTS_m200_272_88_88_41_2 : triStatsFast 272 88 88 41 = (461664, 72601368, 26268151) := by decide +kernel
private theorem hTR_m200_272_88_88_41_2_0 : triRankChunk 200 88 88 41 80 193 0 = 1141962 := by decide +kernel
private theorem hTR_m200_272_88_88_41_2_1 : triRankChunk 200 88 88 41 80 113 1141962 = 9415356 := by decide +kernel
private theorem hTR_m200_272_88_88_41_2_2 : triRankChunk 200 88 88 41 80 33 9415356 = 25575668 := by decide +kernel
private theorem hTR_m200_272_88_88_41_2_3 : triRankChunk 200 88 88 41 33 0 25575668 = 26727588 := by decide +kernel
theorem hTR_m200_272_88_88_41_2 : triRankFastB 200 272 88 88 41 = 26727588 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 80 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_m200_272_88_88_41_2_0]
  rw [show 193 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_m200_272_88_88_41_2_1]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_m200_272_88_88_41_2_2]
  exact hTR_m200_272_88_88_41_2_3
private theorem hPK_m200_272_88_88_41_2_0 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 408 0 0 = (1502151, 9011616) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_1 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 368 1502151 9011616 = (10559591, 99365846) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_2 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 328 10559591 99365846 = (27243979, 411643681) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_3 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 288 27243979 411643681 = (42037781, 1075648267) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_4 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 248 42037781 1075648267 = (53750582, 2041899189) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_5 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 208 53750582 2041899189 = (62238182, 3077470389) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_6 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 168 62238182 3077470389 = (67500681, 3924455005) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_7 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 128 67500681 3924455005 = (69715331, 4363645373) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_8 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 88 69715331 4363645373 = (70005470, 4431164403) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_9 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 48 70005470 4431164403 = (70005470, 4431164403) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_10 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 40 8 70005470 4431164403 = (70005470, 4431164403) := by decide +kernel
private theorem hPK_m200_272_88_88_41_2_11 : pluckerChunk 272 88 88 41 360 2 44 cML_m200_272_88_88_41_2 rIL_m200_272_88_88_41_2 2016 8 0 70005470 4431164403 = (70005470, 4431164403) := by decide +kernel
theorem hPK_m200_272_88_88_41_2 : pluckerUGFast 272 88 88 41 360 2 = (70005470, 4431164403) := by
  apply pluckerUGFast_of_chunk hMF_m200_272_88_88_41_2 hsB_m200_272_88_88_41_2 hML_m200_272_88_88_41_2 hRL_m200_272_88_88_41_2
  rw [show 88 + 360 = 40 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_0]
  rw [show 408 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_1]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_2]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_3]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_4]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_5]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_6]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_7]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_8]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_9]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m200_272_88_88_41_2_10]
  exact hPK_m200_272_88_88_41_2_11

private def cML_m170_231_74_74_37_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 778, 814, 849, 883, 916, 948, 979, 1009, 1038, 1066, 1093, 1119, 1144, 1168, 1191, 1213, 1234, 1254, 1273, 1291, 1308, 1324, 1339, 1353, 1366, 1378, 1389, 1399, 1408, 1416, 1423, 1429, 1434, 1438, 1441, 1443]
private def rIL_m170_231_74_74_37_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904, 951, 999, 1047, 1096, 1145, 1195, 1245, 1296, 1347, 1399]
private theorem hMF_m170_231_74_74_37_29 : cFastB 74 74 37 305 74 74 = 1444 := by decide +kernel
private theorem hsB_m170_231_74_74_37_29 : Nat.sqrt 1444 = 38 := by decide +kernel
private theorem hML_m170_231_74_74_37_29 : buildCMid 74 74 37 305 (nmin (231 + 1) 74) 0 = cML_m170_231_74_74_37_29 := by decide +kernel
private theorem hRL_m170_231_74_74_37_29 : buildRInf 29 1444 200 1 = rIL_m170_231_74_74_37_29 := by decide +kernel
theorem hTS_m170_231_74_74_37_29 : triStatsFast 231 74 74 37 = (281580, 37558079, 13498303) := by decide +kernel
private theorem hTR_m170_231_74_74_37_29_0 : triRankChunk 170 74 74 37 80 152 0 = 964983 := by decide +kernel
private theorem hTR_m170_231_74_74_37_29_1 : triRankChunk 170 74 74 37 80 72 964983 = 7872063 := by decide +kernel
private theorem hTR_m170_231_74_74_37_29_2 : triRankChunk 170 74 74 37 72 0 7872063 = 13908735 := by decide +kernel
theorem hTR_m170_231_74_74_37_29 : triRankFastB 170 231 74 74 37 = 13908735 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_m170_231_74_74_37_29_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_m170_231_74_74_37_29_1]
  exact hTR_m170_231_74_74_37_29_2
private theorem hPK_m170_231_74_74_37_29_0 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 339 0 0 = (1097551, 36228841) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_1 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 299 1097551 36228841 = (7394339, 272222503) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_2 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 259 7394339 272222503 = (14998843, 749802431) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_3 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 219 14998843 749802431 = (20293163, 1292790911) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_4 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 179 20293163 1292790911 = (23277083, 1716380935) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_5 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 139 23277083 1716380935 = (24080714, 1860318309) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_6 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 99 24080714 1860318309 = (24084840, 1861217814) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_7 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 59 24084840 1861217814 = (24084840, 1861217814) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_8 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 40 19 24084840 1861217814 = (24084840, 1861217814) := by decide +kernel
private theorem hPK_m170_231_74_74_37_29_9 : pluckerChunk 231 74 74 37 305 29 38 cML_m170_231_74_74_37_29 rIL_m170_231_74_74_37_29 1444 19 0 24084840 1861217814 = (24084840, 1861217814) := by decide +kernel
theorem hPK_m170_231_74_74_37_29 : pluckerUGFast 231 74 74 37 305 29 = (24084840, 1861217814) := by
  apply pluckerUGFast_of_chunk hMF_m170_231_74_74_37_29 hsB_m170_231_74_74_37_29 hML_m170_231_74_74_37_29 hRL_m170_231_74_74_37_29
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_m170_231_74_74_37_29_8]
  exact hPK_m170_231_74_74_37_29_9

private def cML_m168_228_73_73_34_77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_m168_228_73_73_34_77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387]
private theorem hMF_m168_228_73_73_34_77 : cFastB 73 73 34 301 73 73 = 1400 := by decide +kernel
private theorem hsB_m168_228_73_73_34_77 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_m168_228_73_73_34_77 : buildCMid 73 73 34 301 (nmin (228 + 1) 73) 0 = cML_m168_228_73_73_34_77 := by decide +kernel
private theorem hRL_m168_228_73_73_34_77 : buildRInf 77 1400 200 1 = rIL_m168_228_73_73_34_77 := by decide +kernel
theorem hTS_m168_228_73_73_34_77 : triStatsFast 228 73 73 34 = (269500, 35476700, 12714450) := by decide +kernel
private theorem hTR_m168_228_73_73_34_77_0 : triRankChunk 168 73 73 34 80 149 0 = 955110 := by decide +kernel
private theorem hTR_m168_228_73_73_34_77_1 : triRankChunk 168 73 73 34 80 69 955110 = 7746790 := by decide +kernel
private theorem hTR_m168_228_73_73_34_77_2 : triRankChunk 168 73 73 34 69 0 7746790 = 13180055 := by decide +kernel
theorem hTR_m168_228_73_73_34_77 : triRankFastB 168 228 73 73 34 = 13180055 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_77_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_77_1]
  exact hTR_m168_228_73_73_34_77_2
private theorem hPK_m168_228_73_73_34_77_0 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 334 0 0 = (794101, 64340050) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_1 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 294 794101 64340050 = (5089134, 432838251) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_2 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 254 5089134 432838251 = (9557921, 932683189) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_3 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 214 9557921 932683189 = (11787091, 1269284855) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_4 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 174 11787091 1269284855 = (12133602, 1333950088) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_5 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 134 12133602 1333950088 = (12133602, 1333950088) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_6 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 94 12133602 1333950088 = (12133602, 1333950088) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_7 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 54 12133602 1333950088 = (12133602, 1333950088) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_8 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 40 14 12133602 1333950088 = (12133602, 1333950088) := by decide +kernel
private theorem hPK_m168_228_73_73_34_77_9 : pluckerChunk 228 73 73 34 301 77 37 cML_m168_228_73_73_34_77 rIL_m168_228_73_73_34_77 1400 14 0 12133602 1333950088 = (12133602, 1333950088) := by decide +kernel
theorem hPK_m168_228_73_73_34_77 : pluckerUGFast 228 73 73 34 301 77 = (12133602, 1333950088) := by
  apply pluckerUGFast_of_chunk hMF_m168_228_73_73_34_77 hsB_m168_228_73_73_34_77 hML_m168_228_73_73_34_77 hRL_m168_228_73_73_34_77
  rw [show 73 + 301 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_77_8]
  exact hPK_m168_228_73_73_34_77_9

private def cML_m163_222_70_70_32_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_m163_222_70_70_32_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1199, 1258]
private theorem hMF_m163_222_70_70_32_38 : cFastB 70 70 32 292 70 70 = 1287 := by decide +kernel
private theorem hsB_m163_222_70_70_32_38 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_m163_222_70_70_32_38 : buildCMid 70 70 32 292 (nmin (222 + 1) 70) 0 = cML_m163_222_70_70_32_38 := by decide +kernel
private theorem hRL_m163_222_70_70_32_38 : buildRInf 38 1287 200 1 = rIL_m163_222_70_70_32_38 := by decide +kernel
theorem hTS_m163_222_70_70_32_38 : triStatsFast 222 70 70 32 = (241956, 30951492, 10935056) := by decide +kernel
private theorem hTR_m163_222_70_70_32_38_0 : triRankChunk 163 70 70 32 80 143 0 = 867745 := by decide +kernel
private theorem hTR_m163_222_70_70_32_38_1 : triRankChunk 163 70 70 32 80 63 867745 = 7184807 := by decide +kernel
private theorem hTR_m163_222_70_70_32_38_2 : triRankChunk 163 70 70 32 63 0 7184807 = 11459057 := by decide +kernel
theorem hTR_m163_222_70_70_32_38 : triRankFastB 163 222 70 70 32 = 11459057 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_70_70_32_38_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_70_70_32_38_1]
  exact hTR_m163_222_70_70_32_38_2
private theorem hPK_m163_222_70_70_32_38_0 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 322 0 0 = (990451, 41611498) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_1 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 282 990451 41611498 = (6407381, 298256953) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_2 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 242 6407381 298256953 = (12153441, 733427293) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_3 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 202 12153441 733427293 = (15840301, 1158784833) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_4 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 162 15840301 1158784833 = (17472057, 1410240101) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_5 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 122 17472057 1410240101 = (17616170, 1437480668) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_6 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 82 17616170 1437480668 = (17616170, 1437480668) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_7 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 42 17616170 1437480668 = (17616170, 1437480668) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_8 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 40 2 17616170 1437480668 = (17616170, 1437480668) := by decide +kernel
private theorem hPK_m163_222_70_70_32_38_9 : pluckerChunk 222 70 70 32 292 38 35 cML_m163_222_70_70_32_38 rIL_m163_222_70_70_32_38 1287 2 0 17616170 1437480668 = (17616170, 1437480668) := by decide +kernel
theorem hPK_m163_222_70_70_32_38 : pluckerUGFast 222 70 70 32 292 38 = (17616170, 1437480668) := by
  apply pluckerUGFast_of_chunk hMF_m163_222_70_70_32_38 hsB_m163_222_70_70_32_38 hML_m163_222_70_70_32_38 hRL_m163_222_70_70_32_38
  rw [show 70 + 292 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_70_70_32_38_8]
  exact hPK_m163_222_70_70_32_38_9

private def cML_m154_209_67_67_30_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_m154_209_67_67_30_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167]
private theorem hMF_m154_209_67_67_30_10 : cFastB 67 67 30 276 67 67 = 1178 := by decide +kernel
private theorem hsB_m154_209_67_67_30_10 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_m154_209_67_67_30_10 : buildCMid 67 67 30 276 (nmin (209 + 1) 67) 0 = cML_m154_209_67_67_30_10 := by decide +kernel
private theorem hRL_m154_209_67_67_30_10 : buildRInf 10 1178 200 1 = rIL_m154_209_67_67_30_10 := by decide +kernel
theorem hTS_m154_209_67_67_30_10 : triStatsFast 209 67 67 30 = (207917, 25091989, 8972640) := by decide +kernel
private theorem hTR_m154_209_67_67_30_10_0 : triRankChunk 154 67 67 30 80 130 0 = 882395 := by decide +kernel
private theorem hTR_m154_209_67_67_30_10_1 : triRankChunk 154 67 67 30 80 50 882395 = 6917924 := by decide +kernel
private theorem hTR_m154_209_67_67_30_10_2 : triRankChunk 154 67 67 30 50 0 6917924 = 9324293 := by decide +kernel
theorem hTR_m154_209_67_67_30_10 : triRankFastB 154 209 67 67 30 = 9324293 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_30_10_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_30_10_1]
  exact hTR_m154_209_67_67_30_10_2
private theorem hPK_m154_209_67_67_30_10_0 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 303 0 0 = (1079701, 15125955) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_1 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 263 1079701 15125955 = (6881433, 127613526) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_2 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 223 6881433 127613526 = (13046309, 404208539) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_3 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 183 13046309 404208539 = (17346669, 765016879) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_4 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 143 17346669 765016879 = (19762229, 1061794818) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_5 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 103 19762229 1061794818 = (20433639, 1168556289) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_6 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 63 20433639 1168556289 = (20442085, 1170191083) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_7 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 40 23 20442085 1170191083 = (20442085, 1170191083) := by decide +kernel
private theorem hPK_m154_209_67_67_30_10_8 : pluckerChunk 209 67 67 30 276 10 34 cML_m154_209_67_67_30_10 rIL_m154_209_67_67_30_10 1178 23 0 20442085 1170191083 = (20442085, 1170191083) := by decide +kernel
theorem hPK_m154_209_67_67_30_10 : pluckerUGFast 209 67 67 30 276 10 = (20442085, 1170191083) := by
  apply pluckerUGFast_of_chunk hMF_m154_209_67_67_30_10 hsB_m154_209_67_67_30_10 hML_m154_209_67_67_30_10 hRL_m154_209_67_67_30_10
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_10_7]
  exact hPK_m154_209_67_67_30_10_8

private def cML_m144_196_63_63_28_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_m144_196_63_63_28_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_m144_196_63_63_28_47 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem hsB_m144_196_63_63_28_47 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_m144_196_63_63_28_47 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_m144_196_63_63_28_47 := by decide +kernel
private theorem hRL_m144_196_63_63_28_47 : buildRInf 47 1044 200 1 = rIL_m144_196_63_63_28_47 := by decide +kernel
theorem hTS_m144_196_63_63_28_47 : triStatsFast 196 63 63 28 = (172782, 19561080, 7003906) := by decide +kernel
private theorem hTR_m144_196_63_63_28_47_0 : triRankChunk 144 63 63 28 80 117 0 = 825798 := by decide +kernel
private theorem hTR_m144_196_63_63_28_47_1 : triRankChunk 144 63 63 28 80 37 825798 = 6160630 := by decide +kernel
private theorem hTR_m144_196_63_63_28_47_2 : triRankChunk 144 63 63 28 37 0 6160630 = 7216615 := by decide +kernel
theorem hTR_m144_196_63_63_28_47 : triRankFastB 144 196 63 63 28 = 7216615 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_m144_196_63_63_28_47_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_m144_196_63_63_28_47_1]
  exact hTR_m144_196_63_63_28_47_2
private theorem hPK_m144_196_63_63_28_47_0 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 282 0 0 = (782201, 39910442) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_1 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 242 782201 39910442 = (4517534, 258322834) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_2 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 202 4517534 258322834 = (7602334, 537513634) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_3 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 162 7602334 537513634 = (9017649, 720339965) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_4 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 122 9017649 720339965 = (9157477, 743182528) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_5 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 82 9157477 743182528 = (9157477, 743182528) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_6 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 42 9157477 743182528 = (9157477, 743182528) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_7 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 40 2 9157477 743182528 = (9157477, 743182528) := by decide +kernel
private theorem hPK_m144_196_63_63_28_47_8 : pluckerChunk 196 63 63 28 259 47 32 cML_m144_196_63_63_28_47 rIL_m144_196_63_63_28_47 1044 2 0 9157477 743182528 = (9157477, 743182528) := by decide +kernel
theorem hPK_m144_196_63_63_28_47 : pluckerUGFast 196 63 63 28 259 47 = (9157477, 743182528) := by
  apply pluckerUGFast_of_chunk hMF_m144_196_63_63_28_47 hsB_m144_196_63_63_28_47 hML_m144_196_63_63_28_47 hRL_m144_196_63_63_28_47
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_47_7]
  exact hPK_m144_196_63_63_28_47_8

private def cML_m138_188_59_59_25_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_m138_188_59_59_25_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874]
private theorem hMF_m138_188_59_59_25_25 : cFastB 59 59 25 247 59 59 = 910 := by decide +kernel
private theorem hsB_m138_188_59_59_25_25 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem hML_m138_188_59_59_25_25 : buildCMid 59 59 25 247 (nmin (188 + 1) 59) 0 = cML_m138_188_59_59_25_25 := by decide +kernel
private theorem hRL_m138_188_59_59_25_25 : buildRInf 25 910 200 1 = rIL_m138_188_59_59_25_25 := by decide +kernel
theorem hTS_m138_188_59_59_25_25 : triStatsFast 188 59 59 25 = (145145, 15712515, 5485545) := by decide +kernel
private theorem hTR_m138_188_59_59_25_25_0 : triRankChunk 138 59 59 25 80 109 0 = 734479 := by decide +kernel
private theorem hTR_m138_188_59_59_25_25_1 : triRankChunk 138 59 59 25 80 29 734479 = 5305141 := by decide +kernel
private theorem hTR_m138_188_59_59_25_25_2 : triRankChunk 138 59 59 25 29 0 5305141 = 5829951 := by decide +kernel
theorem hTR_m138_188_59_59_25_25 : triRankFastB 138 188 59 59 25 = 5829951 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_25_25_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_25_25_1]
  exact hTR_m138_188_59_59_25_25_2
private theorem hPK_m138_188_59_59_25_25_0 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 40 266 0 0 = (865501, 25115466) := by decide +kernel
private theorem hPK_m138_188_59_59_25_25_1 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 40 226 865501 25115466 = (4749064, 172517330) := by decide +kernel
private theorem hPK_m138_188_59_59_25_25_2 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 40 186 4749064 172517330 = (7893584, 399156470) := by decide +kernel
private theorem hPK_m138_188_59_59_25_25_3 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 40 146 7893584 399156470 = (9582104, 586885204) := by decide +kernel
private theorem hPK_m138_188_59_59_25_25_4 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 40 106 9582104 586885204 = (9931037, 637927474) := by decide +kernel
private theorem hPK_m138_188_59_59_25_25_5 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 40 66 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem hPK_m138_188_59_59_25_25_6 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 40 26 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem hPK_m138_188_59_59_25_25_7 : pluckerChunk 188 59 59 25 247 25 30 cML_m138_188_59_59_25_25 rIL_m138_188_59_59_25_25 910 26 0 9931037 637927474 = (9931037, 637927474) := by decide +kernel
theorem hPK_m138_188_59_59_25_25 : pluckerUGFast 188 59 59 25 247 25 = (9931037, 637927474) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_59_59_25_25 hsB_m138_188_59_59_25_25 hML_m138_188_59_59_25_25 hRL_m138_188_59_59_25_25
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_25_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_25_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_25_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_25_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_25_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_25_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_25_25_6]
  exact hPK_m138_188_59_59_25_25_7

private def cML_m135_184_57_57_26_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m135_184_57_57_26_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852]
private theorem hMF_m135_184_57_57_26_16 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem hsB_m135_184_57_57_26_16 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m135_184_57_57_26_16 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_m135_184_57_57_26_16 := by decide +kernel
private theorem hRL_m135_184_57_57_26_16 : buildRInf 16 864 200 1 = rIL_m135_184_57_57_26_16 := by decide +kernel
theorem hTS_m135_184_57_57_26_16 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem hTR_m135_184_57_57_26_16_0 : triRankChunk 135 57 57 26 80 105 0 = 705315 := by decide +kernel
private theorem hTR_m135_184_57_57_26_16_1 : triRankChunk 135 57 57 26 80 25 705315 = 4979316 := by decide +kernel
private theorem hTR_m135_184_57_57_26_16_2 : triRankChunk 135 57 57 26 25 0 4979316 = 5321541 := by decide +kernel
theorem hTR_m135_184_57_57_26_16 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_16_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_16_1]
  exact hTR_m135_184_57_57_26_16_2
private theorem hPK_m135_184_57_57_26_16_0 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 40 258 0 0 = (895251, 17920152) := by decide +kernel
private theorem hPK_m135_184_57_57_26_16_1 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 40 218 895251 17920152 = (4826175, 132491841) := by decide +kernel
private theorem hPK_m135_184_57_57_26_16_2 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 40 178 4826175 132491841 = (8006895, 333960721) := by decide +kernel
private theorem hPK_m135_184_57_57_26_16_3 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 40 138 8006895 333960721 = (9805215, 518245601) := by decide +kernel
private theorem hPK_m135_184_57_57_26_16_4 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 40 98 9805215 518245601 = (10284291, 584509068) := by decide +kernel
private theorem hPK_m135_184_57_57_26_16_5 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 40 58 10284291 584509068 = (10285757, 584764871) := by decide +kernel
private theorem hPK_m135_184_57_57_26_16_6 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 40 18 10285757 584764871 = (10285757, 584764871) := by decide +kernel
private theorem hPK_m135_184_57_57_26_16_7 : pluckerChunk 184 57 57 26 241 16 29 cML_m135_184_57_57_26_16 rIL_m135_184_57_57_26_16 864 18 0 10285757 584764871 = (10285757, 584764871) := by decide +kernel
theorem hPK_m135_184_57_57_26_16 : pluckerUGFast 184 57 57 26 241 16 = (10285757, 584764871) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_57_57_26_16 hsB_m135_184_57_57_26_16 hML_m135_184_57_57_26_16 hRL_m135_184_57_57_26_16
  rw [show 57 + 241 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_16_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_16_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_16_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_16_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_16_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_16_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_16_6]
  exact hPK_m135_184_57_57_26_16_7

private def cML_m130_177_55_55_25_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_m130_177_55_55_25_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783]
private theorem hMF_m130_177_55_55_25_18 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem hsB_m130_177_55_55_25_18 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_m130_177_55_55_25_18 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_m130_177_55_55_25_18 := by decide +kernel
private theorem hRL_m130_177_55_55_25_18 : buildRInf 18 806 200 1 = rIL_m130_177_55_55_25_18 := by decide +kernel
theorem hTS_m130_177_55_55_25_18 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem hTR_m130_177_55_55_25_18_0 : triRankChunk 130 55 55 25 80 98 0 = 692798 := by decide +kernel
private theorem hTR_m130_177_55_55_25_18_1 : triRankChunk 130 55 55 25 80 18 692798 = 4468750 := by decide +kernel
private theorem hTR_m130_177_55_55_25_18_2 : triRankChunk 130 55 55 25 18 0 4468750 = 4602415 := by decide +kernel
theorem hTR_m130_177_55_55_25_18 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_18_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_18_1]
  exact hTR_m130_177_55_55_25_18_2
private theorem hPK_m130_177_55_55_25_18_0 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 40 247 0 0 = (841701, 18534003) := by decide +kernel
private theorem hPK_m130_177_55_55_25_18_1 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 40 207 841701 18534003 = (4318123, 130608060) := by decide +kernel
private theorem hPK_m130_177_55_55_25_18_2 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 40 167 4318123 130608060 = (6949963, 308584600) := by decide +kernel
private theorem hPK_m130_177_55_55_25_18_3 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 40 127 6949963 308584600 = (8292203, 451439414) := by decide +kernel
private theorem hPK_m130_177_55_55_25_18_4 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 40 87 8292203 451439414 = (8509888, 481992210) := by decide +kernel
private theorem hPK_m130_177_55_55_25_18_5 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 40 47 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem hPK_m130_177_55_55_25_18_6 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 40 7 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem hPK_m130_177_55_55_25_18_7 : pluckerChunk 177 55 55 25 232 18 28 cML_m130_177_55_55_25_18 rIL_m130_177_55_55_25_18 806 7 0 8509888 481992210 = (8509888, 481992210) := by decide +kernel
theorem hPK_m130_177_55_55_25_18 : pluckerUGFast 177 55 55 25 232 18 = (8509888, 481992210) := by
  apply pluckerUGFast_of_chunk hMF_m130_177_55_55_25_18 hsB_m130_177_55_55_25_18 hML_m130_177_55_55_25_18 hRL_m130_177_55_55_25_18
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_18_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_18_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_18_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_18_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_18_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_18_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_18_6]
  exact hPK_m130_177_55_55_25_18_7

private def cML_m125_171_53_53_24_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_m125_171_53_53_24_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem hMF_m125_171_53_53_24_17 : cFastB 53 53 24 224 53 53 = 750 := by decide +kernel
private theorem hsB_m125_171_53_53_24_17 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_m125_171_53_53_24_17 : buildCMid 53 53 24 224 (nmin (171 + 1) 53) 0 = cML_m125_171_53_53_24_17 := by decide +kernel
private theorem hRL_m125_171_53_53_24_17 : buildRInf 17 750 200 1 = rIL_m125_171_53_53_24_17 := by decide +kernel
theorem hTS_m125_171_53_53_24_17 : triStatsFast 171 53 53 24 = (109125, 10728500, 3727825) := by decide +kernel
private theorem hTR_m125_171_53_53_24_17_0 : triRankChunk 125 53 53 24 80 92 0 = 653633 := by decide +kernel
private theorem hTR_m125_171_53_53_24_17_1 : triRankChunk 125 53 53 24 80 12 653633 = 3916187 := by decide +kernel
private theorem hTR_m125_171_53_53_24_17_2 : triRankChunk 125 53 53 24 12 0 3916187 = 3958684 := by decide +kernel
theorem hTR_m125_171_53_53_24_17 : triRankFastB 125 171 53 53 24 = 3958684 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_m125_171_53_53_24_17_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_m125_171_53_53_24_17_1]
  exact hTR_m125_171_53_53_24_17_2
private theorem hPK_m125_171_53_53_24_17_0 : pluckerChunk 171 53 53 24 224 17 27 cML_m125_171_53_53_24_17 rIL_m125_171_53_53_24_17 750 40 237 0 0 = (811951, 17068357) := by decide +kernel
private theorem hPK_m125_171_53_53_24_17_1 : pluckerChunk 171 53 53 24 224 17 27 cML_m125_171_53_53_24_17 rIL_m125_171_53_53_24_17 750 40 197 811951 17068357 = (3971343, 118540367) := by decide +kernel
private theorem hPK_m125_171_53_53_24_17_2 : pluckerChunk 171 53 53 24 224 17 27 cML_m125_171_53_53_24_17 rIL_m125_171_53_53_24_17 750 40 157 3971343 118540367 = (6248263, 273899867) := by decide +kernel
private theorem hPK_m125_171_53_53_24_17_3 : pluckerChunk 171 53 53 24 224 17 27 cML_m125_171_53_53_24_17 rIL_m125_171_53_53_24_17 750 40 117 6248263 273899867 = (7325264, 388821495) := by decide +kernel
private theorem hPK_m125_171_53_53_24_17_4 : pluckerChunk 171 53 53 24 224 17 27 cML_m125_171_53_53_24_17 rIL_m125_171_53_53_24_17 750 40 77 7325264 388821495 = (7445488, 405625063) := by decide +kernel
private theorem hPK_m125_171_53_53_24_17_5 : pluckerChunk 171 53 53 24 224 17 27 cML_m125_171_53_53_24_17 rIL_m125_171_53_53_24_17 750 40 37 7445488 405625063 = (7445488, 405625063) := by decide +kernel
private theorem hPK_m125_171_53_53_24_17_6 : pluckerChunk 171 53 53 24 224 17 27 cML_m125_171_53_53_24_17 rIL_m125_171_53_53_24_17 750 37 0 7445488 405625063 = (7445488, 405625063) := by decide +kernel
theorem hPK_m125_171_53_53_24_17 : pluckerUGFast 171 53 53 24 224 17 = (7445488, 405625063) := by
  apply pluckerUGFast_of_chunk hMF_m125_171_53_53_24_17 hsB_m125_171_53_53_24_17 hML_m125_171_53_53_24_17 hRL_m125_171_53_53_24_17
  rw [show 53 + 224 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_17_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_17_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_17_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_17_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_17_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_m125_171_53_53_24_17_5]
  exact hPK_m125_171_53_53_24_17_6

private def cML_m109_149_45_45_18_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_m109_149_45_45_18_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_m109_149_45_45_18_16 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem hsB_m109_149_45_45_18_16 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem hML_m109_149_45_45_18_16 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_m109_149_45_45_18_16 := by decide +kernel
private theorem hRL_m109_149_45_45_18_16 : buildRInf 16 532 200 1 = rIL_m109_149_45_45_18_16 := by decide +kernel
theorem hTS_m109_149_45_45_18_16 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem hTR_m109_149_45_45_18_16_0 : triRankChunk 109 45 45 18 80 70 0 = 537336 := by decide +kernel
private theorem hTR_m109_149_45_45_18_16_1 : triRankChunk 109 45 45 18 70 0 537336 = 2161039 := by decide +kernel
theorem hTR_m109_149_45_45_18_16 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_m109_149_45_45_18_16_0]
  exact hTR_m109_149_45_45_18_16_1
private theorem hPK_m109_149_45_45_18_16_0 : pluckerChunk 149 45 45 18 194 16 23 cML_m109_149_45_45_18_16 rIL_m109_149_45_45_18_16 532 40 199 0 0 = (686640, 13756881) := by decide +kernel
private theorem hPK_m109_149_45_45_18_16_1 : pluckerChunk 149 45 45 18 194 16 23 cML_m109_149_45_45_18_16 rIL_m109_149_45_45_18_16 532 40 159 686640 13756881 = (2591715, 82065179) := by decide +kernel
private theorem hPK_m109_149_45_45_18_16_2 : pluckerChunk 149 45 45 18 194 16 23 cML_m109_149_45_45_18_16 rIL_m109_149_45_45_18_16 532 40 119 2591715 82065179 = (3680315, 162870099) := by decide +kernel
private theorem hPK_m109_149_45_45_18_16_3 : pluckerChunk 149 45 45 18 194 16 23 cML_m109_149_45_45_18_16 rIL_m109_149_45_45_18_16 532 40 79 3680315 162870099 = (3950435, 192341612) := by decide +kernel
private theorem hPK_m109_149_45_45_18_16_4 : pluckerChunk 149 45 45 18 194 16 23 cML_m109_149_45_45_18_16 rIL_m109_149_45_45_18_16 532 40 39 3950435 192341612 = (3950445, 192343087) := by decide +kernel
private theorem hPK_m109_149_45_45_18_16_5 : pluckerChunk 149 45 45 18 194 16 23 cML_m109_149_45_45_18_16 rIL_m109_149_45_45_18_16 532 39 0 3950445 192343087 = (3950445, 192343087) := by decide +kernel
theorem hPK_m109_149_45_45_18_16 : pluckerUGFast 149 45 45 18 194 16 = (3950445, 192343087) := by
  apply pluckerUGFast_of_chunk hMF_m109_149_45_45_18_16 hsB_m109_149_45_45_18_16 hML_m109_149_45_45_18_16 hRL_m109_149_45_45_18_16
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_16_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_16_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_16_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_16_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_16_4]
  exact hPK_m109_149_45_45_18_16_5

private def cML_m99_135_41_41_16_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_m99_135_41_41_16_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem hMF_m99_135_41_41_16_16 : cFastB 41 41 16 176 41 41 = 442 := by decide +kernel
private theorem hsB_m99_135_41_41_16_16 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem hML_m99_135_41_41_16_16 : buildCMid 41 41 16 176 (nmin (135 + 1) 41) 0 = cML_m99_135_41_41_16_16 := by decide +kernel
private theorem hRL_m99_135_41_41_16_16 : buildRInf 16 442 200 1 = rIL_m99_135_41_41_16_16 := by decide +kernel
theorem hTS_m99_135_41_41_16_16 : triStatsFast 135 41 41 16 = (51051, 3951480, 1325235) := by decide +kernel
private theorem hTR_m99_135_41_41_16_16_0 : triRankChunk 99 41 41 16 80 56 0 = 503332 := by decide +kernel
private theorem hTR_m99_135_41_41_16_16_1 : triRankChunk 99 41 41 16 56 0 503332 = 1482141 := by decide +kernel
theorem hTR_m99_135_41_41_16_16 : triRankFastB 99 135 41 41 16 = 1482141 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_m99_135_41_41_16_16_0]
  exact hTR_m99_135_41_41_16_16_1
private theorem hPK_m99_135_41_41_16_16_0 : pluckerChunk 135 41 41 16 176 16 21 cML_m99_135_41_41_16_16 rIL_m99_135_41_41_16_16 442 40 177 0 0 = (600096, 12055170) := by decide +kernel
private theorem hPK_m99_135_41_41_16_16_1 : pluckerChunk 135 41 41 16 176 16 21 cML_m99_135_41_41_16_16 rIL_m99_135_41_41_16_16 442 40 137 600096 12055170 = (1931008, 63567254) := by decide +kernel
private theorem hPK_m99_135_41_41_16_16_2 : pluckerChunk 135 41 41 16 176 16 21 cML_m99_135_41_41_16_16 rIL_m99_135_41_41_16_16 442 40 97 1931008 63567254 = (2556688, 111727498) := by decide +kernel
private theorem hPK_m99_135_41_41_16_16_3 : pluckerChunk 135 41 41 16 176 16 21 cML_m99_135_41_41_16_16 rIL_m99_135_41_41_16_16 442 40 57 2556688 111727498 = (2616844, 118274984) := by decide +kernel
private theorem hPK_m99_135_41_41_16_16_4 : pluckerChunk 135 41 41 16 176 16 21 cML_m99_135_41_41_16_16 rIL_m99_135_41_41_16_16 442 40 17 2616844 118274984 = (2616844, 118274984) := by decide +kernel
private theorem hPK_m99_135_41_41_16_16_5 : pluckerChunk 135 41 41 16 176 16 21 cML_m99_135_41_41_16_16 rIL_m99_135_41_41_16_16 442 17 0 2616844 118274984 = (2616844, 118274984) := by decide +kernel
theorem hPK_m99_135_41_41_16_16 : pluckerUGFast 135 41 41 16 176 16 = (2616844, 118274984) := by
  apply pluckerUGFast_of_chunk hMF_m99_135_41_41_16_16 hsB_m99_135_41_41_16_16 hML_m99_135_41_41_16_16 hRL_m99_135_41_41_16_16
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_16_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_16_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_16_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_16_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_16_4]
  exact hPK_m99_135_41_41_16_16_5

private def cML_m85_116_35_35_15_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_m85_116_35_35_15_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333]
private theorem hMF_m85_116_35_35_15_8 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem hsB_m85_116_35_35_15_8 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem hML_m85_116_35_35_15_8 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_m85_116_35_35_15_8 := by decide +kernel
private theorem hRL_m85_116_35_35_15_8 : buildRInf 8 336 200 1 = rIL_m85_116_35_35_15_8 := by decide +kernel
theorem hTS_m85_116_35_35_15_8 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem hTR_m85_116_35_35_15_8_0 : triRankChunk 85 35 35 15 80 37 0 = 442886 := by decide +kernel
private theorem hTR_m85_116_35_35_15_8_1 : triRankChunk 85 35 35 15 37 0 442886 = 834270 := by decide +kernel
theorem hTR_m85_116_35_35_15_8 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_m85_116_35_35_15_8_0]
  exact hTR_m85_116_35_35_15_8_1
private theorem hPK_m85_116_35_35_15_8_0 : pluckerChunk 116 35 35 15 151 8 18 cML_m85_116_35_35_15_8 rIL_m85_116_35_35_15_8 336 40 146 0 0 = (517641, 6438231) := by decide +kernel
private theorem hPK_m85_116_35_35_15_8_1 : pluckerChunk 116 35 35 15 151 8 18 cML_m85_116_35_35_15_8 rIL_m85_116_35_35_15_8 336 40 106 517641 6438231 = (1371597, 35510842) := by decide +kernel
private theorem hPK_m85_116_35_35_15_8_2 : pluckerChunk 116 35 35 15 151 8 18 cML_m85_116_35_35_15_8 rIL_m85_116_35_35_15_8 336 40 66 1371597 35510842 = (1689888, 58029590) := by decide +kernel
private theorem hPK_m85_116_35_35_15_8_3 : pluckerChunk 116 35 35 15 151 8 18 cML_m85_116_35_35_15_8 rIL_m85_116_35_35_15_8 336 40 26 1689888 58029590 = (1697224, 58773780) := by decide +kernel
private theorem hPK_m85_116_35_35_15_8_4 : pluckerChunk 116 35 35 15 151 8 18 cML_m85_116_35_35_15_8 rIL_m85_116_35_35_15_8 336 26 0 1697224 58773780 = (1697224, 58773780) := by decide +kernel
theorem hPK_m85_116_35_35_15_8 : pluckerUGFast 116 35 35 15 151 8 = (1697224, 58773780) := by
  apply pluckerUGFast_of_chunk hMF_m85_116_35_35_15_8 hsB_m85_116_35_35_15_8 hML_m85_116_35_35_15_8 hRL_m85_116_35_35_15_8
  rw [show 35 + 151 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_8_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_8_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_8_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m85_116_35_35_15_8_3]
  exact hPK_m85_116_35_35_15_8_4

private def cML_m79_108_33_33_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_m79_108_33_33_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285]
private theorem hMF_m79_108_33_33_14_14 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem hsB_m79_108_33_33_14_14 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem hML_m79_108_33_33_14_14 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_m79_108_33_33_14_14 := by decide +kernel
private theorem hRL_m79_108_33_33_14_14 : buildRInf 14 300 200 1 = rIL_m79_108_33_33_14_14 := by decide +kernel
theorem hTS_m79_108_33_33_14_14 : triStatsFast 108 33 33 14 = (27750, 1719650, 584750) := by decide +kernel
private theorem hTR_m79_108_33_33_14_14_0 : triRankChunk 79 33 33 14 80 29 0 = 419655 := by decide +kernel
private theorem hTR_m79_108_33_33_14_14_1 : triRankChunk 79 33 33 14 29 0 419655 = 641240 := by decide +kernel
theorem hTR_m79_108_33_33_14_14 : triRankFastB 79 108 33 33 14 = 641240 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m79_108_33_33_14_14_0]
  exact hTR_m79_108_33_33_14_14_1
private theorem hPK_m79_108_33_33_14_14_0 : pluckerChunk 108 33 33 14 141 14 17 cML_m79_108_33_33_14_14 rIL_m79_108_33_33_14_14 300 40 134 0 0 = (420590, 7978230) := by decide +kernel
private theorem hPK_m79_108_33_33_14_14_1 : pluckerChunk 108 33 33 14 141 14 17 cML_m79_108_33_33_14_14 rIL_m79_108_33_33_14_14 300 40 94 420590 7978230 = (989790, 32199830) := by decide +kernel
private theorem hPK_m79_108_33_33_14_14_2 : pluckerChunk 108 33 33 14 141 14 17 cML_m79_108_33_33_14_14 rIL_m79_108_33_33_14_14 300 40 54 989790 32199830 = (1106175, 41011980) := by decide +kernel
private theorem hPK_m79_108_33_33_14_14_3 : pluckerChunk 108 33 33 14 141 14 17 cML_m79_108_33_33_14_14 rIL_m79_108_33_33_14_14 300 40 14 1106175 41011980 = (1106175, 41011980) := by decide +kernel
private theorem hPK_m79_108_33_33_14_14_4 : pluckerChunk 108 33 33 14 141 14 17 cML_m79_108_33_33_14_14 rIL_m79_108_33_33_14_14 300 14 0 1106175 41011980 = (1106175, 41011980) := by decide +kernel
theorem hPK_m79_108_33_33_14_14 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := by
  apply pluckerUGFast_of_chunk hMF_m79_108_33_33_14_14 hsB_m79_108_33_33_14_14 hML_m79_108_33_33_14_14 hRL_m79_108_33_33_14_14
  rw [show 33 + 141 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_14_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_14_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_14_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_14_3]
  exact hPK_m79_108_33_33_14_14_4

private def cML_m71_97_29_29_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_m71_97_29_29_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem hMF_m71_97_29_29_12_12 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem hsB_m71_97_29_29_12_12 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_m71_97_29_29_12_12 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_m71_97_29_29_12_12 := by decide +kernel
private theorem hRL_m71_97_29_29_12_12 : buildRInf 12 234 200 1 = rIL_m71_97_29_29_12_12 := by decide +kernel
theorem hTS_m71_97_29_29_12_12 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem hTR_m71_97_29_29_12_12_0 : triRankChunk 71 29 29 12 80 18 0 = 343742 := by decide +kernel
private theorem hTR_m71_97_29_29_12_12_1 : triRankChunk 71 29 29 12 18 0 343742 = 408222 := by decide +kernel
theorem hTR_m71_97_29_29_12_12 : triRankFastB 71 97 29 29 12 = 408222 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m71_97_29_29_12_12_0]
  exact hTR_m71_97_29_29_12_12_1
private theorem hPK_m71_97_29_29_12_12_0 : pluckerChunk 97 29 29 12 126 12 15 cML_m71_97_29_29_12_12 rIL_m71_97_29_29_12_12 234 40 115 0 0 = (331115, 5975361) := by decide +kernel
private theorem hPK_m71_97_29_29_12_12_1 : pluckerChunk 97 29 29 12 126 12 15 cML_m71_97_29_29_12_12 rIL_m71_97_29_29_12_12 234 40 75 331115 5975361 = (676315, 20925301) := by decide +kernel
private theorem hPK_m71_97_29_29_12_12_2 : pluckerChunk 97 29 29 12 126 12 15 cML_m71_97_29_29_12_12 rIL_m71_97_29_29_12_12 234 40 35 676315 20925301 = (711798, 23554169) := by decide +kernel
private theorem hPK_m71_97_29_29_12_12_3 : pluckerChunk 97 29 29 12 126 12 15 cML_m71_97_29_29_12_12 rIL_m71_97_29_29_12_12 234 35 0 711798 23554169 = (711798, 23554169) := by decide +kernel
theorem hPK_m71_97_29_29_12_12 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := by
  apply pluckerUGFast_of_chunk hMF_m71_97_29_29_12_12 hsB_m71_97_29_29_12_12 hML_m71_97_29_29_12_12 hRL_m71_97_29_29_12_12
  rw [show 29 + 126 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_12_12_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_12_12_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_m71_97_29_29_12_12_2]
  exact hPK_m71_97_29_29_12_12_3

private def cML_m63_86_25_25_12_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_m63_86_25_25_12_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem hMF_m63_86_25_25_12_5 : cFastB 25 25 12 111 25 25 = 182 := by decide +kernel
private theorem hsB_m63_86_25_25_12_5 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem hML_m63_86_25_25_12_5 : buildCMid 25 25 12 111 (nmin (86 + 1) 25) 0 = cML_m63_86_25_25_12_5 := by decide +kernel
private theorem hRL_m63_86_25_25_12_5 : buildRInf 5 182 200 1 = rIL_m63_86_25_25_12_5 := by decide +kernel
theorem hTS_m63_86_25_25_12_5 : triStatsFast 86 25 25 12 = (13559, 665028, 218218) := by decide +kernel
private theorem hTR_m63_86_25_25_12_5_0 : triRankChunk 63 25 25 12 80 7 0 = 248247 := by decide +kernel
private theorem hTR_m63_86_25_25_12_5_1 : triRankChunk 63 25 25 12 7 0 248247 = 253161 := by decide +kernel
theorem hTR_m63_86_25_25_12_5 : triRankFastB 63 86 25 25 12 = 253161 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_m63_86_25_25_12_5_0]
  exact hTR_m63_86_25_25_12_5_1
private theorem hPK_m63_86_25_25_12_5_0 : pluckerChunk 86 25 25 12 111 5 13 cML_m63_86_25_25_12_5 rIL_m63_86_25_25_12_5 182 40 96 0 0 = (272425, 3199261) := by decide +kernel
private theorem hPK_m63_86_25_25_12_5_1 : pluckerChunk 86 25 25 12 111 5 13 cML_m63_86_25_25_12_5 rIL_m63_86_25_25_12_5 182 40 56 272425 3199261 = (511265, 12212721) := by decide +kernel
private theorem hPK_m63_86_25_25_12_5_2 : pluckerChunk 86 25 25 12 111 5 13 cML_m63_86_25_25_12_5 rIL_m63_86_25_25_12_5 182 40 16 511265 12212721 = (528265, 13359748) := by decide +kernel
private theorem hPK_m63_86_25_25_12_5_3 : pluckerChunk 86 25 25 12 111 5 13 cML_m63_86_25_25_12_5 rIL_m63_86_25_25_12_5 182 16 0 528265 13359748 = (528265, 13359748) := by decide +kernel
theorem hPK_m63_86_25_25_12_5 : pluckerUGFast 86 25 25 12 111 5 = (528265, 13359748) := by
  apply pluckerUGFast_of_chunk hMF_m63_86_25_25_12_5 hsB_m63_86_25_25_12_5 hML_m63_86_25_25_12_5 hRL_m63_86_25_25_12_5
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_5_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_5_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_12_5_2]
  exact hPK_m63_86_25_25_12_5_3

private def cML_m44_60_18_18_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_m44_60_18_18_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem hMF_m44_60_18_18_8_2 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_m44_60_18_18_8_2 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_m44_60_18_18_8_2 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_m44_60_18_18_8_2 := by decide +kernel
private theorem hRL_m44_60_18_18_8_2 : buildRInf 2 99 200 1 = rIL_m44_60_18_18_8_2 := by decide +kernel
theorem hTS_m44_60_18_18_8_2 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_m44_60_18_18_8_2_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
theorem hTR_m44_60_18_18_8_2 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_m44_60_18_18_8_2_0
private theorem hPK_m44_60_18_18_8_2_0 : pluckerChunk 60 18 18 8 78 2 9 cML_m44_60_18_18_8_2 rIL_m44_60_18_18_8_2 99 40 56 0 0 = (114669, 1195605) := by decide +kernel
private theorem hPK_m44_60_18_18_8_2_1 : pluckerChunk 60 18 18 8 78 2 9 cML_m44_60_18_18_8_2 rIL_m44_60_18_18_8_2 99 40 16 114669 1195605 = (153627, 2515396) := by decide +kernel
private theorem hPK_m44_60_18_18_8_2_2 : pluckerChunk 60 18 18 8 78 2 9 cML_m44_60_18_18_8_2 rIL_m44_60_18_18_8_2 99 16 0 153627 2515396 = (153627, 2515396) := by decide +kernel
theorem hPK_m44_60_18_18_8_2 : pluckerUGFast 60 18 18 8 78 2 = (153627, 2515396) := by
  apply pluckerUGFast_of_chunk hMF_m44_60_18_18_8_2 hsB_m44_60_18_18_8_2 hML_m44_60_18_18_8_2 hRL_m44_60_18_18_8_2
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m44_60_18_18_8_2_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m44_60_18_18_8_2_1]
  exact hPK_m44_60_18_18_8_2_2

end Koala7039
