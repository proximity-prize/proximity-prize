import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 66 31 277 66 66 = 1152 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 66 31 277 (nmin (211 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1152 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 211 66 66 31 = (206208, 25046112, 8801936) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 155 66 66 31 80 132 0 = 817858 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 155 66 66 31 80 52 817858 = 6668197 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 155 66 66 31 52 0 6668197 = 9308665 := by decide +kernel
private theorem hTR_o4 : triRankFastB 155 211 66 66 31 = 9308665 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 303 0 0 = (1127301, 9027261) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 263 1127301 9027261 = (7185115, 88010235) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 223 7185115 88010235 = (13791405, 318625753) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 183 13791405 318625753 = (18622725, 669893233) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 143 18622725 669893233 = (21610845, 1004005513) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 103 21610845 1004005513 = (22802480, 1181460811) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 63 22802480 1181460811 = (22901592, 1199442279) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 40 23 22901592 1199442279 = (22901592, 1199442279) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 211 66 66 31 277 4 33 cML_o4 rIL_o4 1152 23 0 22901592 1199442279 = (22901592, 1199442279) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 211 66 66 31 277 4 = (22901592, 1199442279) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 66 + 277 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1771 2220 1 ⟨155, 211, 66, 66, 31, 4, 230282⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 72 72 33 296 72 72 = 1360 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 33 296 (nmin (224 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1360 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 224 72 72 33 = (257040, 33259140, 11945475) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 165 72 72 33 80 145 0 = 947748 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 165 72 72 33 80 65 947748 = 7633906 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 165 72 72 33 65 0 7633906 = 12333840 := by decide +kernel
private theorem hTR_o5 : triRankFastB 165 224 72 72 33 = 12333840 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 328 0 0 = (1198701, 10795230) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 288 1198701 10795230 = (8063036, 102620831) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 248 8063036 102620831 = (16581524, 374635054) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 208 16581524 374635054 = (23072776, 818723464) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 168 23072776 818723464 = (27388496, 1283795864) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 128 27388496 1283795864 = (29537991, 1597465235) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 88 29537991 1597465235 = (29962291, 1674085351) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 48 29962291 1674085351 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 40 8 29962436 1674117132 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 224 72 72 33 296 5 36 cML_o5 rIL_o5 1360 8 0 29962436 1674117132 = (29962436, 1674117132) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 224 72 72 33 296 5 = (29962436, 1674117132) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1771 2220 1 ⟨165, 224, 72, 72, 33, 5, 46056⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497]
private theorem hMF_o6 : cFastB 76 76 35 312 76 76 = 1512 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 76 76 35 312 (nmin (236 + 1) 76) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1512 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 236 76 76 35 = (300888, 41029002, 14767746) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 174 76 76 35 80 157 0 = 1005705 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 174 76 76 35 80 77 1005705 = 8142852 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 174 76 76 35 77 0 8142852 = 15234762 := by decide +kernel
private theorem hTR_o6 : triRankFastB 174 236 76 76 35 = 15234762 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 348 0 0 = (1264151, 12646660) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 308 1264151 12646660 = (8703505, 117576761) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 268 8703505 117576761 = (18865358, 429021081) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 228 18865358 429021081 = (26826806, 956411806) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 188 26826806 956411806 = (32371366, 1542441006) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 148 32371366 1542441006 = (35497346, 1993949620) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 108 35497346 1993949620 = (36444516, 2165197175) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 68 36444516 2165197175 = (36472040, 2171108746) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 40 28 36472040 2171108746 = (36472040, 2171108746) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 236 76 76 35 312 6 38 cML_o6 rIL_o6 1512 28 0 36472040 2171108746 = (36472040, 2171108746) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 236 76 76 35 312 6 = (36472040, 2171108746) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 76 + 312 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1771 2220 1 ⟨174, 236, 76, 76, 35, 6, 7141⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 78 78 36 321 78 78 = 1591 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 78 78 36 321 (nmin (243 + 1) 78) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1591 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 243 78 78 36 = (326155, 45774661, 16435067) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 179 78 78 36 80 164 0 = 1015696 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 179 78 78 36 80 84 1015696 = 8313638 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 179 78 78 36 80 4 8313638 = 16971507 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 179 78 78 36 4 0 16971507 = 16975042 := by decide +kernel
private theorem hTR_o7 : triRankFastB 179 243 78 78 36 = 16975042 := by
  apply triRankFastB_of_chunk
  rw [show 243 + 1 = 80 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 164 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 359 0 0 = (1299851, 14302545) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 319 1299851 14302545 = (9012444, 130227913) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 279 9012444 130227913 = (20080605, 471199177) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 239 20080605 471199177 = (28846739, 1051673894) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 199 28846739 1051673894 = (35070479, 1709626334) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 159 35070479 1709626334 = (38748635, 2241808646) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 119 38748635 2241808646 = (40041600, 2476684260) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 79 40041600 2476684260 = (40117280, 2492979716) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 40 39 40117280 2492979716 = (40117280, 2492979716) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 243 78 78 36 321 7 39 cML_o7 rIL_o7 1591 39 0 40117280 2492979716 = (40117280, 2492979716) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 243 78 78 36 321 7 = (40117280, 2492979716) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 78 + 321 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1771 2220 1 ⟨179, 243, 78, 78, 36, 7, 45490⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044]
private theorem hMF_o8 : cFastB 89 88 42 363 88 89 = 2063 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2063 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 89 88 42 363 (nmin (274 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 2063 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 274 89 88 42 = (475566, 75372761, 27378488) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 202 89 88 42 80 195 0 = 1189937 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 202 89 88 42 80 115 1189937 = 9672497 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 202 89 88 42 80 35 9672497 = 26517064 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 202 89 88 42 35 0 26517064 = 27888469 := by decide +kernel
private theorem hTR_o8 : triRankFastB 202 274 89 88 42 = 27888469 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 80 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 195 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 412 0 0 = (1466451, 20529990) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 372 1466451 20529990 = (10288991, 179161440) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 332 10288991 179161440 = (26609231, 645467372) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 292 26609231 645467372 = (40571918, 1491707203) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 252 40571918 1491707203 = (51264538, 2559752103) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 212 51264538 2559752103 = (58656358, 3590269003) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 172 58656358 3590269003 = (62751439, 4320002156) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 132 62751439 4320002156 = (63973889, 4583047909) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 92 63973889 4583047909 = (64013432, 4592953625) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 52 64013432 4592953625 = (64013432, 4592953625) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 40 12 64013432 4592953625 = (64013432, 4592953625) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 274 89 88 42 363 10 45 cML_o8 rIL_o8 2063 12 0 64013432 4592953625 = (64013432, 4592953625) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 274 89 88 42 363 10 = (64013432, 4592953625) := by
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
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1771 2220 1 ⟨202, 274, 89, 88, 42, 10, 252951⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 66 66 31 273 66 66 = 1152 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 66 66 31 273 (nmin (207 + 1) 66) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1152 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 207 66 66 31 = (201600, 24080736, 8600272) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 152 66 66 31 80 128 0 = 850066 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 152 66 66 31 80 48 850066 = 6730056 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 152 66 66 31 48 0 6730056 = 8890395 := by decide +kernel
private theorem hTR_o9 : triRankFastB 152 207 66 66 31 = 8890395 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 299 0 0 = (1121351, 5615769) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 259 1121351 5615769 = (7153439, 64631634) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 219 7153439 64631634 = (13863973, 257777221) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 179 13863973 257777221 = (18860216, 582907434) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 139 18860216 582907434 = (22013496, 911445034) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 99 22013496 911445034 = (23360721, 1102042852) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 59 23360721 1102042852 = (23509736, 1127984685) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 40 19 23509736 1127984685 = (23509736, 1127984685) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 207 66 66 31 273 1 33 cML_o9 rIL_o9 1152 19 0 23509736 1127984685 = (23509736, 1127984685) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 207 66 66 31 273 1 = (23509736, 1127984685) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 66 + 273 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1771 2220 1 ⟨152, 207, 66, 66, 31, 1, 757⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_h0 : cFastB 22 22 10 94 22 22 = 143 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 22 22 10 94 (nmin (72 + 1) 22) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 143 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 72 22 22 10 = (8866, 366223, 124784) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 53 22 22 10 73 0 0 = 139355 := by decide +kernel
private theorem hTR_h0 : triRankFastB 53 72 22 22 10 = 139355 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 40 76 0 0 = (200585, 1525421) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 40 36 200585 1525421 = (340528, 6013770) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 36 0 340528 6013770 = (343696, 6205818) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 72 22 22 10 94 1 = (343696, 6205818) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 22 + 94 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1771 2220 2 ⟨53, 72, 22, 22, 10, 1, 89⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817]
private theorem hMF_h1 : cFastB 56 56 26 229 56 56 = 837 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 26 229 (nmin (173 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 837 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 173 56 56 26 = (122202, 12222432, 4414248) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 26 80 94 0 = 757182 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 26 80 14 757182 = 4428934 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 26 14 0 4428934 = 4494594 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 173 56 56 26 = 4494594 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 40 245 0 0 = (829801, 16612923) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 40 205 829801 16612923 = (4347563, 120552679) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 40 165 4347563 120552679 = (7045583, 293548259) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 40 125 7045583 293548259 = (8404408, 433294604) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 40 85 8404408 433294604 = (8616274, 462253434) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 40 45 8616274 462253434 = (8616274, 462253434) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 40 5 8616274 462253434 = (8616274, 462253434) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 173 56 56 26 229 16 28 cML_h1 rIL_h1 837 5 0 8616274 462253434 = (8616274, 462253434) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 173 56 56 26 229 16 = (8616274, 462253434) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 229 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1771 2220 2 ⟨127, 173, 56, 56, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
