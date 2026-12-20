import ProximityPrize.SubmissionLower.MiddleBanks7000Core

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w19GeometryArithmetic7045_0_0 : triRankChunk 194 85 85 41 70 195 0 = 727562 := by decide +kernel
private theorem w19GeometryArithmetic7045_0_1 : triRankChunk 194 85 85 41 70 125 727562 = 6051159 := by decide +kernel
private theorem w19GeometryArithmetic7045_0_2 : triRankChunk 194 85 85 41 70 55 6051159 = 19224304 := by decide +kernel
private theorem w19GeometryArithmetic7045_0_3 : triRankChunk 194 85 85 41 55 0 19224304 = 23619354 := by decide +kernel
theorem w19GeometryArithmetic7045_0 : triRankFastB 194 264 85 85 41 = 23619354 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 70 + 195 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_0_0]
  rw [show 195 = 70 + 125 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_0_1]
  rw [show 125 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_0_2]
  exact w19GeometryArithmetic7045_0_3

private def cML_w19GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1070, 1110, 1149, 1187, 1224, 1260, 1295, 1329, 1362, 1394, 1425, 1455, 1484, 1512, 1539, 1565, 1590, 1614, 1637, 1659, 1680, 1700, 1719, 1737, 1754, 1770, 1785, 1799, 1812, 1824, 1835, 1845, 1854, 1862, 1869, 1875, 1880, 1884, 1887, 1889]
private def rIL_w19GeometryArithmetic7045_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889]
private theorem cMF_w19GeometryArithmetic7045_1 : cFastB 85 85 41 349 85 85 = 1890 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_1 : Nat.sqrt 1890 = 43 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_1 : buildCMid 85 85 41 349 (nmin (264 + 1) 85) 0 = cML_w19GeometryArithmetic7045_1 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_1 : buildRInf 1 1890 200 1 = rIL_w19GeometryArithmetic7045_1 := by decide +kernel
private theorem w19GeometryArithmetic7045_1_0 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 408 0 0 = (435484, 1665684) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_1 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 382 435484 1665684 = (3060288, 18410379) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_2 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 356 3060288 18410379 = (9546329, 78670743) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_3 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 330 9546329 78670743 = (19576373, 221192341) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_4 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 304 19576373 221192341 = (29156149, 485042164) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_5 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 278 29156149 485042164 = (37716961, 894440111) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_6 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 252 37716961 894440111 = (45043425, 1427031972) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_7 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 226 45043425 1427031972 = (51092741, 2023071689) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_8 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 200 51092741 2023071689 = (55864417, 2616182298) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_9 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 174 55864417 2616182298 = (59358453, 3139926519) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_10 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 148 59358453 3139926519 = (61583484, 3529506435) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_11 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 122 61583484 3529506435 = (62662029, 3745024863) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_12 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 96 62662029 3745024863 = (62936810, 3806747597) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_13 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 70 62936810 3806747597 = (62941935, 3808030769) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_14 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 44 62941935 3808030769 = (62941935, 3808030769) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_15 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 26 18 62941935 3808030769 = (62941935, 3808030769) := by decide +kernel
private theorem w19GeometryArithmetic7045_1_16 : pluckerChunk 264 85 85 41 349 1 43 cML_w19GeometryArithmetic7045_1 rIL_w19GeometryArithmetic7045_1 1890 18 0 62941935 3808030769 = (62941935, 3808030769) := by decide +kernel
theorem w19GeometryArithmetic7045_1 : pluckerUGFast 264 85 85 41 349 1 = (62941935, 3808030769) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_1 root_w19GeometryArithmetic7045_1 cm_w19GeometryArithmetic7045_1 rl_w19GeometryArithmetic7045_1
  rw [show 85 + 349 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_0]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_1]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_2]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_3]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_4]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_5]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_6]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_7]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_8]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_9]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_10]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_11]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_12]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_13]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_14]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_1_15]
  exact w19GeometryArithmetic7045_1_16

private theorem w19GeometryArithmetic7045_2_0 : triRankChunk 323 143 143 67 70 370 0 = 1288406 := by decide +kernel
private theorem w19GeometryArithmetic7045_2_1 : triRankChunk 323 143 143 67 70 300 1288406 = 9961752 := by decide +kernel
private theorem w19GeometryArithmetic7045_2_2 : triRankChunk 323 143 143 67 70 230 9961752 = 34240453 := by decide +kernel
private theorem w19GeometryArithmetic7045_2_3 : triRankChunk 323 143 143 67 70 160 34240453 = 81435734 := by decide +kernel
private theorem w19GeometryArithmetic7045_2_4 : triRankChunk 323 143 143 67 70 90 81435734 = 148418254 := by decide +kernel
private theorem w19GeometryArithmetic7045_2_5 : triRankChunk 323 143 143 67 70 20 148418254 = 179530577 := by decide +kernel
private theorem w19GeometryArithmetic7045_2_6 : triRankChunk 323 143 143 67 20 0 179530577 = 180006052 := by decide +kernel
theorem w19GeometryArithmetic7045_2 : triRankFastB 323 439 143 143 67 = 180006052 := by
  apply triRankFastB_of_chunk
  rw [show 439 + 1 = 70 + 370 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_2_0]
  rw [show 370 = 70 + 300 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_2_1]
  rw [show 300 = 70 + 230 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_2_2]
  rw [show 230 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_2_3]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_2_4]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_2_5]
  exact w19GeometryArithmetic7045_2_6

private def cML_w19GeometryArithmetic7045_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3025, 3091, 3156, 3220, 3283, 3345, 3406, 3466, 3525, 3583, 3640, 3696, 3751, 3805, 3858, 3910, 3961, 4011, 4060, 4108, 4155, 4201, 4246, 4290, 4333, 4375, 4416, 4456, 4495, 4533, 4570, 4606, 4641, 4675, 4708, 4740, 4771, 4801, 4830, 4858, 4885, 4911, 4936, 4960, 4983, 5005, 5026, 5046, 5065, 5083, 5100, 5116, 5131, 5145, 5158, 5170, 5181, 5191, 5200, 5208, 5215, 5221, 5226, 5230, 5233, 5235]
private def rIL_w19GeometryArithmetic7045_3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206, 4272, 4338, 4405, 4472, 4540, 4608, 4677, 4746, 4816, 4886, 4957, 5028, 5100, 5172]
private theorem cMF_w19GeometryArithmetic7045_3 : cFastB 143 143 67 582 143 143 = 5236 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_3 : Nat.sqrt 5236 = 72 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_3 : buildCMid 143 143 67 582 (nmin (439 + 1) 143) 0 = cML_w19GeometryArithmetic7045_3 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_3 : buildRInf 7 5236 200 1 = rIL_w19GeometryArithmetic7045_3 := by decide +kernel
private theorem w19GeometryArithmetic7045_3_0 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 699 0 0 = (727685, 7146180) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_1 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 673 727685 7146180 = (5215545, 62569788) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_2 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 647 5215545 62569788 = (16620669, 235927596) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_3 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 621 16620669 235927596 = (37681251, 618375486) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_4 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 595 37681251 618375486 = (70716591, 1318497542) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_5 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 569 70716591 1318497542 = (115597804, 2456167955) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_6 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 543 115597804 2456167955 = (160743200, 4139501922) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_7 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 517 160743200 4139501922 = (203524046, 6462192329) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_8 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 491 203524046 6462192329 = (243379092, 9468555877) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_9 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 465 243379092 9468555877 = (279914170, 13106834979) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_10 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 439 279914170 13106834979 = (312942576, 17243091017) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_11 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 413 312942576 17243091017 = (342431516, 21700467863) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_12 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 387 342431516 21700467863 = (368380920, 26294922637) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_13 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 361 368380920 26294922637 = (390790788, 30842399467) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_14 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 335 390790788 30842399467 = (409661120, 35158842481) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_15 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 309 409661120 35158842481 = (424991916, 39060195807) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_16 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 283 424991916 39060195807 = (436783800, 42362587653) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_17 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 257 436783800 42362587653 = (445112471, 44906207481) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_18 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 231 445112471 44906207481 = (450303319, 46623049435) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_19 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 205 450303319 46623049435 = (452918776, 47555995245) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_20 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 179 452918776 47555995245 = (453749762, 47875385710) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_21 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 153 453749762 47875385710 = (453806390, 47898755859) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_22 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 127 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_23 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 101 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_24 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 75 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_25 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 49 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_26 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 26 23 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem w19GeometryArithmetic7045_3_27 : pluckerChunk 439 143 143 67 582 7 72 cML_w19GeometryArithmetic7045_3 rIL_w19GeometryArithmetic7045_3 5236 23 0 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
theorem w19GeometryArithmetic7045_3 : pluckerUGFast 439 143 143 67 582 7 = (453806390, 47898755859) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_3 root_w19GeometryArithmetic7045_3 cm_w19GeometryArithmetic7045_3 rl_w19GeometryArithmetic7045_3
  rw [show 143 + 582 = 26 + 699 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_0]
  rw [show 699 = 26 + 673 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_1]
  rw [show 673 = 26 + 647 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_2]
  rw [show 647 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_3]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_4]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_5]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_6]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_7]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_8]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_9]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_10]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_11]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_12]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_13]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_14]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_15]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_16]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_17]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_18]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_19]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_20]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_21]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_22]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_23]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_24]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_25]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_3_26]
  exact w19GeometryArithmetic7045_3_27

private theorem w19GeometryArithmetic7045_4_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem w19GeometryArithmetic7045_4_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem w19GeometryArithmetic7045_4_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem w19GeometryArithmetic7045_4_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem w19GeometryArithmetic7045_4_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem w19GeometryArithmetic7045_4_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem w19GeometryArithmetic7045_4_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem w19GeometryArithmetic7045_4_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
theorem w19GeometryArithmetic7045_4 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_4_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_4_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_4_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_4_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_4_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_4_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_4_6]
  exact w19GeometryArithmetic7045_4_7

private def cML_w19GeometryArithmetic7045_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_w19GeometryArithmetic7045_5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671]
private theorem cMF_w19GeometryArithmetic7045_5 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_5 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_5 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_w19GeometryArithmetic7045_5 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_5 : buildRInf 9 6715 200 1 = rIL_w19GeometryArithmetic7045_5 := by decide +kernel
private theorem w19GeometryArithmetic7045_5_0 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 796 0 0 = (826238, 9765832) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_1 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 770 826238 9765832 = (5942466, 83155713) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_2 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 744 5942466 83155713 = (19006689, 307661661) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_3 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 718 19006689 307661661 = (43258017, 795778305) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_4 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 692 43258017 795778305 = (81516666, 1680931922) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_5 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 666 81516666 1680931922 = (136183957, 3113410383) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_6 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 640 136183957 3113410383 = (203136670, 5248139448) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_7 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 614 203136670 5248139448 = (268223445, 8216972164) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_8 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 588 268223445 8216972164 = (330163109, 12136399334) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_9 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 562 330163109 12136399334 = (388319792, 17057285446) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_10 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 536 388319792 17057285446 = (442245029, 22914466057) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_11 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 510 442245029 22914466057 = (491697543, 29546926463) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_12 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 484 491697543 29546926463 = (536612010, 36735234564) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_13 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 458 536612010 36735234564 = (576987137, 44243627989) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_14 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 432 576987137 44243627989 = (612822924, 51836061058) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_15 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 406 612822924 51836061058 = (644119371, 59276488091) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_16 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 380 644119371 59276488091 = (670876478, 66328863408) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_17 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 354 670876478 66328863408 = (693094245, 72757141329) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_18 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 328 693094245 72757141329 = (710772711, 78325289044) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_19 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 302 710772711 78325289044 = (723960624, 82814576247) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_20 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 276 723960624 82814576247 = (732959380, 86106066851) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_21 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 250 732959380 86106066851 = (738322608, 88205632103) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_22 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 224 738322608 88205632103 = (740832440, 89255621315) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_23 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 198 740832440 89255621315 = (741499496, 89554023538) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_24 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 172 741499496 89554023538 = (741520240, 89563929811) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_25 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 146 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_26 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 120 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_27 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 94 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_28 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 68 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_29 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 42 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_30 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 26 16 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem w19GeometryArithmetic7045_5_31 : pluckerChunk 498 162 162 78 660 9 81 cML_w19GeometryArithmetic7045_5 rIL_w19GeometryArithmetic7045_5 6715 16 0 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
theorem w19GeometryArithmetic7045_5 : pluckerUGFast 498 162 162 78 660 9 = (741520240, 89563929811) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_5 root_w19GeometryArithmetic7045_5 cm_w19GeometryArithmetic7045_5 rl_w19GeometryArithmetic7045_5
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_5_30]
  exact w19GeometryArithmetic7045_5_31

end Koala7000.MiddleBanks

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private theorem w19GeometryArithmetic7045_6_0 : triRankChunk 367 163 163 78 70 430 0 = 1513554 := by decide +kernel
private theorem w19GeometryArithmetic7045_6_1 : triRankChunk 367 163 163 78 70 360 1513554 = 11345509 := by decide +kernel
private theorem w19GeometryArithmetic7045_6_2 : triRankChunk 367 163 163 78 70 290 11345509 = 38833387 := by decide +kernel
private theorem w19GeometryArithmetic7045_6_3 : triRankChunk 367 163 163 78 70 220 38833387 = 93148262 := by decide +kernel
private theorem w19GeometryArithmetic7045_6_4 : triRankChunk 367 163 163 78 70 150 93148262 = 179845517 := by decide +kernel
private theorem w19GeometryArithmetic7045_6_5 : triRankChunk 367 163 163 78 70 80 179845517 = 273710357 := by decide +kernel
private theorem w19GeometryArithmetic7045_6_6 : triRankChunk 367 163 163 78 70 10 273710357 = 300885154 := by decide +kernel
private theorem w19GeometryArithmetic7045_6_7 : triRankChunk 367 163 163 78 10 0 300885154 = 300964409 := by decide +kernel
theorem w19GeometryArithmetic7045_6 : triRankFastB 367 499 163 163 78 = 300964409 := by
  apply triRankFastB_of_chunk
  rw [show 499 + 1 = 70 + 430 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_6_0]
  rw [show 430 = 70 + 360 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_6_1]
  rw [show 360 = 70 + 290 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_6_2]
  rw [show 290 = 70 + 220 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_6_3]
  rw [show 220 = 70 + 150 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_6_4]
  rw [show 150 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_6_5]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_6_6]
  exact w19GeometryArithmetic7045_6_7

private def cML_w19GeometryArithmetic7045_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3713, 3791, 3868, 3944, 4019, 4093, 4166, 4238, 4309, 4379, 4448, 4516, 4583, 4649, 4714, 4778, 4841, 4903, 4964, 5024, 5083, 5141, 5198, 5254, 5309, 5363, 5416, 5468, 5519, 5569, 5618, 5666, 5713, 5759, 5804, 5848, 5891, 5933, 5974, 6014, 6053, 6091, 6128, 6164, 6199, 6233, 6266, 6298, 6329, 6359, 6388, 6416, 6443, 6469, 6494, 6518, 6541, 6563, 6584, 6604, 6623, 6641, 6658, 6674, 6689, 6703, 6716, 6728, 6739, 6749, 6758, 6766, 6773, 6779, 6784, 6788, 6791, 6793]
private def rIL_w19GeometryArithmetic7045_7 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299, 5372, 5446, 5520, 5595, 5670, 5746, 5822, 5899, 5976, 6054, 6132, 6211, 6290, 6370, 6450, 6531, 6612, 6694, 6776]
private theorem cMF_w19GeometryArithmetic7045_7 : cFastB 163 163 78 662 163 163 = 6794 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_7 : Nat.sqrt 6794 = 82 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_7 : buildCMid 163 163 78 662 (nmin (499 + 1) 163) 0 = cML_w19GeometryArithmetic7045_7 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_7 : buildRInf 4 6794 200 1 = rIL_w19GeometryArithmetic7045_7 := by decide +kernel
private theorem w19GeometryArithmetic7045_7_0 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 799 0 0 = (836612, 5705328) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_1 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 773 836612 5705328 = (6018984, 54129723) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_2 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 747 6018984 54129723 = (19257849, 215424282) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_3 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 721 19257849 215424282 = (43845045, 587294166) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_4 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 695 43845045 587294166 = (82653516, 1290927626) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_5 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 669 82653516 1290927626 = (138137311, 2466925960) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_6 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 643 138137311 2466925960 = (206773926, 4266174473) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_7 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 617 206773926 4266174473 = (274064305, 6827621155) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_8 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 591 274064305 6827621155 = (338557263, 10281419167) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_9 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 565 338557263 10281419167 = (399581860, 14723773324) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_10 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 539 399581860 14723773324 = (456553957, 20160306744) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_11 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 513 456553957 20160306744 = (509104357, 26480399224) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_12 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 487 509104357 26480399224 = (557080800, 33488166396) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_13 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 461 557080800 33488166396 = (600464504, 40949233139) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_14 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 435 600464504 40949233139 = (639255464, 48624777782) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_15 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 409 639255464 48624777782 = (673453680, 56275977637) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_16 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 383 673453680 56275977637 = (703059152, 63664010016) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_17 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 357 703059152 63664010016 = (728071880, 70550052231) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_18 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 331 728071880 70550052231 = (748491864, 76695281594) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_19 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 305 748491864 76695281594 = (764336203, 81866723219) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_20 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 279 764336203 81866723219 = (775781845, 85891621393) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_21 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 253 775781845 85891621393 = (783241791, 88704028711) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_22 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 227 783241791 88704028711 = (787357565, 90362636862) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_23 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 201 787357565 90362636862 = (788999179, 91069596677) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_24 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 175 788999179 91069596677 = (789265133, 91191890038) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_25 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 149 789265133 91191890038 = (789265151, 91191898981) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_26 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 123 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_27 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 97 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_28 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 71 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_29 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 45 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_30 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 26 19 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem w19GeometryArithmetic7045_7_31 : pluckerChunk 499 163 163 78 662 4 82 cML_w19GeometryArithmetic7045_7 rIL_w19GeometryArithmetic7045_7 6794 19 0 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
theorem w19GeometryArithmetic7045_7 : pluckerUGFast 499 163 163 78 662 4 = (789265151, 91191898981) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_7 root_w19GeometryArithmetic7045_7 cm_w19GeometryArithmetic7045_7 rl_w19GeometryArithmetic7045_7
  rw [show 163 + 662 = 26 + 799 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_0]
  rw [show 799 = 26 + 773 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_1]
  rw [show 773 = 26 + 747 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_2]
  rw [show 747 = 26 + 721 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_3]
  rw [show 721 = 26 + 695 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_4]
  rw [show 695 = 26 + 669 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_5]
  rw [show 669 = 26 + 643 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_6]
  rw [show 643 = 26 + 617 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_7]
  rw [show 617 = 26 + 591 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_8]
  rw [show 591 = 26 + 565 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_9]
  rw [show 565 = 26 + 539 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_10]
  rw [show 539 = 26 + 513 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_11]
  rw [show 513 = 26 + 487 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_12]
  rw [show 487 = 26 + 461 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_13]
  rw [show 461 = 26 + 435 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_14]
  rw [show 435 = 26 + 409 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_15]
  rw [show 409 = 26 + 383 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_16]
  rw [show 383 = 26 + 357 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_17]
  rw [show 357 = 26 + 331 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_18]
  rw [show 331 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_19]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_20]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_21]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_22]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_23]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_24]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_25]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_26]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_27]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_28]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_29]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_7_30]
  exact w19GeometryArithmetic7045_7_31

private theorem w19GeometryArithmetic7045_8_0 : triRankChunk 56 24 24 11 70 7 0 = 176102 := by decide +kernel
private theorem w19GeometryArithmetic7045_8_1 : triRankChunk 56 24 24 11 7 0 176102 = 180428 := by decide +kernel
theorem w19GeometryArithmetic7045_8 : triRankFastB 56 76 24 24 11 = 180428 := by
  apply triRankFastB_of_chunk
  rw [show 76 + 1 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_8_0]
  exact w19GeometryArithmetic7045_8_1

private def cML_w19GeometryArithmetic7045_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_w19GeometryArithmetic7045_9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160]
private theorem cMF_w19GeometryArithmetic7045_9 : cFastB 24 24 11 100 24 24 = 168 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_9 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_9 : buildCMid 24 24 11 100 (nmin (76 + 1) 24) 0 = cML_w19GeometryArithmetic7045_9 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_9 : buildRInf 2 168 200 1 = rIL_w19GeometryArithmetic7045_9 := by decide +kernel
private theorem w19GeometryArithmetic7045_9_0 : pluckerChunk 76 24 24 11 100 2 12 cML_w19GeometryArithmetic7045_9 rIL_w19GeometryArithmetic7045_9 168 26 98 0 0 = (107819, 527896) := by decide +kernel
private theorem w19GeometryArithmetic7045_9_1 : pluckerChunk 76 24 24 11 100 2 12 cML_w19GeometryArithmetic7045_9 rIL_w19GeometryArithmetic7045_9 168 26 72 107819 527896 = (317433, 3888383) := by decide +kernel
private theorem w19GeometryArithmetic7045_9_2 : pluckerChunk 76 24 24 11 100 2 12 cML_w19GeometryArithmetic7045_9 rIL_w19GeometryArithmetic7045_9 168 26 46 317433 3888383 = (415677, 7813551) := by decide +kernel
private theorem w19GeometryArithmetic7045_9_3 : pluckerChunk 76 24 24 11 100 2 12 cML_w19GeometryArithmetic7045_9 rIL_w19GeometryArithmetic7045_9 168 26 20 415677 7813551 = (425793, 8421145) := by decide +kernel
private theorem w19GeometryArithmetic7045_9_4 : pluckerChunk 76 24 24 11 100 2 12 cML_w19GeometryArithmetic7045_9 rIL_w19GeometryArithmetic7045_9 168 20 0 425793 8421145 = (425793, 8421145) := by decide +kernel
theorem w19GeometryArithmetic7045_9 : pluckerUGFast 76 24 24 11 100 2 = (425793, 8421145) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_9 root_w19GeometryArithmetic7045_9 cm_w19GeometryArithmetic7045_9 rl_w19GeometryArithmetic7045_9
  rw [show 24 + 100 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_9_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_9_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_9_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_9_3]
  exact w19GeometryArithmetic7045_9_4

private theorem w19GeometryArithmetic7045_10_0 : triRankChunk 158 69 69 33 70 146 0 = 599327 := by decide +kernel
private theorem w19GeometryArithmetic7045_10_1 : triRankChunk 158 69 69 33 70 76 599327 = 4940418 := by decide +kernel
private theorem w19GeometryArithmetic7045_10_2 : triRankChunk 158 69 69 33 70 6 4940418 = 10454400 := by decide +kernel
private theorem w19GeometryArithmetic7045_10_3 : triRankChunk 158 69 69 33 6 0 10454400 = 10463038 := by decide +kernel
theorem w19GeometryArithmetic7045_10 : triRankFastB 158 215 69 69 33 = 10463038 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 70 + 146 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_10_0]
  rw [show 146 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_10_1]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_10_2]
  exact w19GeometryArithmetic7045_10_3

private def cML_w19GeometryArithmetic7045_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_w19GeometryArithmetic7045_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_w19GeometryArithmetic7045_11 : cFastB 69 69 33 284 69 69 = 1258 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_11 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_11 : buildCMid 69 69 33 284 (nmin (215 + 1) 69) 0 = cML_w19GeometryArithmetic7045_11 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_11 : buildRInf 72 1258 200 1 = rIL_w19GeometryArithmetic7045_11 := by decide +kernel
private theorem w19GeometryArithmetic7045_11_0 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 327 0 0 = (228004, 17062688) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_1 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 301 228004 17062688 = (1529928, 117899547) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_2 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 275 1529928 117899547 = (4371232, 350608136) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_3 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 249 4371232 350608136 = (6964862, 615756487) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_4 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 223 6964862 615756487 = (8708084, 839313938) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_5 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 197 8708084 839313938 = (9602683, 977320959) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_6 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 171 9602683 977320959 = (9787894, 1010627832) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_7 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 145 9787894 1010627832 = (9787952, 1010640080) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_8 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 119 9787952 1010640080 = (9787952, 1010640080) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_9 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 93 9787952 1010640080 = (9787952, 1010640080) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_10 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 67 9787952 1010640080 = (9787952, 1010640080) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_11 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 41 9787952 1010640080 = (9787952, 1010640080) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_12 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 26 15 9787952 1010640080 = (9787952, 1010640080) := by decide +kernel
private theorem w19GeometryArithmetic7045_11_13 : pluckerChunk 215 69 69 33 284 72 35 cML_w19GeometryArithmetic7045_11 rIL_w19GeometryArithmetic7045_11 1258 15 0 9787952 1010640080 = (9787952, 1010640080) := by decide +kernel
theorem w19GeometryArithmetic7045_11 : pluckerUGFast 215 69 69 33 284 72 = (9787952, 1010640080) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_11 root_w19GeometryArithmetic7045_11 cm_w19GeometryArithmetic7045_11 rl_w19GeometryArithmetic7045_11
  rw [show 69 + 284 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_0]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_1]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_2]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_3]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_4]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_5]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_6]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_7]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_8]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_9]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_10]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_11]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_11_12]
  exact w19GeometryArithmetic7045_11_13

end Koala7000.MiddleBanks

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_w19GeometryArithmetic7045_12 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem cMF_w19GeometryArithmetic7045_12 : cFastB 69 69 33 284 69 69 = 1258 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_12 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_12 : buildCMid 69 69 33 284 (nmin (215 + 1) 69) 0 = cML_w19GeometryArithmetic7045_12 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_12 : buildRInf 4 1258 200 1 = rIL_w19GeometryArithmetic7045_12 := by decide +kernel
private theorem w19GeometryArithmetic7045_12_0 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 327 0 0 = (345576, 2359524) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_1 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 301 345576 2359524 = (2397132, 21642963) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_2 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 275 2397132 21642963 = (7151230, 82943218) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_3 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 249 7151230 82943218 = (12253599, 212649972) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_4 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 223 12253599 212649972 = (16622374, 419774140) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_5 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 197 16622374 419774140 = (20148988, 677069425) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_6 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 171 20148988 677069425 = (22825194, 941288978) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_7 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 145 22825194 941288978 = (24650992, 1168211583) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_8 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 119 24650992 1168211583 = (25639027, 1315677775) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_9 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 93 25639027 1315677775 = (25948479, 1369369632) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_10 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 67 25948479 1369369632 = (25963347, 1372299277) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_11 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 41 25963347 1372299277 = (25963347, 1372299277) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_12 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 26 15 25963347 1372299277 = (25963347, 1372299277) := by decide +kernel
private theorem w19GeometryArithmetic7045_12_13 : pluckerChunk 215 69 69 33 284 4 35 cML_w19GeometryArithmetic7045_12 rIL_w19GeometryArithmetic7045_12 1258 15 0 25963347 1372299277 = (25963347, 1372299277) := by decide +kernel
theorem w19GeometryArithmetic7045_12 : pluckerUGFast 215 69 69 33 284 4 = (25963347, 1372299277) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_12 root_w19GeometryArithmetic7045_12 cm_w19GeometryArithmetic7045_12 rl_w19GeometryArithmetic7045_12
  rw [show 69 + 284 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_0]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_1]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_2]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_3]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_4]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_5]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_6]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_7]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_8]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_9]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_10]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_11]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_12_12]
  exact w19GeometryArithmetic7045_12_13

private theorem w19GeometryArithmetic7045_13_0 : triRankChunk 150 65 65 31 70 135 0 = 561312 := by decide +kernel
private theorem w19GeometryArithmetic7045_13_1 : triRankChunk 150 65 65 31 70 65 561312 = 4616379 := by decide +kernel
private theorem w19GeometryArithmetic7045_13_2 : triRankChunk 150 65 65 31 65 0 4616379 = 8424939 := by decide +kernel
theorem w19GeometryArithmetic7045_13 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_13_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_13_1]
  exact w19GeometryArithmetic7045_13_2

private def cML_w19GeometryArithmetic7045_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_w19GeometryArithmetic7045_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_w19GeometryArithmetic7045_14 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_14 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_14 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_w19GeometryArithmetic7045_14 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_14 : buildRInf 45 1120 200 1 = rIL_w19GeometryArithmetic7045_14 := by decide +kernel
private theorem w19GeometryArithmetic7045_14_0 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 308 0 0 = (255668, 12229300) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_1 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 282 255668 12229300 = (1733976, 86787699) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_2 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 256 1733976 86787699 = (4834514, 261195243) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_3 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 230 4834514 261195243 = (7564800, 476053575) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_4 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 204 7564800 476053575 = (9537966, 682598459) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_5 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 178 9537966 682598459 = (10754012, 841459634) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_6 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 152 10754012 841459634 = (11230428, 915992854) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_7 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 126 11230428 915992854 = (11263624, 922016356) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_8 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 100 11263624 922016356 = (11263624, 922016356) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_9 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 74 11263624 922016356 = (11263624, 922016356) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_10 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 48 11263624 922016356 = (11263624, 922016356) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_11 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 26 22 11263624 922016356 = (11263624, 922016356) := by decide +kernel
private theorem w19GeometryArithmetic7045_14_12 : pluckerChunk 204 65 65 31 269 45 33 cML_w19GeometryArithmetic7045_14 rIL_w19GeometryArithmetic7045_14 1120 22 0 11263624 922016356 = (11263624, 922016356) := by decide +kernel
theorem w19GeometryArithmetic7045_14 : pluckerUGFast 204 65 65 31 269 45 = (11263624, 922016356) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_14 root_w19GeometryArithmetic7045_14 cm_w19GeometryArithmetic7045_14 rl_w19GeometryArithmetic7045_14
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_14_11]
  exact w19GeometryArithmetic7045_14_12

private def cML_w19GeometryArithmetic7045_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_w19GeometryArithmetic7045_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090]
private theorem cMF_w19GeometryArithmetic7045_15 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_15 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_15 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_w19GeometryArithmetic7045_15 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_15 : buildRInf 9 1120 200 1 = rIL_w19GeometryArithmetic7045_15 := by decide +kernel
private theorem w19GeometryArithmetic7045_15_0 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 308 0 0 = (317912, 3760588) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_1 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 282 317912 3760588 = (2193084, 30778143) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_2 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 256 2193084 30778143 = (6271721, 108527439) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_3 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 230 6271721 108527439 = (10211616, 254170209) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_4 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 204 10211616 254170209 = (13415591, 452874496) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_5 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 178 13415591 452874496 = (15862451, 667896966) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_6 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 152 15862451 667896966 = (17552191, 859867836) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_7 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 126 17552191 859867836 = (18486591, 989684838) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_8 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 100 18486591 989684838 = (18773436, 1036571850) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_9 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 74 18773436 1036571850 = (18785366, 1038803666) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_10 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 48 18785366 1038803666 = (18785366, 1038803666) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_11 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 26 22 18785366 1038803666 = (18785366, 1038803666) := by decide +kernel
private theorem w19GeometryArithmetic7045_15_12 : pluckerChunk 204 65 65 31 269 9 33 cML_w19GeometryArithmetic7045_15 rIL_w19GeometryArithmetic7045_15 1120 22 0 18785366 1038803666 = (18785366, 1038803666) := by decide +kernel
theorem w19GeometryArithmetic7045_15 : pluckerUGFast 204 65 65 31 269 9 = (18785366, 1038803666) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_15 root_w19GeometryArithmetic7045_15 cm_w19GeometryArithmetic7045_15 rl_w19GeometryArithmetic7045_15
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_15_11]
  exact w19GeometryArithmetic7045_15_12

private theorem w19GeometryArithmetic7045_16_0 : triRankChunk 137 59 59 28 70 117 0 = 516801 := by decide +kernel
private theorem w19GeometryArithmetic7045_16_1 : triRankChunk 137 59 59 28 70 47 516801 = 4127364 := by decide +kernel
private theorem w19GeometryArithmetic7045_16_2 : triRankChunk 137 59 59 28 47 0 4127364 = 5842979 := by decide +kernel
theorem w19GeometryArithmetic7045_16 : triRankFastB 137 186 59 59 28 = 5842979 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 70 + 117 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_16_0]
  rw [show 117 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_16_1]
  exact w19GeometryArithmetic7045_16_2

private def cML_w19GeometryArithmetic7045_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w19GeometryArithmetic7045_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_w19GeometryArithmetic7045_17 : cFastB 59 59 28 245 59 59 = 928 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_17 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_17 : buildCMid 59 59 28 245 (nmin (186 + 1) 59) 0 = cML_w19GeometryArithmetic7045_17 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_17 : buildRInf 36 928 200 1 = rIL_w19GeometryArithmetic7045_17 := by decide +kernel
private theorem w19GeometryArithmetic7045_17_0 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 278 0 0 = (240107, 9324307) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_1 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 252 240107 9324307 = (1619199, 66479541) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_2 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 226 1619199 66479541 = (4133529, 192546229) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_3 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 200 4133529 192546229 = (6122763, 341530077) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_4 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 174 6122763 341530077 = (7484669, 478839405) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_5 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 148 7484669 478839405 = (8219328, 571861494) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_6 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 122 8219328 571861494 = (8392033, 598026202) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_7 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 96 8392033 598026202 = (8392293, 598073033) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_8 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 70 8392293 598073033 = (8392293, 598073033) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_9 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 44 8392293 598073033 = (8392293, 598073033) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_10 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 26 18 8392293 598073033 = (8392293, 598073033) := by decide +kernel
private theorem w19GeometryArithmetic7045_17_11 : pluckerChunk 186 59 59 28 245 36 30 cML_w19GeometryArithmetic7045_17 rIL_w19GeometryArithmetic7045_17 928 18 0 8392293 598073033 = (8392293, 598073033) := by decide +kernel
theorem w19GeometryArithmetic7045_17 : pluckerUGFast 186 59 59 28 245 36 = (8392293, 598073033) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_17 root_w19GeometryArithmetic7045_17 cm_w19GeometryArithmetic7045_17 rl_w19GeometryArithmetic7045_17
  rw [show 59 + 245 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_17_10]
  exact w19GeometryArithmetic7045_17_11

end Koala7000.MiddleBanks

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_w19GeometryArithmetic7045_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922]
private theorem cMF_w19GeometryArithmetic7045_18 : cFastB 59 59 28 245 59 59 = 928 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_18 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_18 : buildCMid 59 59 28 245 (nmin (186 + 1) 59) 0 = cML_w19GeometryArithmetic7045_18 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_18 : buildRInf 12 928 200 1 = rIL_w19GeometryArithmetic7045_18 := by decide +kernel
private theorem w19GeometryArithmetic7045_18_0 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 278 0 0 = (281603, 4176451) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_1 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 252 281603 4176451 = (1925271, 32812701) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_2 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 226 1925271 32812701 = (5031879, 109803928) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_3 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 200 5031879 109803928 = (7677182, 235551409) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_4 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 174 7677182 235551409 = (9695900, 383707079) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_5 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 148 9695900 383707079 = (11087290, 521721397) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_6 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 122 11087290 521721397 = (11851608, 617006889) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_7 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 96 11851608 617006889 = (12062752, 648500800) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_8 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 70 12062752 648500800 = (12066972, 649231951) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_9 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 44 12066972 649231951 = (12066972, 649231951) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_10 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 26 18 12066972 649231951 = (12066972, 649231951) := by decide +kernel
private theorem w19GeometryArithmetic7045_18_11 : pluckerChunk 186 59 59 28 245 12 30 cML_w19GeometryArithmetic7045_18 rIL_w19GeometryArithmetic7045_18 928 18 0 12066972 649231951 = (12066972, 649231951) := by decide +kernel
theorem w19GeometryArithmetic7045_18 : pluckerUGFast 186 59 59 28 245 12 = (12066972, 649231951) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_18 root_w19GeometryArithmetic7045_18 cm_w19GeometryArithmetic7045_18 rl_w19GeometryArithmetic7045_18
  rw [show 59 + 245 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_18_10]
  exact w19GeometryArithmetic7045_18_11

private theorem w19GeometryArithmetic7045_19_0 : triRankChunk 136 58 58 29 70 116 0 = 492401 := by decide +kernel
private theorem w19GeometryArithmetic7045_19_1 : triRankChunk 136 58 58 29 70 46 492401 = 3990707 := by decide +kernel
private theorem w19GeometryArithmetic7045_19_2 : triRankChunk 136 58 58 29 46 0 3990707 = 5604591 := by decide +kernel
theorem w19GeometryArithmetic7045_19 : triRankFastB 136 185 58 58 29 = 5604591 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_19_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_19_1]
  exact w19GeometryArithmetic7045_19_2

private def cML_w19GeometryArithmetic7045_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 494, 522, 549, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_w19GeometryArithmetic7045_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861]
private theorem cMF_w19GeometryArithmetic7045_20 : cFastB 58 58 29 243 58 58 = 900 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_20 : Nat.sqrt 900 = 30 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_20 : buildCMid 58 58 29 243 (nmin (185 + 1) 58) 0 = cML_w19GeometryArithmetic7045_20 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_20 : buildRInf 30 900 200 1 = rIL_w19GeometryArithmetic7045_20 := by decide +kernel
private theorem w19GeometryArithmetic7045_20_0 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 275 0 0 = (248752, 8167340) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_1 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 249 248752 8167340 = (1682964, 58994187) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_2 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 223 1682964 58994187 = (4249501, 173691762) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_3 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 197 4249501 173691762 = (6287693, 315806020) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_4 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 171 6287693 315806020 = (7717485, 452569062) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_5 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 145 7717485 452569062 = (8538877, 552343836) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_6 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 119 8538877 552343836 = (8785084, 588441866) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_7 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 93 8785084 588441866 = (8788779, 589079148) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_8 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 67 8788779 589079148 = (8788779, 589079148) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_9 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 41 8788779 589079148 = (8788779, 589079148) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_10 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 26 15 8788779 589079148 = (8788779, 589079148) := by decide +kernel
private theorem w19GeometryArithmetic7045_20_11 : pluckerChunk 185 58 58 29 243 30 30 cML_w19GeometryArithmetic7045_20 rIL_w19GeometryArithmetic7045_20 900 15 0 8788779 589079148 = (8788779, 589079148) := by decide +kernel
theorem w19GeometryArithmetic7045_20 : pluckerUGFast 185 58 58 29 243 30 = (8788779, 589079148) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_20 root_w19GeometryArithmetic7045_20 cm_w19GeometryArithmetic7045_20 rl_w19GeometryArithmetic7045_20
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_20_10]
  exact w19GeometryArithmetic7045_20_11

private def cML_w19GeometryArithmetic7045_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 494, 522, 549, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_w19GeometryArithmetic7045_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem cMF_w19GeometryArithmetic7045_21 : cFastB 58 58 29 243 58 58 = 900 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_21 : Nat.sqrt 900 = 30 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_21 : buildCMid 58 58 29 243 (nmin (185 + 1) 58) 0 = cML_w19GeometryArithmetic7045_21 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_21 : buildRInf 16 900 200 1 = rIL_w19GeometryArithmetic7045_21 := by decide +kernel
private theorem w19GeometryArithmetic7045_21_0 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 275 0 0 = (272958, 5140218) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_1 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 249 272958 5140218 = (1861506, 39176655) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_2 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 223 1861506 39176655 = (4766091, 125949020) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_3 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 197 4766091 125949020 = (7167550, 255891711) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_4 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 171 7167550 255891711 = (8960614, 399372893) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_5 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 145 8960614 399372893 = (10145278, 524756203) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_6 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 119 10145278 524756203 = (10723327, 600646442) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_7 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 93 10723327 600646442 = (10823370, 616183696) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_8 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 67 10823370 616183696 = (10823370, 616183696) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_9 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 41 10823370 616183696 = (10823370, 616183696) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_10 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 26 15 10823370 616183696 = (10823370, 616183696) := by decide +kernel
private theorem w19GeometryArithmetic7045_21_11 : pluckerChunk 185 58 58 29 243 16 30 cML_w19GeometryArithmetic7045_21 rIL_w19GeometryArithmetic7045_21 900 15 0 10823370 616183696 = (10823370, 616183696) := by decide +kernel
theorem w19GeometryArithmetic7045_21 : pluckerUGFast 185 58 58 29 243 16 = (10823370, 616183696) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_21 root_w19GeometryArithmetic7045_21 cm_w19GeometryArithmetic7045_21 rl_w19GeometryArithmetic7045_21
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_21_10]
  exact w19GeometryArithmetic7045_21_11

private theorem w19GeometryArithmetic7045_22_0 : triRankChunk 133 56 56 27 70 113 0 = 443021 := by decide +kernel
private theorem w19GeometryArithmetic7045_22_1 : triRankChunk 133 56 56 27 70 43 443021 = 3694093 := by decide +kernel
private theorem w19GeometryArithmetic7045_22_2 : triRankChunk 133 56 56 27 43 0 3694093 = 5027348 := by decide +kernel
theorem w19GeometryArithmetic7045_22 : triRankFastB 133 182 56 56 27 = 5027348 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 70 + 113 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_22_0]
  rw [show 113 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_22_1]
  exact w19GeometryArithmetic7045_22_2

private def cML_w19GeometryArithmetic7045_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_w19GeometryArithmetic7045_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802]
private theorem cMF_w19GeometryArithmetic7045_23 : cFastB 56 56 27 238 56 56 = 840 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_23 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_23 : buildCMid 56 56 27 238 (nmin (182 + 1) 56) 0 = cML_w19GeometryArithmetic7045_23 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_23 : buildRInf 27 840 200 1 = rIL_w19GeometryArithmetic7045_23 := by decide +kernel
private theorem w19GeometryArithmetic7045_23_0 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 268 0 0 = (248752, 7421084) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_1 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 242 248752 7421084 = (1682964, 53945295) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_2 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 216 1682964 53945295 = (4100247, 157740677) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_3 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 190 4100247 157740677 = (5986131, 286816975) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_4 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 164 5986131 286816975 = (7304175, 411180201) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_5 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 138 7304175 411180201 = (8054379, 501302423) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_6 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 112 8054379 501302423 = (8269958, 532575970) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_7 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 86 8269958 532575970 = (8272272, 532971722) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_8 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 60 8272272 532971722 = (8272272, 532971722) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_9 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 34 8272272 532971722 = (8272272, 532971722) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_10 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 26 8 8272272 532971722 = (8272272, 532971722) := by decide +kernel
private theorem w19GeometryArithmetic7045_23_11 : pluckerChunk 182 56 56 27 238 27 28 cML_w19GeometryArithmetic7045_23 rIL_w19GeometryArithmetic7045_23 840 8 0 8272272 532971722 = (8272272, 532971722) := by decide +kernel
theorem w19GeometryArithmetic7045_23 : pluckerUGFast 182 56 56 27 238 27 = (8272272, 532971722) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_23 root_w19GeometryArithmetic7045_23 cm_w19GeometryArithmetic7045_23 rl_w19GeometryArithmetic7045_23
  rw [show 56 + 238 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_23_10]
  exact w19GeometryArithmetic7045_23_11

end Koala7000.MiddleBanks

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_w19GeometryArithmetic7045_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem cMF_w19GeometryArithmetic7045_24 : cFastB 56 56 27 238 56 56 = 840 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_24 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_24 : buildCMid 56 56 27 238 (nmin (182 + 1) 56) 0 = cML_w19GeometryArithmetic7045_24 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_24 : buildRInf 19 840 200 1 = rIL_w19GeometryArithmetic7045_24 := by decide +kernel
private theorem w19GeometryArithmetic7045_24_0 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 268 0 0 = (262584, 5732796) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_1 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 242 262584 5732796 = (1784988, 42927063) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_2 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 216 1784988 42927063 = (4384215, 132614649) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_3 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 190 4384215 132614649 = (6458937, 256598717) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_4 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 164 6458937 256598717 = (7965819, 385689289) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_5 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 138 7965819 385689289 = (8904861, 490358685) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_6 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 112 8904861 490358685 = (9284208, 542225039) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_7 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 86 9284208 542225039 = (9313668, 546951516) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_8 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 60 9313668 546951516 = (9313668, 546951516) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_9 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 34 9313668 546951516 = (9313668, 546951516) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_10 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 26 8 9313668 546951516 = (9313668, 546951516) := by decide +kernel
private theorem w19GeometryArithmetic7045_24_11 : pluckerChunk 182 56 56 27 238 19 28 cML_w19GeometryArithmetic7045_24 rIL_w19GeometryArithmetic7045_24 840 8 0 9313668 546951516 = (9313668, 546951516) := by decide +kernel
theorem w19GeometryArithmetic7045_24 : pluckerUGFast 182 56 56 27 238 19 = (9313668, 546951516) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_24 root_w19GeometryArithmetic7045_24 cm_w19GeometryArithmetic7045_24 rl_w19GeometryArithmetic7045_24
  rw [show 56 + 238 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_24_10]
  exact w19GeometryArithmetic7045_24_11

private theorem w19GeometryArithmetic7045_25_0 : triRankChunk 138 57 57 22 70 120 0 = 406452 := by decide +kernel
private theorem w19GeometryArithmetic7045_25_1 : triRankChunk 138 57 57 22 70 50 406452 = 3536305 := by decide +kernel
private theorem w19GeometryArithmetic7045_25_2 : triRankChunk 138 57 57 22 50 0 3536305 = 5373313 := by decide +kernel
theorem w19GeometryArithmetic7045_25 : triRankFastB 138 189 57 57 22 = 5373313 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_25_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_25_1]
  exact w19GeometryArithmetic7045_25_2

private def cML_w19GeometryArithmetic7045_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 597, 618, 638, 657, 675, 692, 708, 723, 737, 750, 762, 773, 783, 792, 800, 807, 813, 818, 822, 825, 827]
private def rIL_w19GeometryArithmetic7045_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796]
private theorem cMF_w19GeometryArithmetic7045_26 : cFastB 57 57 22 246 57 57 = 828 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_26 : Nat.sqrt 828 = 28 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_26 : buildCMid 57 57 22 246 (nmin (189 + 1) 57) 0 = cML_w19GeometryArithmetic7045_26 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_26 : buildRInf 26 828 200 1 = rIL_w19GeometryArithmetic7045_26 := by decide +kernel
private theorem w19GeometryArithmetic7045_26_0 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 277 0 0 = (262584, 7570884) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_1 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 251 262584 7570884 = (1780023, 55323910) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_2 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 225 1780023 55323910 = (4319464, 161559153) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_3 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 199 4319464 161559153 = (6347698, 297778171) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_4 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 173 6347698 297778171 = (7816204, 434516357) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_5 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 147 7816204 434516357 = (8724982, 542667855) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_6 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 121 8724982 542667855 = (9082177, 594303591) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_7 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 95 9082177 594303591 = (9104192, 598022458) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_8 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 69 9104192 598022458 = (9104192, 598022458) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_9 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 43 9104192 598022458 = (9104192, 598022458) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_10 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 26 17 9104192 598022458 = (9104192, 598022458) := by decide +kernel
private theorem w19GeometryArithmetic7045_26_11 : pluckerChunk 189 57 57 22 246 26 28 cML_w19GeometryArithmetic7045_26 rIL_w19GeometryArithmetic7045_26 828 17 0 9104192 598022458 = (9104192, 598022458) := by decide +kernel
theorem w19GeometryArithmetic7045_26 : pluckerUGFast 189 57 57 22 246 26 = (9104192, 598022458) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_26 root_w19GeometryArithmetic7045_26 cm_w19GeometryArithmetic7045_26 rl_w19GeometryArithmetic7045_26
  rw [show 57 + 246 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_26_10]
  exact w19GeometryArithmetic7045_26_11

private def cML_w19GeometryArithmetic7045_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 597, 618, 638, 657, 675, 692, 708, 723, 737, 750, 762, 773, 783, 792, 800, 807, 813, 818, 822, 825, 827]
private def rIL_w19GeometryArithmetic7045_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801]
private theorem cMF_w19GeometryArithmetic7045_27 : cFastB 57 57 22 246 57 57 = 828 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_27 : Nat.sqrt 828 = 28 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_27 : buildCMid 57 57 22 246 (nmin (189 + 1) 57) 0 = cML_w19GeometryArithmetic7045_27 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_27 : buildRInf 22 828 200 1 = rIL_w19GeometryArithmetic7045_27 := by decide +kernel
private theorem w19GeometryArithmetic7045_27_0 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 277 0 0 = (269500, 6692160) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_1 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 251 269500 6692160 = (1830899, 49577534) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_2 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 225 1830899 49577534 = (4458366, 148577112) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_3 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 199 4458366 148577112 = (6577678, 281914810) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_4 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 173 6577678 281914810 = (8137262, 420507732) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_5 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 147 8137262 420507732 = (9137118, 535250022) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_6 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 121 9137118 535250022 = (9580410, 597477645) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_7 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 95 9580410 597477645 = (9627714, 605259287) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_8 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 69 9627714 605259287 = (9627714, 605259287) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_9 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 43 9627714 605259287 = (9627714, 605259287) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_10 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 26 17 9627714 605259287 = (9627714, 605259287) := by decide +kernel
private theorem w19GeometryArithmetic7045_27_11 : pluckerChunk 189 57 57 22 246 22 28 cML_w19GeometryArithmetic7045_27 rIL_w19GeometryArithmetic7045_27 828 17 0 9627714 605259287 = (9627714, 605259287) := by decide +kernel
theorem w19GeometryArithmetic7045_27 : pluckerUGFast 189 57 57 22 246 22 = (9627714, 605259287) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_27 root_w19GeometryArithmetic7045_27 cm_w19GeometryArithmetic7045_27 rl_w19GeometryArithmetic7045_27
  rw [show 57 + 246 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_27_10]
  exact w19GeometryArithmetic7045_27_11

private theorem w19GeometryArithmetic7045_28_0 : triRankChunk 109 45 45 18 70 80 0 = 352560 := by decide +kernel
private theorem w19GeometryArithmetic7045_28_1 : triRankChunk 109 45 45 18 70 10 352560 = 2138544 := by decide +kernel
private theorem w19GeometryArithmetic7045_28_2 : triRankChunk 109 45 45 18 10 0 2138544 = 2161039 := by decide +kernel
theorem w19GeometryArithmetic7045_28 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_28_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_28_1]
  exact w19GeometryArithmetic7045_28_2

private def cML_w19GeometryArithmetic7045_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w19GeometryArithmetic7045_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem cMF_w19GeometryArithmetic7045_29 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_29 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_29 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w19GeometryArithmetic7045_29 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_29 : buildRInf 16 532 200 1 = rIL_w19GeometryArithmetic7045_29 := by decide +kernel
private theorem w19GeometryArithmetic7045_29_0 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 213 0 0 = (210714, 3969174) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_1 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 187 210714 3969174 = (1323262, 28949364) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_2 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 161 1323262 28949364 = (2514941, 77789845) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_3 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 135 2514941 77789845 = (3347019, 133393315) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_4 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 109 3347019 133393315 = (3819465, 177061329) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_5 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 83 3819465 177061329 = (3949699, 192237699) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_6 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 57 3949699 192237699 = (3950445, 192343087) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_7 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 31 3950445 192343087 = (3950445, 192343087) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_8 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 26 5 3950445 192343087 = (3950445, 192343087) := by decide +kernel
private theorem w19GeometryArithmetic7045_29_9 : pluckerChunk 149 45 45 18 194 16 23 cML_w19GeometryArithmetic7045_29 rIL_w19GeometryArithmetic7045_29 532 5 0 3950445 192343087 = (3950445, 192343087) := by decide +kernel
theorem w19GeometryArithmetic7045_29 : pluckerUGFast 149 45 45 18 194 16 = (3950445, 192343087) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_29 root_w19GeometryArithmetic7045_29 cm_w19GeometryArithmetic7045_29 rl_w19GeometryArithmetic7045_29
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_29_8]
  exact w19GeometryArithmetic7045_29_9

end Koala7000.MiddleBanks

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_w19GeometryArithmetic7045_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w19GeometryArithmetic7045_30 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_30 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_30 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_w19GeometryArithmetic7045_30 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_30 : buildRInf 18 532 200 1 = rIL_w19GeometryArithmetic7045_30 := by decide +kernel
private theorem w19GeometryArithmetic7045_30_0 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 213 0 0 = (207256, 4318628) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_1 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 187 207256 4318628 = (1298832, 31047040) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_2 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 161 1298832 31047040 = (2460017, 81204676) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_3 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 135 2460017 81204676 = (3261571, 136540398) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_4 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 109 3261571 136540398 = (3703493, 178353395) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_5 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 83 3703493 178353395 = (3810127, 190983224) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_6 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 57 3810127 190983224 = (3810222, 190996991) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_7 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 31 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_8 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 26 5 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem w19GeometryArithmetic7045_30_9 : pluckerChunk 149 45 45 18 194 18 23 cML_w19GeometryArithmetic7045_30 rIL_w19GeometryArithmetic7045_30 532 5 0 3810222 190996991 = (3810222, 190996991) := by decide +kernel
theorem w19GeometryArithmetic7045_30 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_30 root_w19GeometryArithmetic7045_30 cm_w19GeometryArithmetic7045_30 rl_w19GeometryArithmetic7045_30
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_30_8]
  exact w19GeometryArithmetic7045_30_9

private theorem w19GeometryArithmetic7045_31_0 : triRankChunk 73 30 30 12 70 31 0 = 249323 := by decide +kernel
private theorem w19GeometryArithmetic7045_31_1 : triRankChunk 73 30 30 12 31 0 249323 = 454333 := by decide +kernel
theorem w19GeometryArithmetic7045_31 : triRankFastB 73 100 30 30 12 = 454333 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_31_0]
  exact w19GeometryArithmetic7045_31_1

private def cML_w19GeometryArithmetic7045_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w19GeometryArithmetic7045_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem cMF_w19GeometryArithmetic7045_32 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_32 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_32 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_w19GeometryArithmetic7045_32 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_32 : buildRInf 6 247 200 1 = rIL_w19GeometryArithmetic7045_32 := by decide +kernel
private theorem w19GeometryArithmetic7045_32_0 : pluckerChunk 100 30 30 12 130 6 15 cML_w19GeometryArithmetic7045_32 rIL_w19GeometryArithmetic7045_32 247 26 134 0 0 = (143283, 1267713) := by decide +kernel
private theorem w19GeometryArithmetic7045_32_1 : pluckerChunk 100 30 30 12 130 6 15 cML_w19GeometryArithmetic7045_32 rIL_w19GeometryArithmetic7045_32 247 26 108 143283 1267713 = (570318, 8861797) := by decide +kernel
private theorem w19GeometryArithmetic7045_32_2 : pluckerChunk 100 30 30 12 130 6 15 cML_w19GeometryArithmetic7045_32 rIL_w19GeometryArithmetic7045_32 247 26 82 570318 8861797 = (844657, 20415690) := by decide +kernel
private theorem w19GeometryArithmetic7045_32_3 : pluckerChunk 100 30 30 12 130 6 15 cML_w19GeometryArithmetic7045_32 rIL_w19GeometryArithmetic7045_32 247 26 56 844657 20415690 = (952644, 27583146) := by decide +kernel
private theorem w19GeometryArithmetic7045_32_4 : pluckerChunk 100 30 30 12 130 6 15 cML_w19GeometryArithmetic7045_32 rIL_w19GeometryArithmetic7045_32 247 26 30 952644 27583146 = (957523, 28007889) := by decide +kernel
private theorem w19GeometryArithmetic7045_32_5 : pluckerChunk 100 30 30 12 130 6 15 cML_w19GeometryArithmetic7045_32 rIL_w19GeometryArithmetic7045_32 247 26 4 957523 28007889 = (957523, 28007889) := by decide +kernel
private theorem w19GeometryArithmetic7045_32_6 : pluckerChunk 100 30 30 12 130 6 15 cML_w19GeometryArithmetic7045_32 rIL_w19GeometryArithmetic7045_32 247 4 0 957523 28007889 = (957523, 28007889) := by decide +kernel
theorem w19GeometryArithmetic7045_32 : pluckerUGFast 100 30 30 12 130 6 = (957523, 28007889) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_32 root_w19GeometryArithmetic7045_32 cm_w19GeometryArithmetic7045_32 rl_w19GeometryArithmetic7045_32
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_32_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_32_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_32_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_32_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_32_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_32_5]
  exact w19GeometryArithmetic7045_32_6

private def cML_w19GeometryArithmetic7045_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_w19GeometryArithmetic7045_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w19GeometryArithmetic7045_33 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_33 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_33 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_w19GeometryArithmetic7045_33 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_33 : buildRInf 13 247 200 1 = rIL_w19GeometryArithmetic7045_33 := by decide +kernel
private theorem w19GeometryArithmetic7045_33_0 : pluckerChunk 100 30 30 12 130 13 15 cML_w19GeometryArithmetic7045_33 rIL_w19GeometryArithmetic7045_33 247 26 134 0 0 = (131180, 2079300) := by decide +kernel
private theorem w19GeometryArithmetic7045_33_1 : pluckerChunk 100 30 30 12 130 13 15 cML_w19GeometryArithmetic7045_33 rIL_w19GeometryArithmetic7045_33 247 26 108 131180 2079300 = (507577, 11753216) := by decide +kernel
private theorem w19GeometryArithmetic7045_33_2 : pluckerChunk 100 30 30 12 130 13 15 cML_w19GeometryArithmetic7045_33 rIL_w19GeometryArithmetic7045_33 247 26 82 507577 11753216 = (727004, 22844101) := by decide +kernel
private theorem w19GeometryArithmetic7045_33_3 : pluckerChunk 100 30 30 12 130 13 15 cML_w19GeometryArithmetic7045_33 rIL_w19GeometryArithmetic7045_33 247 26 56 727004 22844101 = (784674, 27083604) := by decide +kernel
private theorem w19GeometryArithmetic7045_33_4 : pluckerChunk 100 30 30 12 130 13 15 cML_w19GeometryArithmetic7045_33 rIL_w19GeometryArithmetic7045_33 247 26 30 784674 27083604 = (784688, 27084977) := by decide +kernel
private theorem w19GeometryArithmetic7045_33_5 : pluckerChunk 100 30 30 12 130 13 15 cML_w19GeometryArithmetic7045_33 rIL_w19GeometryArithmetic7045_33 247 26 4 784688 27084977 = (784688, 27084977) := by decide +kernel
private theorem w19GeometryArithmetic7045_33_6 : pluckerChunk 100 30 30 12 130 13 15 cML_w19GeometryArithmetic7045_33 rIL_w19GeometryArithmetic7045_33 247 4 0 784688 27084977 = (784688, 27084977) := by decide +kernel
theorem w19GeometryArithmetic7045_33 : pluckerUGFast 100 30 30 12 130 13 = (784688, 27084977) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_33 root_w19GeometryArithmetic7045_33 cm_w19GeometryArithmetic7045_33 rl_w19GeometryArithmetic7045_33
  rw [show 30 + 130 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_33_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_33_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_33_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_33_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_33_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_33_5]
  exact w19GeometryArithmetic7045_33_6

private theorem w19GeometryArithmetic7045_34_0 : triRankChunk 143 61 61 30 70 126 0 = 502501 := by decide +kernel
private theorem w19GeometryArithmetic7045_34_1 : triRankChunk 143 61 61 30 70 56 502501 = 4203903 := by decide +kernel
private theorem w19GeometryArithmetic7045_34_2 : triRankChunk 143 61 61 30 56 0 4203903 = 6824801 := by decide +kernel
theorem w19GeometryArithmetic7045_34 : triRankFastB 143 195 61 61 30 = 6824801 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_34_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_34_1]
  exact w19GeometryArithmetic7045_34_2

private def cML_w19GeometryArithmetic7045_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 557, 586, 614, 641, 667, 692, 716, 739, 761, 782, 802, 821, 839, 856, 872, 887, 901, 914, 926, 937, 947, 956, 964, 971, 977, 982, 986, 989, 991]
private def rIL_w19GeometryArithmetic7045_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_w19GeometryArithmetic7045_35 : cFastB 61 61 30 256 61 61 = 992 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_35 : Nat.sqrt 992 = 31 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_35 : buildCMid 61 61 30 256 (nmin (195 + 1) 61) 0 = cML_w19GeometryArithmetic7045_35 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_35 : buildRInf 46 992 200 1 = rIL_w19GeometryArithmetic7045_35 := by decide +kernel
private theorem w19GeometryArithmetic7045_35_0 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 291 0 0 = (238378, 11640978) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_1 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 265 238378 11640978 = (1606446, 82021515) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_2 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 239 1606446 82021515 = (4227916, 236826879) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_3 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 213 4227916 236826879 = (6349126, 413160465) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_4 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 187 6349126 413160465 = (7799744, 571378603) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_5 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 161 7799744 571378603 = (8579920, 676628093) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_6 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 135 8579920 676628093 = (8763324, 705961957) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_7 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 109 8763324 705961957 = (8763655, 706024416) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_8 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 83 8763655 706024416 = (8763655, 706024416) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_9 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 57 8763655 706024416 = (8763655, 706024416) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_10 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 31 8763655 706024416 = (8763655, 706024416) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_11 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 26 5 8763655 706024416 = (8763655, 706024416) := by decide +kernel
private theorem w19GeometryArithmetic7045_35_12 : pluckerChunk 195 61 61 30 256 46 31 cML_w19GeometryArithmetic7045_35 rIL_w19GeometryArithmetic7045_35 992 5 0 8763655 706024416 = (8763655, 706024416) := by decide +kernel
theorem w19GeometryArithmetic7045_35 : pluckerUGFast 195 61 61 30 256 46 = (8763655, 706024416) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_35 root_w19GeometryArithmetic7045_35 cm_w19GeometryArithmetic7045_35 rl_w19GeometryArithmetic7045_35
  rw [show 61 + 256 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_0]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_1]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_2]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_3]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_4]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_5]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_6]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_7]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_8]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_9]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_10]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_35_11]
  exact w19GeometryArithmetic7045_35_12

end Koala7000.MiddleBanks

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 557, 586, 614, 641, 667, 692, 716, 739, 761, 782, 802, 821, 839, 856, 872, 887, 901, 914, 926, 937, 947, 956, 964, 971, 977, 982, 986, 989, 991]
private def rIL_w19GeometryArithmetic7045_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981]
private theorem cMF_w19GeometryArithmetic7045_36 : cFastB 61 61 30 256 61 61 = 992 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_36 : Nat.sqrt 992 = 31 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_36 : buildCMid 61 61 30 256 (nmin (195 + 1) 61) 0 = cML_w19GeometryArithmetic7045_36 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_36 : buildRInf 8 992 200 1 = rIL_w19GeometryArithmetic7045_36 := by decide +kernel
private theorem w19GeometryArithmetic7045_36_0 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 291 0 0 = (304080, 3293100) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_1 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 265 304080 3293100 = (2091060, 27261843) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_2 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 239 2091060 27261843 = (5687412, 96396640) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_3 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 213 5687412 96396640 = (8940417, 223387695) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_4 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 187 8940417 223387695 = (11532591, 390499575) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_5 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 161 11532591 390499575 = (13454173, 563986135) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_6 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 135 13454173 563986135 = (14705163, 708976591) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_7 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 109 14705163 708976591 = (15296715, 792297679) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_8 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 83 15296715 792297679 = (15408957, 810754431) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_9 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 57 15408957 810754431 = (15409023, 810767067) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_10 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 31 15409023 810767067 = (15409023, 810767067) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_11 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 26 5 15409023 810767067 = (15409023, 810767067) := by decide +kernel
private theorem w19GeometryArithmetic7045_36_12 : pluckerChunk 195 61 61 30 256 8 31 cML_w19GeometryArithmetic7045_36 rIL_w19GeometryArithmetic7045_36 992 5 0 15409023 810767067 = (15409023, 810767067) := by decide +kernel
theorem w19GeometryArithmetic7045_36 : pluckerUGFast 195 61 61 30 256 8 = (15409023, 810767067) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_36 root_w19GeometryArithmetic7045_36 cm_w19GeometryArithmetic7045_36 rl_w19GeometryArithmetic7045_36
  rw [show 61 + 256 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_0]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_1]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_2]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_3]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_4]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_5]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_6]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_7]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_8]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_9]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_10]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_36_11]
  exact w19GeometryArithmetic7045_36_12

private theorem w19GeometryArithmetic7045_37_0 : triRankChunk 121 50 50 18 70 96 0 = 375086 := by decide +kernel
private theorem w19GeometryArithmetic7045_37_1 : triRankChunk 121 50 50 18 70 26 375086 = 2808427 := by decide +kernel
private theorem w19GeometryArithmetic7045_37_2 : triRankChunk 121 50 50 18 26 0 2808427 = 3135208 := by decide +kernel
theorem w19GeometryArithmetic7045_37 : triRankFastB 121 165 50 50 18 = 3135208 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_37_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_37_1]
  exact w19GeometryArithmetic7045_37_2

private def cML_w19GeometryArithmetic7045_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 474, 491, 507, 522, 536, 549, 561, 572, 582, 591, 599, 606, 612, 617, 621, 624, 626]
private def rIL_w19GeometryArithmetic7045_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem cMF_w19GeometryArithmetic7045_38 : cFastB 50 50 18 215 50 50 = 627 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_38 : Nat.sqrt 627 = 25 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_38 : buildCMid 50 50 18 215 (nmin (165 + 1) 50) 0 = cML_w19GeometryArithmetic7045_38 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_38 : buildRInf 19 627 200 1 = rIL_w19GeometryArithmetic7045_38 := by decide +kernel
private theorem w19GeometryArithmetic7045_38_0 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 239 0 0 = (233191, 5091624) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_1 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 213 233191 5091624 = (1526332, 37152449) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_2 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 187 1526332 37152449 = (3165028, 103145392) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_3 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 161 3165028 103145392 = (4380099, 183558504) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_4 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 135 4380099 183558504 = (5171318, 256372024) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_5 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 109 5171318 256372024 = (5539310, 299616797) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_6 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 83 5539310 299616797 = (5582985, 305776416) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_7 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 57 5582985 305776416 = (5582985, 305776416) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_8 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 31 5582985 305776416 = (5582985, 305776416) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_9 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 26 5 5582985 305776416 = (5582985, 305776416) := by decide +kernel
private theorem w19GeometryArithmetic7045_38_10 : pluckerChunk 165 50 50 18 215 19 25 cML_w19GeometryArithmetic7045_38 rIL_w19GeometryArithmetic7045_38 627 5 0 5582985 305776416 = (5582985, 305776416) := by decide +kernel
theorem w19GeometryArithmetic7045_38 : pluckerUGFast 165 50 50 18 215 19 = (5582985, 305776416) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_38 root_w19GeometryArithmetic7045_38 cm_w19GeometryArithmetic7045_38 rl_w19GeometryArithmetic7045_38
  rw [show 50 + 215 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_38_9]
  exact w19GeometryArithmetic7045_38_10

private def cML_w19GeometryArithmetic7045_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 474, 491, 507, 522, 536, 549, 561, 572, 582, 591, 599, 606, 612, 617, 621, 624, 626]
private def rIL_w19GeometryArithmetic7045_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609]
private theorem cMF_w19GeometryArithmetic7045_39 : cFastB 50 50 18 215 50 50 = 627 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_39 : Nat.sqrt 627 = 25 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_39 : buildCMid 50 50 18 215 (nmin (165 + 1) 50) 0 = cML_w19GeometryArithmetic7045_39 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_39 : buildRInf 18 627 200 1 = rIL_w19GeometryArithmetic7045_39 := by decide +kernel
private theorem w19GeometryArithmetic7045_39_0 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 239 0 0 = (234920, 4894420) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_1 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 213 234920 4894420 = (1538768, 35914148) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_2 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 187 1538768 35914148 = (3195310, 100808347) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_3 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 161 3195310 100808347 = (4428399, 181043281) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_4 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 135 4428399 181043281 = (5237636, 254615559) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_5 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 109 5237636 254615559 = (5623431, 299530844) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_6 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 83 5623431 299530844 = (5674779, 306718336) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_7 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 57 5674779 306718336 = (5674779, 306718336) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_8 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 31 5674779 306718336 = (5674779, 306718336) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_9 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 26 5 5674779 306718336 = (5674779, 306718336) := by decide +kernel
private theorem w19GeometryArithmetic7045_39_10 : pluckerChunk 165 50 50 18 215 18 25 cML_w19GeometryArithmetic7045_39 rIL_w19GeometryArithmetic7045_39 627 5 0 5674779 306718336 = (5674779, 306718336) := by decide +kernel
theorem w19GeometryArithmetic7045_39 : pluckerUGFast 165 50 50 18 215 18 = (5674779, 306718336) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_39 root_w19GeometryArithmetic7045_39 cm_w19GeometryArithmetic7045_39 rl_w19GeometryArithmetic7045_39
  rw [show 50 + 215 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_39_9]
  exact w19GeometryArithmetic7045_39_10

private theorem w19GeometryArithmetic7045_40_0 : triRankChunk 100 40 40 15 70 68 0 = 296259 := by decide +kernel
private theorem w19GeometryArithmetic7045_40_1 : triRankChunk 100 40 40 15 68 0 296259 = 1440676 := by decide +kernel
theorem w19GeometryArithmetic7045_40 : triRankFastB 100 137 40 40 15 = 1440676 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_40_0]
  exact w19GeometryArithmetic7045_40_1

private def cML_w19GeometryArithmetic7045_41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_w19GeometryArithmetic7045_41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414]
private theorem cMF_w19GeometryArithmetic7045_41 : cFastB 40 40 15 177 40 40 = 416 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_41 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_41 : buildCMid 40 40 15 177 (nmin (137 + 1) 40) 0 = cML_w19GeometryArithmetic7045_41 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_41 : buildRInf 14 416 200 1 = rIL_w19GeometryArithmetic7045_41 := by decide +kernel
private theorem w19GeometryArithmetic7045_41_0 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 191 0 0 = (193424, 3257036) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_1 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 165 193424 3257036 = (1083949, 22905809) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_2 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 139 1083949 22905809 = (1884983, 57721525) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_3 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 113 1884983 57721525 = (2404801, 93695905) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_4 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 87 2404801 93695905 = (2643553, 116220065) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_5 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 61 2643553 116220065 = (2667772, 119044663) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_6 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 35 2667772 119044663 = (2667772, 119044663) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_7 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 26 9 2667772 119044663 = (2667772, 119044663) := by decide +kernel
private theorem w19GeometryArithmetic7045_41_8 : pluckerChunk 137 40 40 15 177 14 20 cML_w19GeometryArithmetic7045_41 rIL_w19GeometryArithmetic7045_41 416 9 0 2667772 119044663 = (2667772, 119044663) := by decide +kernel
theorem w19GeometryArithmetic7045_41 : pluckerUGFast 137 40 40 15 177 14 = (2667772, 119044663) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_41 root_w19GeometryArithmetic7045_41 cm_w19GeometryArithmetic7045_41 rl_w19GeometryArithmetic7045_41
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_41_7]
  exact w19GeometryArithmetic7045_41_8

end Koala7000.MiddleBanks

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_w19GeometryArithmetic7045_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_w19GeometryArithmetic7045_42 : cFastB 40 40 15 177 40 40 = 416 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_42 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_42 : buildCMid 40 40 15 177 (nmin (137 + 1) 40) 0 = cML_w19GeometryArithmetic7045_42 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_42 : buildRInf 15 416 200 1 = rIL_w19GeometryArithmetic7045_42 := by decide +kernel
private theorem w19GeometryArithmetic7045_42_0 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 191 0 0 = (191695, 3419660) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_1 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 165 191695 3419660 = (1072697, 23773512) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_2 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 139 1072697 23773512 = (1861693, 58945116) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_3 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 113 1861693 58945116 = (2369473, 94649408) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_4 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 87 2369473 94649408 = (2596293, 116288210) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_5 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 61 2596293 116288210 = (2616211, 118632131) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_6 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 35 2616211 118632131 = (2616211, 118632131) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_7 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 26 9 2616211 118632131 = (2616211, 118632131) := by decide +kernel
private theorem w19GeometryArithmetic7045_42_8 : pluckerChunk 137 40 40 15 177 15 20 cML_w19GeometryArithmetic7045_42 rIL_w19GeometryArithmetic7045_42 416 9 0 2616211 118632131 = (2616211, 118632131) := by decide +kernel
theorem w19GeometryArithmetic7045_42 : pluckerUGFast 137 40 40 15 177 15 = (2616211, 118632131) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_42 root_w19GeometryArithmetic7045_42 cm_w19GeometryArithmetic7045_42 rl_w19GeometryArithmetic7045_42
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_42_7]
  exact w19GeometryArithmetic7045_42_8

private theorem w19GeometryArithmetic7045_43_0 : triRankChunk 79 33 33 14 70 39 0 = 284140 := by decide +kernel
private theorem w19GeometryArithmetic7045_43_1 : triRankChunk 79 33 33 14 39 0 284140 = 641240 := by decide +kernel
theorem w19GeometryArithmetic7045_43 : triRankFastB 79 108 33 33 14 = 641240 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_43_0]
  exact w19GeometryArithmetic7045_43_1

private def cML_w19GeometryArithmetic7045_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_w19GeometryArithmetic7045_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296]
private theorem cMF_w19GeometryArithmetic7045_44 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_44 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_44 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_w19GeometryArithmetic7045_44 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_44 : buildRInf 7 300 200 1 = rIL_w19GeometryArithmetic7045_44 := by decide +kernel
private theorem w19GeometryArithmetic7045_44_0 : pluckerChunk 108 33 33 14 141 7 17 cML_w19GeometryArithmetic7045_44 rIL_w19GeometryArithmetic7045_44 300 26 148 0 0 = (155386, 1529772) := by decide +kernel
private theorem w19GeometryArithmetic7045_44_1 : pluckerChunk 108 33 33 14 141 7 17 cML_w19GeometryArithmetic7045_44 rIL_w19GeometryArithmetic7045_44 300 26 122 155386 1529772 = (711911, 11099365) := by decide +kernel
private theorem w19GeometryArithmetic7045_44_2 : pluckerChunk 108 33 33 14 141 7 17 cML_w19GeometryArithmetic7045_44 rIL_w19GeometryArithmetic7045_44 300 26 96 711911 11099365 = (1109399, 27232755) := by decide +kernel
private theorem w19GeometryArithmetic7045_44_3 : pluckerChunk 108 33 33 14 141 7 17 cML_w19GeometryArithmetic7045_44 rIL_w19GeometryArithmetic7045_44 300 26 70 1109399 27232755 = (1304092, 40004070) := by decide +kernel
private theorem w19GeometryArithmetic7045_44_4 : pluckerChunk 108 33 33 14 141 7 17 cML_w19GeometryArithmetic7045_44 rIL_w19GeometryArithmetic7045_44 300 26 44 1304092 40004070 = (1330961, 42344414) := by decide +kernel
private theorem w19GeometryArithmetic7045_44_5 : pluckerChunk 108 33 33 14 141 7 17 cML_w19GeometryArithmetic7045_44 rIL_w19GeometryArithmetic7045_44 300 26 18 1330961 42344414 = (1330961, 42344414) := by decide +kernel
private theorem w19GeometryArithmetic7045_44_6 : pluckerChunk 108 33 33 14 141 7 17 cML_w19GeometryArithmetic7045_44 rIL_w19GeometryArithmetic7045_44 300 18 0 1330961 42344414 = (1330961, 42344414) := by decide +kernel
theorem w19GeometryArithmetic7045_44 : pluckerUGFast 108 33 33 14 141 7 = (1330961, 42344414) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_44 root_w19GeometryArithmetic7045_44 cm_w19GeometryArithmetic7045_44 rl_w19GeometryArithmetic7045_44
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_44_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_44_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_44_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_44_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_44_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_44_5]
  exact w19GeometryArithmetic7045_44_6

private def cML_w19GeometryArithmetic7045_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_w19GeometryArithmetic7045_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285]
private theorem cMF_w19GeometryArithmetic7045_45 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_45 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_45 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_w19GeometryArithmetic7045_45 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_45 : buildRInf 14 300 200 1 = rIL_w19GeometryArithmetic7045_45 := by decide +kernel
private theorem w19GeometryArithmetic7045_45_0 : pluckerChunk 108 33 33 14 141 14 17 cML_w19GeometryArithmetic7045_45 rIL_w19GeometryArithmetic7045_45 300 26 148 0 0 = (143283, 2413977) := by decide +kernel
private theorem w19GeometryArithmetic7045_45_1 : pluckerChunk 108 33 33 14 141 14 17 cML_w19GeometryArithmetic7045_45 rIL_w19GeometryArithmetic7045_45 300 26 122 143283 2413977 = (641750, 14856630) := by decide +kernel
private theorem w19GeometryArithmetic7045_45_2 : pluckerChunk 108 33 33 14 141 14 17 cML_w19GeometryArithmetic7045_45 rIL_w19GeometryArithmetic7045_45 300 26 96 641750 14856630 = (972730, 31098570) := by decide +kernel
private theorem w19GeometryArithmetic7045_45_3 : pluckerChunk 108 33 33 14 141 14 17 cML_w19GeometryArithmetic7045_45 rIL_w19GeometryArithmetic7045_45 300 26 70 972730 31098570 = (1101535, 40570666) := by decide +kernel
private theorem w19GeometryArithmetic7045_45_4 : pluckerChunk 108 33 33 14 141 14 17 cML_w19GeometryArithmetic7045_45 rIL_w19GeometryArithmetic7045_45 300 26 44 1101535 40570666 = (1106175, 41011980) := by decide +kernel
private theorem w19GeometryArithmetic7045_45_5 : pluckerChunk 108 33 33 14 141 14 17 cML_w19GeometryArithmetic7045_45 rIL_w19GeometryArithmetic7045_45 300 26 18 1106175 41011980 = (1106175, 41011980) := by decide +kernel
private theorem w19GeometryArithmetic7045_45_6 : pluckerChunk 108 33 33 14 141 14 17 cML_w19GeometryArithmetic7045_45 rIL_w19GeometryArithmetic7045_45 300 18 0 1106175 41011980 = (1106175, 41011980) := by decide +kernel
theorem w19GeometryArithmetic7045_45 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_45 root_w19GeometryArithmetic7045_45 cm_w19GeometryArithmetic7045_45 rl_w19GeometryArithmetic7045_45
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_45_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_45_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_45_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_45_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_45_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_45_5]
  exact w19GeometryArithmetic7045_45_6

private theorem w19GeometryArithmetic7045_46_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem w19GeometryArithmetic7045_46_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
theorem w19GeometryArithmetic7045_46 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_46_0]
  exact w19GeometryArithmetic7045_46_1

private def cML_w19GeometryArithmetic7045_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w19GeometryArithmetic7045_47 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_w19GeometryArithmetic7045_47 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_47 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_47 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w19GeometryArithmetic7045_47 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_47 : buildRInf 5 221 200 1 = rIL_w19GeometryArithmetic7045_47 := by decide +kernel
private theorem w19GeometryArithmetic7045_47_0 : pluckerChunk 93 28 28 12 121 5 14 cML_w19GeometryArithmetic7045_47 rIL_w19GeometryArithmetic7045_47 221 26 123 0 0 = (132909, 1043370) := by decide +kernel
private theorem w19GeometryArithmetic7045_47_1 : pluckerChunk 93 28 28 12 121 5 14 cML_w19GeometryArithmetic7045_47 rIL_w19GeometryArithmetic7045_47 221 26 97 132909 1043370 = (485261, 7263508) := by decide +kernel
private theorem w19GeometryArithmetic7045_47_2 : pluckerChunk 93 28 28 12 121 5 14 cML_w19GeometryArithmetic7045_47 rIL_w19GeometryArithmetic7045_47 221 26 71 485261 7263508 = (694002, 16079419) := by decide +kernel
private theorem w19GeometryArithmetic7045_47_3 : pluckerChunk 93 28 28 12 121 5 14 cML_w19GeometryArithmetic7045_47 rIL_w19GeometryArithmetic7045_47 221 26 45 694002 16079419 = (756948, 20197286) := by decide +kernel
private theorem w19GeometryArithmetic7045_47_4 : pluckerChunk 93 28 28 12 121 5 14 cML_w19GeometryArithmetic7045_47 rIL_w19GeometryArithmetic7045_47 221 26 19 756948 20197286 = (757407, 20237011) := by decide +kernel
private theorem w19GeometryArithmetic7045_47_5 : pluckerChunk 93 28 28 12 121 5 14 cML_w19GeometryArithmetic7045_47 rIL_w19GeometryArithmetic7045_47 221 19 0 757407 20237011 = (757407, 20237011) := by decide +kernel
theorem w19GeometryArithmetic7045_47 : pluckerUGFast 93 28 28 12 121 5 = (757407, 20237011) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_47 root_w19GeometryArithmetic7045_47 cm_w19GeometryArithmetic7045_47 rl_w19GeometryArithmetic7045_47
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_47_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_47_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_47_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_47_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_47_4]
  exact w19GeometryArithmetic7045_47_5

end Koala7000.MiddleBanks

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w19GeometryArithmetic7045_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_w19GeometryArithmetic7045_48 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_48 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_48 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_w19GeometryArithmetic7045_48 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_48 : buildRInf 13 221 200 1 = rIL_w19GeometryArithmetic7045_48 := by decide +kernel
private theorem w19GeometryArithmetic7045_48_0 : pluckerChunk 93 28 28 12 121 13 14 cML_w19GeometryArithmetic7045_48 rIL_w19GeometryArithmetic7045_48 221 26 123 0 0 = (119077, 1887906) := by decide +kernel
private theorem w19GeometryArithmetic7045_48_1 : pluckerChunk 93 28 28 12 121 13 14 cML_w19GeometryArithmetic7045_48 rIL_w19GeometryArithmetic7045_48 221 26 97 119077 1887906 = (417925, 9911592) := by decide +kernel
private theorem w19GeometryArithmetic7045_48_2 : pluckerChunk 93 28 28 12 121 13 14 cML_w19GeometryArithmetic7045_48 rIL_w19GeometryArithmetic7045_48 221 26 71 417925 9911592 = (570064, 17791685) := by decide +kernel
private theorem w19GeometryArithmetic7045_48_3 : pluckerChunk 93 28 28 12 121 13 14 cML_w19GeometryArithmetic7045_48 rIL_w19GeometryArithmetic7045_48 221 26 45 570064 17791685 = (591980, 19393436) := by decide +kernel
private theorem w19GeometryArithmetic7045_48_4 : pluckerChunk 93 28 28 12 121 13 14 cML_w19GeometryArithmetic7045_48 rIL_w19GeometryArithmetic7045_48 221 26 19 591980 19393436 = (591980, 19393436) := by decide +kernel
private theorem w19GeometryArithmetic7045_48_5 : pluckerChunk 93 28 28 12 121 13 14 cML_w19GeometryArithmetic7045_48 rIL_w19GeometryArithmetic7045_48 221 19 0 591980 19393436 = (591980, 19393436) := by decide +kernel
theorem w19GeometryArithmetic7045_48 : pluckerUGFast 93 28 28 12 121 13 = (591980, 19393436) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_48 root_w19GeometryArithmetic7045_48 cm_w19GeometryArithmetic7045_48 rl_w19GeometryArithmetic7045_48
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_48_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_48_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_48_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_48_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_48_4]
  exact w19GeometryArithmetic7045_48_5

private theorem w19GeometryArithmetic7045_49_0 : triRankChunk 159 69 69 34 70 147 0 = 600432 := by decide +kernel
private theorem w19GeometryArithmetic7045_49_1 : triRankChunk 159 69 69 34 70 77 600432 = 4948415 := by decide +kernel
private theorem w19GeometryArithmetic7045_49_2 : triRankChunk 159 69 69 34 70 7 4948415 = 10623497 := by decide +kernel
private theorem w19GeometryArithmetic7045_49_3 : triRankChunk 159 69 69 34 7 0 10623497 = 10636475 := by decide +kernel
theorem w19GeometryArithmetic7045_49 : triRankFastB 159 216 69 69 34 = 10636475 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 70 + 147 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_49_0]
  rw [show 147 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_49_1]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_49_2]
  exact w19GeometryArithmetic7045_49_3

private def cML_w19GeometryArithmetic7045_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 699, 732, 764, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_w19GeometryArithmetic7045_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_w19GeometryArithmetic7045_50 : cFastB 69 69 34 285 69 69 = 1260 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_50 : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_50 : buildCMid 69 69 34 285 (nmin (216 + 1) 69) 0 = cML_w19GeometryArithmetic7045_50 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_50 : buildRInf 72 1260 200 1 = rIL_w19GeometryArithmetic7045_50 := by decide +kernel
private theorem w19GeometryArithmetic7045_50_0 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 328 0 0 = (229733, 17192041) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_1 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 302 229733 17192041 = (1542681, 118881141) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_2 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 276 1542681 118881141 = (4413899, 354004907) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_3 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 250 4413899 354004907 = (7045101, 622930283) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_4 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 224 7045101 622930283 = (8824541, 851086133) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_5 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 198 8824541 851086133 = (9753517, 994369108) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_6 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 172 9753517 994369108 = (9958462, 1031232961) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_7 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 146 9958462 1031232961 = (9958701, 1031283175) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_8 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 120 9958701 1031283175 = (9958701, 1031283175) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_9 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 94 9958701 1031283175 = (9958701, 1031283175) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_10 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 68 9958701 1031283175 = (9958701, 1031283175) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_11 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 42 9958701 1031283175 = (9958701, 1031283175) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_12 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 26 16 9958701 1031283175 = (9958701, 1031283175) := by decide +kernel
private theorem w19GeometryArithmetic7045_50_13 : pluckerChunk 216 69 69 34 285 72 35 cML_w19GeometryArithmetic7045_50 rIL_w19GeometryArithmetic7045_50 1260 16 0 9958701 1031283175 = (9958701, 1031283175) := by decide +kernel
theorem w19GeometryArithmetic7045_50 : pluckerUGFast 216 69 69 34 285 72 = (9958701, 1031283175) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_50 root_w19GeometryArithmetic7045_50 cm_w19GeometryArithmetic7045_50 rl_w19GeometryArithmetic7045_50
  rw [show 69 + 285 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_0]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_1]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_2]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_3]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_4]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_5]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_6]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_7]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_8]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_9]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_10]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_11]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_50_12]
  exact w19GeometryArithmetic7045_50_13

private def cML_w19GeometryArithmetic7045_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 699, 732, 764, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_w19GeometryArithmetic7045_51 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem cMF_w19GeometryArithmetic7045_51 : cFastB 69 69 34 285 69 69 = 1260 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_51 : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_51 : buildCMid 69 69 34 285 (nmin (216 + 1) 69) 0 = cML_w19GeometryArithmetic7045_51 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_51 : buildRInf 4 1260 200 1 = rIL_w19GeometryArithmetic7045_51 := by decide +kernel
private theorem w19GeometryArithmetic7045_51_0 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 328 0 0 = (347305, 2371305) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_1 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 302 347305 2371305 = (2409885, 21757353) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_2 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 276 2409885 21757353 = (7195209, 83411155) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_3 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 250 7195209 83411155 = (12339605, 213994735) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_4 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 224 12339605 213994735 = (16749255, 422905131) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_5 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 198 16749255 422905131 = (20315415, 682969871) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_6 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 172 20315415 682969871 = (23029815, 950882971) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_7 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 146 23029815 950882971 = (24892455, 1182352911) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_8 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 120 24892455 1182352911 = (25914100, 1334844718) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_9 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 94 25914100 1334844718 = (26245236, 1392308144) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_10 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 68 26245236 1392308144 = (26263730, 1395950854) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_11 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 42 26263730 1395950854 = (26263730, 1395950854) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_12 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 26 16 26263730 1395950854 = (26263730, 1395950854) := by decide +kernel
private theorem w19GeometryArithmetic7045_51_13 : pluckerChunk 216 69 69 34 285 4 35 cML_w19GeometryArithmetic7045_51 rIL_w19GeometryArithmetic7045_51 1260 16 0 26263730 1395950854 = (26263730, 1395950854) := by decide +kernel
theorem w19GeometryArithmetic7045_51 : pluckerUGFast 216 69 69 34 285 4 = (26263730, 1395950854) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_51 root_w19GeometryArithmetic7045_51 cm_w19GeometryArithmetic7045_51 rl_w19GeometryArithmetic7045_51
  rw [show 69 + 285 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_0]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_1]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_2]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_3]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_4]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_5]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_6]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_7]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_8]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_9]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_10]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_11]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_51_12]
  exact w19GeometryArithmetic7045_51_13

private theorem w19GeometryArithmetic7045_52_0 : triRankChunk 84 34 34 13 70 46 0 = 269853 := by decide +kernel
private theorem w19GeometryArithmetic7045_52_1 : triRankChunk 84 34 34 13 46 0 269853 = 751950 := by decide +kernel
theorem w19GeometryArithmetic7045_52 : triRankFastB 84 115 34 34 13 = 751950 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_52_0]
  exact w19GeometryArithmetic7045_52_1

private def cML_w19GeometryArithmetic7045_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w19GeometryArithmetic7045_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292]
private theorem cMF_w19GeometryArithmetic7045_53 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_53 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_53 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_w19GeometryArithmetic7045_53 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_53 : buildRInf 8 308 200 1 = rIL_w19GeometryArithmetic7045_53 := by decide +kernel
private theorem w19GeometryArithmetic7045_53_0 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 26 157 0 0 = (165760, 1797340) := by decide +kernel
private theorem w19GeometryArithmetic7045_53_1 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 26 131 165760 1797340 = (775050, 12814469) := by decide +kernel
private theorem w19GeometryArithmetic7045_53_2 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 26 105 775050 12814469 = (1229738, 31648895) := by decide +kernel
private theorem w19GeometryArithmetic7045_53_3 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 26 79 1229738 31648895 = (1476218, 48101097) := by decide +kernel
private theorem w19GeometryArithmetic7045_53_4 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 26 53 1476218 48101097 = (1530160, 52921568) := by decide +kernel
private theorem w19GeometryArithmetic7045_53_5 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 26 27 1530160 52921568 = (1530160, 52921568) := by decide +kernel
private theorem w19GeometryArithmetic7045_53_6 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 26 1 1530160 52921568 = (1530160, 52921568) := by decide +kernel
private theorem w19GeometryArithmetic7045_53_7 : pluckerChunk 115 34 34 13 149 8 17 cML_w19GeometryArithmetic7045_53 rIL_w19GeometryArithmetic7045_53 308 1 0 1530160 52921568 = (1530160, 52921568) := by decide +kernel
theorem w19GeometryArithmetic7045_53 : pluckerUGFast 115 34 34 13 149 8 = (1530160, 52921568) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_53 root_w19GeometryArithmetic7045_53 cm_w19GeometryArithmetic7045_53 rl_w19GeometryArithmetic7045_53
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_53_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_53_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_53_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_53_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_53_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_53_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_53_6]
  exact w19GeometryArithmetic7045_53_7

end Koala7000.MiddleBanks

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w19GeometryArithmetic7045_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285]
private theorem cMF_w19GeometryArithmetic7045_54 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_54 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_54 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_w19GeometryArithmetic7045_54 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_54 : buildRInf 14 308 200 1 = rIL_w19GeometryArithmetic7045_54 := by decide +kernel
private theorem w19GeometryArithmetic7045_54_0 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 26 157 0 0 = (155386, 2617474) := by decide +kernel
private theorem w19GeometryArithmetic7045_54_1 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 26 131 155386 2617474 = (714904, 16409153) := by decide +kernel
private theorem w19GeometryArithmetic7045_54_2 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 26 105 714904 16409153 = (1112236, 35709057) := by decide +kernel
private theorem w19GeometryArithmetic7045_54_3 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 26 79 1112236 35709057 = (1301365, 49644523) := by decide +kernel
private theorem w19GeometryArithmetic7045_54_4 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 26 53 1301365 49644523 = (1322409, 51651270) := by decide +kernel
private theorem w19GeometryArithmetic7045_54_5 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 26 27 1322409 51651270 = (1322409, 51651270) := by decide +kernel
private theorem w19GeometryArithmetic7045_54_6 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 26 1 1322409 51651270 = (1322409, 51651270) := by decide +kernel
private theorem w19GeometryArithmetic7045_54_7 : pluckerChunk 115 34 34 13 149 14 17 cML_w19GeometryArithmetic7045_54 rIL_w19GeometryArithmetic7045_54 308 1 0 1322409 51651270 = (1322409, 51651270) := by decide +kernel
theorem w19GeometryArithmetic7045_54 : pluckerUGFast 115 34 34 13 149 14 = (1322409, 51651270) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_54 root_w19GeometryArithmetic7045_54 cm_w19GeometryArithmetic7045_54 rl_w19GeometryArithmetic7045_54
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_54_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_54_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_54_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_54_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_54_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_54_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_54_6]
  exact w19GeometryArithmetic7045_54_7

private theorem w19GeometryArithmetic7045_55_0 : triRankChunk 74 30 30 13 70 32 0 = 254313 := by decide +kernel
private theorem w19GeometryArithmetic7045_55_1 : triRankChunk 74 30 30 13 32 0 254313 = 478236 := by decide +kernel
theorem w19GeometryArithmetic7045_55 : triRankFastB 74 101 30 30 13 = 478236 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_55_0]
  exact w19GeometryArithmetic7045_55_1

private def cML_w19GeometryArithmetic7045_56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w19GeometryArithmetic7045_56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_w19GeometryArithmetic7045_56 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_56 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_56 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_w19GeometryArithmetic7045_56 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_56 : buildRInf 7 252 200 1 = rIL_w19GeometryArithmetic7045_56 := by decide +kernel
private theorem w19GeometryArithmetic7045_56_0 : pluckerChunk 101 30 30 13 131 7 15 cML_w19GeometryArithmetic7045_56 rIL_w19GeometryArithmetic7045_56 252 26 135 0 0 = (143283, 1410996) := by decide +kernel
private theorem w19GeometryArithmetic7045_56_1 : pluckerChunk 101 30 30 13 131 7 15 cML_w19GeometryArithmetic7045_56 rIL_w19GeometryArithmetic7045_56 252 26 109 143283 1410996 = (577555, 9617355) := by decide +kernel
private theorem w19GeometryArithmetic7045_56_2 : pluckerChunk 101 30 30 13 131 7 15 cML_w19GeometryArithmetic7045_56 rIL_w19GeometryArithmetic7045_56 252 26 83 577555 9617355 = (855625, 21686555) := by decide +kernel
private theorem w19GeometryArithmetic7045_56_3 : pluckerChunk 101 30 30 13 131 7 15 cML_w19GeometryArithmetic7045_56 rIL_w19GeometryArithmetic7045_56 252 26 57 855625 21686555 = (963967, 29015032) := by decide +kernel
private theorem w19GeometryArithmetic7045_56_4 : pluckerChunk 101 30 30 13 131 7 15 cML_w19GeometryArithmetic7045_56 rIL_w19GeometryArithmetic7045_56 252 26 31 963967 29015032 = (968424, 29408926) := by decide +kernel
private theorem w19GeometryArithmetic7045_56_5 : pluckerChunk 101 30 30 13 131 7 15 cML_w19GeometryArithmetic7045_56 rIL_w19GeometryArithmetic7045_56 252 26 5 968424 29408926 = (968424, 29408926) := by decide +kernel
private theorem w19GeometryArithmetic7045_56_6 : pluckerChunk 101 30 30 13 131 7 15 cML_w19GeometryArithmetic7045_56 rIL_w19GeometryArithmetic7045_56 252 5 0 968424 29408926 = (968424, 29408926) := by decide +kernel
theorem w19GeometryArithmetic7045_56 : pluckerUGFast 101 30 30 13 131 7 = (968424, 29408926) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_56 root_w19GeometryArithmetic7045_56 cm_w19GeometryArithmetic7045_56 rl_w19GeometryArithmetic7045_56
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_56_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_56_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_56_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_56_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_56_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_56_5]
  exact w19GeometryArithmetic7045_56_6

private def cML_w19GeometryArithmetic7045_57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w19GeometryArithmetic7045_57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_w19GeometryArithmetic7045_57 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_57 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_57 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_w19GeometryArithmetic7045_57 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_57 : buildRInf 13 252 200 1 = rIL_w19GeometryArithmetic7045_57 := by decide +kernel
private theorem w19GeometryArithmetic7045_57_0 : pluckerChunk 101 30 30 13 131 13 15 cML_w19GeometryArithmetic7045_57 rIL_w19GeometryArithmetic7045_57 252 26 135 0 0 = (132909, 2106642) := by decide +kernel
private theorem w19GeometryArithmetic7045_57_1 : pluckerChunk 101 30 30 13 131 13 15 cML_w19GeometryArithmetic7045_57 rIL_w19GeometryArithmetic7045_57 252 26 109 132909 2106642 = (523600, 12106257) := by decide +kernel
private theorem w19GeometryArithmetic7045_57_2 : pluckerChunk 101 30 30 13 131 13 15 cML_w19GeometryArithmetic7045_57 rIL_w19GeometryArithmetic7045_57 252 26 83 523600 12106257 = (754844, 23771027) := by decide +kernel
private theorem w19GeometryArithmetic7045_57_3 : pluckerChunk 101 30 30 13 131 13 15 cML_w19GeometryArithmetic7045_57 rIL_w19GeometryArithmetic7045_57 252 26 57 754844 23771027 = (819831, 28555971) := by decide +kernel
private theorem w19GeometryArithmetic7045_57_4 : pluckerChunk 101 30 30 13 131 13 15 cML_w19GeometryArithmetic7045_57 rIL_w19GeometryArithmetic7045_57 252 26 31 819831 28555971 = (819910, 28563655) := by decide +kernel
private theorem w19GeometryArithmetic7045_57_5 : pluckerChunk 101 30 30 13 131 13 15 cML_w19GeometryArithmetic7045_57 rIL_w19GeometryArithmetic7045_57 252 26 5 819910 28563655 = (819910, 28563655) := by decide +kernel
private theorem w19GeometryArithmetic7045_57_6 : pluckerChunk 101 30 30 13 131 13 15 cML_w19GeometryArithmetic7045_57 rIL_w19GeometryArithmetic7045_57 252 5 0 819910 28563655 = (819910, 28563655) := by decide +kernel
theorem w19GeometryArithmetic7045_57 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_57 root_w19GeometryArithmetic7045_57 cm_w19GeometryArithmetic7045_57 rl_w19GeometryArithmetic7045_57
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_57_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_57_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_57_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_57_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_57_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_57_5]
  exact w19GeometryArithmetic7045_57_6

private theorem w19GeometryArithmetic7045_58_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem w19GeometryArithmetic7045_58_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
theorem w19GeometryArithmetic7045_58 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w19GeometryArithmetic7045_58_0]
  exact w19GeometryArithmetic7045_58_1

private def cML_w19GeometryArithmetic7045_59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w19GeometryArithmetic7045_59 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_w19GeometryArithmetic7045_59 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_59 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_59 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_w19GeometryArithmetic7045_59 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_59 : buildRInf 5 221 200 1 = rIL_w19GeometryArithmetic7045_59 := by decide +kernel
private theorem w19GeometryArithmetic7045_59_0 : pluckerChunk 94 28 28 12 122 5 14 cML_w19GeometryArithmetic7045_59 rIL_w19GeometryArithmetic7045_59 221 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem w19GeometryArithmetic7045_59_1 : pluckerChunk 94 28 28 12 122 5 14 cML_w19GeometryArithmetic7045_59 rIL_w19GeometryArithmetic7045_59 221 26 98 134638 1056880 = (492697, 7381525) := by decide +kernel
private theorem w19GeometryArithmetic7045_59_2 : pluckerChunk 94 28 28 12 122 5 14 cML_w19GeometryArithmetic7045_59 rIL_w19GeometryArithmetic7045_59 221 26 72 492697 7381525 = (707184, 16448375) := by decide +kernel
private theorem w19GeometryArithmetic7045_59_3 : pluckerChunk 94 28 28 12 122 5 14 cML_w19GeometryArithmetic7045_59 rIL_w19GeometryArithmetic7045_59 221 26 46 707184 16448375 = (775109, 20906777) := by decide +kernel
private theorem w19GeometryArithmetic7045_59_4 : pluckerChunk 94 28 28 12 122 5 14 cML_w19GeometryArithmetic7045_59 rIL_w19GeometryArithmetic7045_59 221 26 20 775109 20906777 = (775855, 20971324) := by decide +kernel
private theorem w19GeometryArithmetic7045_59_5 : pluckerChunk 94 28 28 12 122 5 14 cML_w19GeometryArithmetic7045_59 rIL_w19GeometryArithmetic7045_59 221 20 0 775855 20971324 = (775855, 20971324) := by decide +kernel
theorem w19GeometryArithmetic7045_59 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_59 root_w19GeometryArithmetic7045_59 cm_w19GeometryArithmetic7045_59 rl_w19GeometryArithmetic7045_59
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_59_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_59_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_59_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_59_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_59_4]
  exact w19GeometryArithmetic7045_59_5

end Koala7000.MiddleBanks

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks
open Koala7000.TriNodeRank

private def cML_w19GeometryArithmetic7045_60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_w19GeometryArithmetic7045_60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_w19GeometryArithmetic7045_60 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_w19GeometryArithmetic7045_60 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_w19GeometryArithmetic7045_60 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_w19GeometryArithmetic7045_60 := by decide +kernel
private theorem rl_w19GeometryArithmetic7045_60 : buildRInf 14 221 200 1 = rIL_w19GeometryArithmetic7045_60 := by decide +kernel
private theorem w19GeometryArithmetic7045_60_0 : pluckerChunk 94 28 28 12 122 14 14 cML_w19GeometryArithmetic7045_60 rIL_w19GeometryArithmetic7045_60 221 26 124 0 0 = (119077, 2006983) := by decide +kernel
private theorem w19GeometryArithmetic7045_60_1 : pluckerChunk 94 28 28 12 122 14 14 cML_w19GeometryArithmetic7045_60 rIL_w19GeometryArithmetic7045_60 221 26 98 119077 2006983 = (417790, 10332873) := by decide +kernel
private theorem w19GeometryArithmetic7045_60_2 : pluckerChunk 94 28 28 12 122 14 14 cML_w19GeometryArithmetic7045_60 rIL_w19GeometryArithmetic7045_60 221 26 72 417790 10332873 = (569773, 18361413) := by decide +kernel
private theorem w19GeometryArithmetic7045_60_3 : pluckerChunk 94 28 28 12 122 14 14 cML_w19GeometryArithmetic7045_60 rIL_w19GeometryArithmetic7045_60 221 26 46 569773 18361413 = (591579, 19977500) := by decide +kernel
private theorem w19GeometryArithmetic7045_60_4 : pluckerChunk 94 28 28 12 122 14 14 cML_w19GeometryArithmetic7045_60 rIL_w19GeometryArithmetic7045_60 221 26 20 591579 19977500 = (591579, 19977500) := by decide +kernel
private theorem w19GeometryArithmetic7045_60_5 : pluckerChunk 94 28 28 12 122 14 14 cML_w19GeometryArithmetic7045_60 rIL_w19GeometryArithmetic7045_60 221 20 0 591579 19977500 = (591579, 19977500) := by decide +kernel
theorem w19GeometryArithmetic7045_60 : pluckerUGFast 94 28 28 12 122 14 = (591579, 19977500) := by
  apply pluckerUGFast_of_chunk cMF_w19GeometryArithmetic7045_60 root_w19GeometryArithmetic7045_60 cm_w19GeometryArithmetic7045_60 rl_w19GeometryArithmetic7045_60
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_60_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_60_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_60_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_60_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w19GeometryArithmetic7045_60_4]
  exact w19GeometryArithmetic7045_60_5

end Koala7000.MiddleBanks

end BundlePiece10
