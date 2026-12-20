import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m244_332_108_108_50_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_m244_332_108_108_50_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232, 1273, 1314, 1356, 1398, 1441, 1484, 1528, 1572, 1617, 1662, 1708, 1754, 1801, 1848, 1896, 1944, 1993, 2042, 2092, 2142, 2193, 2244, 2296, 2348, 2401, 2454, 2508, 2562, 2617, 2672, 2728, 2784, 2841, 2898, 2956]
private theorem hMF_m244_332_108_108_50_16 : cFastB 108 108 50 440 108 108 = 3009 := by decide +kernel
private theorem hsB_m244_332_108_108_50_16 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem hML_m244_332_108_108_50_16 : buildCMid 108 108 50 440 (nmin (332 + 1) 108) 0 = cML_m244_332_108_108_50_16 := by decide +kernel
private theorem hRL_m244_332_108_108_50_16 : buildRInf 16 3009 200 1 = rIL_m244_332_108_108_50_16 := by decide +kernel
theorem hTS_m244_332_108_108_50_16 : triStatsFast 332 108 108 50 = (839511, 161263343, 58630909) := by decide +kernel
private theorem hTR_m244_332_108_108_50_16_0 : triRankChunk 244 108 108 50 50 283 0 = 357784 := by decide +kernel
private theorem hTR_m244_332_108_108_50_16_1 : triRankChunk 244 108 108 50 50 233 357784 = 2734887 := by decide +kernel
private theorem hTR_m244_332_108_108_50_16_2 : triRankChunk 244 108 108 50 50 183 2734887 = 9399927 := by decide +kernel
private theorem hTR_m244_332_108_108_50_16_3 : triRankChunk 244 108 108 50 50 133 9399927 = 22490488 := by decide +kernel
private theorem hTR_m244_332_108_108_50_16_4 : triRankChunk 244 108 108 50 50 83 22490488 = 42573538 := by decide +kernel
private theorem hTR_m244_332_108_108_50_16_5 : triRankChunk 244 108 108 50 50 33 42573538 = 57707229 := by decide +kernel
private theorem hTR_m244_332_108_108_50_16_6 : triRankChunk 244 108 108 50 33 0 57707229 = 59147129 := by decide +kernel
theorem hTR_m244_332_108_108_50_16 : triRankFastB 244 332 108 108 50 = 59147129 := by
  apply triRankFastB_of_chunk
  rw [show 332 + 1 = 50 + 283 by decide, triRankChunk_add, Nat.zero_add, hTR_m244_332_108_108_50_16_0]
  rw [show 283 = 50 + 233 by decide, triRankChunk_add, Nat.zero_add, hTR_m244_332_108_108_50_16_1]
  rw [show 233 = 50 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_m244_332_108_108_50_16_2]
  rw [show 183 = 50 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_m244_332_108_108_50_16_3]
  rw [show 133 = 50 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_m244_332_108_108_50_16_4]
  rw [show 83 = 50 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_m244_332_108_108_50_16_5]
  exact hTR_m244_332_108_108_50_16_6
private theorem hPK_m244_332_108_108_50_16_0 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 520 0 0 = (648945, 12323216) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_1 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 492 648945 12323216 = (4609811, 98402422) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_2 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 464 4609811 98402422 = (14492142, 343968655) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_3 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 436 14492142 343968655 = (32231275, 845672100) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_4 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 408 32231275 845672100 = (52237517, 1681286075) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_5 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 380 52237517 1681286075 = (70199993, 2861630857) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_6 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 352 70199993 2861630857 = (85852497, 4317361749) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_7 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 324 85852497 4317361749 = (99146071, 5925391081) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_8 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 296 99146071 5925391081 = (110080589, 7553630365) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_9 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 268 110080589 7553630365 = (118656051, 9069972465) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_10 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 240 118656051 9069972465 = (124872457, 10342310245) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_11 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 212 124872457 10342310245 = (128739802, 11240952204) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_12 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 184 128739802 11240952204 = (130518957, 11703660016) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_13 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 156 130518957 11703660016 = (130930620, 11822346139) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_14 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 128 130930620 11822346139 = (130935306, 11823838472) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_15 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 100 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_16 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 72 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_17 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 44 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_18 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 28 16 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem hPK_m244_332_108_108_50_16_19 : pluckerChunk 332 108 108 50 440 16 54 cML_m244_332_108_108_50_16 rIL_m244_332_108_108_50_16 3009 16 0 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
theorem hPK_m244_332_108_108_50_16 : pluckerUGFast 332 108 108 50 440 16 = (130935306, 11823838472) := by
  apply pluckerUGFast_of_chunk hMF_m244_332_108_108_50_16 hsB_m244_332_108_108_50_16 hML_m244_332_108_108_50_16 hRL_m244_332_108_108_50_16
  rw [show 108 + 440 = 28 + 520 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_0]
  rw [show 520 = 28 + 492 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_1]
  rw [show 492 = 28 + 464 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_2]
  rw [show 464 = 28 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_3]
  rw [show 436 = 28 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_4]
  rw [show 408 = 28 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_5]
  rw [show 380 = 28 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_6]
  rw [show 352 = 28 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_7]
  rw [show 324 = 28 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_8]
  rw [show 296 = 28 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_9]
  rw [show 268 = 28 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_10]
  rw [show 240 = 28 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_11]
  rw [show 212 = 28 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_12]
  rw [show 184 = 28 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_13]
  rw [show 156 = 28 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_14]
  rw [show 128 = 28 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_15]
  rw [show 100 = 28 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_16]
  rw [show 72 = 28 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_17]
  rw [show 44 = 28 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m244_332_108_108_50_16_18]
  exact hPK_m244_332_108_108_50_16_19

private def cML_m189_257_83_83_39_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797, 1799]
private def rIL_m189_257_83_83_39_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761]
private theorem hMF_m189_257_83_83_39_1 : cFastB 83 83 39 340 83 83 = 1800 := by decide +kernel
private theorem hsB_m189_257_83_83_39_1 : Nat.sqrt 1800 = 42 := by decide +kernel
private theorem hML_m189_257_83_83_39_1 : buildCMid 83 83 39 340 (nmin (257 + 1) 83) 0 = cML_m189_257_83_83_39_1 := by decide +kernel
private theorem hRL_m189_257_83_83_39_1 : buildRInf 1 1800 200 1 = rIL_m189_257_83_83_39_1 := by decide +kernel
theorem hTS_m189_257_83_83_39_1 : triStatsFast 257 83 83 39 = (389700, 57891000, 20920360) := by decide +kernel
private theorem hTR_m189_257_83_83_39_1_0 : triRankChunk 189 83 83 39 80 178 0 = 1080441 := by decide +kernel
private theorem hTR_m189_257_83_83_39_1_1 : triRankChunk 189 83 83 39 80 98 1080441 = 8887195 := by decide +kernel
private theorem hTR_m189_257_83_83_39_1_2 : triRankChunk 189 83 83 39 80 18 8887195 = 21136570 := by decide +kernel
private theorem hTR_m189_257_83_83_39_1_3 : triRankChunk 189 83 83 39 18 0 21136570 = 21337495 := by decide +kernel
theorem hTR_m189_257_83_83_39_1 : triRankFastB 189 257 83 83 39 = 21337495 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_m189_257_83_83_39_1_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_m189_257_83_83_39_1_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m189_257_83_83_39_1_2]
  exact hTR_m189_257_83_83_39_1_3
private theorem hPK_m189_257_83_83_39_1_0 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 383 0 0 = (1418851, 7095219) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_1 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 343 1418851 7095219 = (9928191, 83566209) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_2 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 303 9928191 83566209 = (24105546, 354159436) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_3 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 263 24105546 354159436 = (36245551, 925491573) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_4 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 223 36245551 925491573 = (45584706, 1723033715) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_5 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 183 45584706 1723033715 = (52043866, 2528988115) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_6 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 143 52043866 2528988115 = (55633136, 3114840202) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_7 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 103 55633136 3114840202 = (56735386, 3334761675) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_8 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 63 56735386 3334761675 = (56773909, 3343766762) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_9 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 40 23 56773909 3343766762 = (56773909, 3343766762) := by decide +kernel
private theorem hPK_m189_257_83_83_39_1_10 : pluckerChunk 257 83 83 39 340 1 42 cML_m189_257_83_83_39_1 rIL_m189_257_83_83_39_1 1800 23 0 56773909 3343766762 = (56773909, 3343766762) := by decide +kernel
theorem hPK_m189_257_83_83_39_1 : pluckerUGFast 257 83 83 39 340 1 = (56773909, 3343766762) := by
  apply pluckerUGFast_of_chunk hMF_m189_257_83_83_39_1 hsB_m189_257_83_83_39_1 hML_m189_257_83_83_39_1 hRL_m189_257_83_83_39_1
  rw [show 83 + 340 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m189_257_83_83_39_1_9]
  exact hPK_m189_257_83_83_39_1_10

private def cML_m167_227_74_74_37_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 778, 814, 849, 883, 916, 948, 979, 1009, 1038, 1066, 1093, 1119, 1144, 1168, 1191, 1213, 1234, 1254, 1273, 1291, 1308, 1324, 1339, 1353, 1366, 1378, 1389, 1399, 1408, 1416, 1423, 1429, 1434, 1438, 1441, 1443]
private def rIL_m167_227_74_74_37_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1140, 1197, 1255, 1313, 1372, 1431]
private theorem hMF_m167_227_74_74_37_37 : cFastB 74 74 37 301 74 74 = 1444 := by decide +kernel
private theorem hsB_m167_227_74_74_37_37 : Nat.sqrt 1444 = 38 := by decide +kernel
private theorem hML_m167_227_74_74_37_37 : buildCMid 74 74 37 301 (nmin (227 + 1) 74) 0 = cML_m167_227_74_74_37_37 := by decide +kernel
private theorem hRL_m167_227_74_74_37_37 : buildRInf 37 1444 200 1 = rIL_m167_227_74_74_37_37 := by decide +kernel
theorem hTS_m167_227_74_74_37_37 : triStatsFast 227 74 74 37 = (275804, 36232487, 13214291) := by decide +kernel
private theorem hTR_m167_227_74_74_37_37_0 : triRankChunk 167 74 74 37 80 148 0 = 1002135 := by decide +kernel
private theorem hTR_m167_227_74_74_37_37_1 : triRankChunk 167 74 74 37 80 68 1002135 = 8009751 := by decide +kernel
private theorem hTR_m167_227_74_74_37_37_2 : triRankChunk 167 74 74 37 68 0 8009751 = 13336726 := by decide +kernel
theorem hTR_m167_227_74_74_37_37 : triRankFastB 167 227 74 74 37 = 13336726 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_74_74_37_37_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_m167_227_74_74_37_37_1]
  exact hTR_m167_227_74_74_37_37_2
private theorem hPK_m167_227_74_74_37_37_0 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 335 0 0 = (1026151, 42083781) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_1 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 295 1026151 42083781 = (6858797, 307636311) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_2 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 255 6858797 307636311 = (13748533, 797875362) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_3 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 215 13748533 797875362 = (18327773, 1305592682) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_4 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 175 18327773 1305592682 = (20597238, 1646033953) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_5 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 135 20597238 1646033953 = (20942761, 1710185857) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_6 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 95 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_7 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 55 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_8 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 40 15 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem hPK_m167_227_74_74_37_37_9 : pluckerChunk 227 74 74 37 301 37 38 cML_m167_227_74_74_37_37 rIL_m167_227_74_74_37_37 1444 15 0 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
theorem hPK_m167_227_74_74_37_37 : pluckerUGFast 227 74 74 37 301 37 = (20942761, 1710185857) := by
  apply pluckerUGFast_of_chunk hMF_m167_227_74_74_37_37 hsB_m167_227_74_74_37_37 hML_m167_227_74_74_37_37 hRL_m167_227_74_74_37_37
  rw [show 74 + 301 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_0]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_1]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_2]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_3]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_4]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_5]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_6]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_7]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m167_227_74_74_37_37_8]
  exact hPK_m167_227_74_74_37_37_9

private def cML_m164_223_72_72_36_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_m164_223_72_72_36_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970, 1010, 1051, 1092, 1134, 1176, 1219, 1262, 1306, 1350]
private theorem hMF_m164_223_72_72_36_20 : cFastB 72 72 36 295 72 72 = 1369 := by decide +kernel
private theorem hsB_m164_223_72_72_36_20 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem hML_m164_223_72_72_36_20 : buildCMid 72 72 36 295 (nmin (223 + 1) 72) 0 = cML_m164_223_72_72_36_20 := by decide +kernel
private theorem hRL_m164_223_72_72_36_20 : buildRInf 20 1369 200 1 = rIL_m164_223_72_72_36_20 := by decide +kernel
theorem hTS_m164_223_72_72_36_20 : triStatsFast 223 72 72 36 = (257372, 33173608, 11999988) := by decide +kernel
private theorem hTR_m164_223_72_72_36_20_0 : triRankChunk 164 72 72 36 80 144 0 = 954704 := by decide +kernel
private theorem hTR_m164_223_72_72_36_20_1 : triRankChunk 164 72 72 36 80 64 954704 = 7681395 := by decide +kernel
private theorem hTR_m164_223_72_72_36_20_2 : triRankChunk 164 72 72 36 64 0 7681395 = 12238265 := by decide +kernel
theorem hTR_m164_223_72_72_36_20 : triRankFastB 164 223 72 72 36 = 12238265 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_20_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_20_1]
  exact hTR_m164_223_72_72_36_20_2
private theorem hPK_m164_223_72_72_36_20_0 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 327 0 0 = (1103501, 26493521) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_1 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 287 1103501 26493521 = (7360650, 206125822) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_2 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 247 7360650 206125822 = (14656733, 601069213) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_3 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 207 14656733 601069213 = (19767673, 1080063953) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_4 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 167 19767673 1080063953 = (22688213, 1468522687) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_5 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 127 22688213 1468522687 = (23532428, 1612063102) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_6 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 87 23532428 1612063102 = (23543162, 1614278309) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_7 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 47 23543162 1614278309 = (23543162, 1614278309) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_8 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 40 7 23543162 1614278309 = (23543162, 1614278309) := by decide +kernel
private theorem hPK_m164_223_72_72_36_20_9 : pluckerChunk 223 72 72 36 295 20 37 cML_m164_223_72_72_36_20 rIL_m164_223_72_72_36_20 1369 7 0 23543162 1614278309 = (23543162, 1614278309) := by decide +kernel
theorem hPK_m164_223_72_72_36_20 : pluckerUGFast 223 72 72 36 295 20 = (23543162, 1614278309) := by
  apply pluckerUGFast_of_chunk hMF_m164_223_72_72_36_20 hsB_m164_223_72_72_36_20 hML_m164_223_72_72_36_20 hRL_m164_223_72_72_36_20
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_20_8]
  exact hPK_m164_223_72_72_36_20_9

private def cML_m155_211_67_67_30_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_m155_211_67_67_30_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167]
private theorem hMF_m155_211_67_67_30_10 : cFastB 67 67 30 278 67 67 = 1178 := by decide +kernel
private theorem hsB_m155_211_67_67_30_10 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_m155_211_67_67_30_10 : buildCMid 67 67 30 278 (nmin (211 + 1) 67) 0 = cML_m155_211_67_67_30_10 := by decide +kernel
private theorem hRL_m155_211_67_67_30_10 : buildRInf 10 1178 200 1 = rIL_m155_211_67_67_30_10 := by decide +kernel
theorem hTS_m155_211_67_67_30_10 : triStatsFast 211 67 67 30 = (210273, 25587927, 9076986) := by decide +kernel
private theorem hTR_m155_211_67_67_30_10_0 : triRankChunk 155 67 67 30 80 132 0 = 849300 := by decide +kernel
private theorem hTR_m155_211_67_67_30_10_1 : triRankChunk 155 67 67 30 80 52 849300 = 6824772 := by decide +kernel
private theorem hTR_m155_211_67_67_30_10_2 : triRankChunk 155 67 67 30 52 0 6824772 = 9467540 := by decide +kernel
theorem hTR_m155_211_67_67_30_10 : triRankFastB 155 211 67 67 30 = 9467540 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_m155_211_67_67_30_10_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_m155_211_67_67_30_10_1]
  exact hTR_m155_211_67_67_30_10_2
private theorem hPK_m155_211_67_67_30_10_0 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 305 0 0 = (1091601, 15292233) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_1 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 265 1091601 15292233 = (6965567, 129172100) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_2 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 225 6965567 129172100 = (13224683, 410070721) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_3 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 185 13224683 410070721 = (17619283, 778911701) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_4 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 145 17619283 778911701 = (20129083, 1087491881) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_5 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 105 20129083 1087491881 = (20871268, 1205743345) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_6 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 65 20871268 1205743345 = (20884953, 1208390332) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_7 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 40 25 20884953 1208390332 = (20884953, 1208390332) := by decide +kernel
private theorem hPK_m155_211_67_67_30_10_8 : pluckerChunk 211 67 67 30 278 10 34 cML_m155_211_67_67_30_10 rIL_m155_211_67_67_30_10 1178 25 0 20884953 1208390332 = (20884953, 1208390332) := by decide +kernel
theorem hPK_m155_211_67_67_30_10 : pluckerUGFast 211 67 67 30 278 10 = (20884953, 1208390332) := by
  apply pluckerUGFast_of_chunk hMF_m155_211_67_67_30_10 hsB_m155_211_67_67_30_10 hML_m155_211_67_67_30_10 hRL_m155_211_67_67_30_10
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_67_67_30_10_7]
  exact hPK_m155_211_67_67_30_10_8

private def cML_m148_202_63_63_28_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_m148_202_63_63_28_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_m148_202_63_63_28_39 : cFastB 63 63 28 265 63 63 = 1044 := by decide +kernel
private theorem hsB_m148_202_63_63_28_39 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_m148_202_63_63_28_39 : buildCMid 63 63 28 265 (nmin (202 + 1) 63) 0 = cML_m148_202_63_63_28_39 := by decide +kernel
private theorem hRL_m148_202_63_63_28_39 : buildRInf 39 1044 200 1 = rIL_m148_202_63_63_28_39 := by decide +kernel
theorem hTS_m148_202_63_63_28_39 : triStatsFast 202 63 63 28 = (179046, 20810748, 7264558) := by decide +kernel
private theorem hTR_m148_202_63_63_28_39_0 : triRankChunk 148 63 63 28 80 123 0 = 764371 := by decide +kernel
private theorem hTR_m148_202_63_63_28_39_1 : triRankChunk 148 63 63 28 80 43 764371 = 6114096 := by decide +kernel
private theorem hTR_m148_202_63_63_28_39_2 : triRankChunk 148 63 63 28 43 0 6114096 = 7697021 := by decide +kernel
theorem hTR_m148_202_63_63_28_39 : triRankFastB 148 202 63 63 28 = 7697021 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_63_63_28_39_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_63_63_28_39_1]
  exact hTR_m148_202_63_63_28_39_2
private theorem hPK_m148_202_63_63_28_39_0 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 288 0 0 = (865501, 37232480) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_1 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 248 865501 37232480 = (5078626, 249909506) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_2 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 208 5078626 249909506 = (8748066, 553315506) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_3 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 168 8748066 553315506 = (10747106, 796987085) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_4 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 128 10747106 796987085 = (11192881, 867235394) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_5 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 88 11192881 867235394 = (11192881, 867235394) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_6 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 48 11192881 867235394 = (11192881, 867235394) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_7 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 40 8 11192881 867235394 = (11192881, 867235394) := by decide +kernel
private theorem hPK_m148_202_63_63_28_39_8 : pluckerChunk 202 63 63 28 265 39 32 cML_m148_202_63_63_28_39 rIL_m148_202_63_63_28_39 1044 8 0 11192881 867235394 = (11192881, 867235394) := by decide +kernel
theorem hPK_m148_202_63_63_28_39 : pluckerUGFast 202 63 63 28 265 39 = (11192881, 867235394) := by
  apply pluckerUGFast_of_chunk hMF_m148_202_63_63_28_39 hsB_m148_202_63_63_28_39 hML_m148_202_63_63_28_39 hRL_m148_202_63_63_28_39
  rw [show 63 + 265 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_39_7]
  exact hPK_m148_202_63_63_28_39_8

private def cML_m140_190_60_60_28_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_m140_190_60_60_28_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_m140_190_60_60_28_37 : cFastB 60 60 28 250 60 60 = 957 := by decide +kernel
private theorem hsB_m140_190_60_60_28_37 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_m140_190_60_60_28_37 : buildCMid 60 60 28 250 (nmin (190 + 1) 60) 0 = cML_m140_190_60_60_28_37 := by decide +kernel
private theorem hRL_m140_190_60_60_28_37 : buildRInf 37 957 200 1 = rIL_m140_190_60_60_28_37 := by decide +kernel
theorem hTS_m140_190_60_60_28_37 : triStatsFast 190 60 60 28 = (154077, 16871591, 5971970) := by decide +kernel
private theorem hTR_m140_190_60_60_28_37_0 : triRankChunk 140 60 60 28 80 111 0 = 783291 := by decide +kernel
private theorem hTR_m140_190_60_60_28_37_1 : triRankChunk 140 60 60 28 80 31 783291 = 5661120 := by decide +kernel
private theorem hTR_m140_190_60_60_28_37_2 : triRankChunk 140 60 60 28 31 0 5661120 = 6301759 := by decide +kernel
theorem hTR_m140_190_60_60_28_37 : triRankFastB 140 190 60 60 28 = 6301759 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_190_60_60_28_37_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_190_60_60_28_37_1]
  exact hTR_m140_190_60_60_28_37_2
private theorem hPK_m140_190_60_60_28_37_0 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 40 270 0 0 = (806001, 33063588) := by decide +kernel
private theorem hPK_m140_190_60_60_28_37_1 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 40 230 806001 33063588 = (4491555, 215564181) := by decide +kernel
private theorem hPK_m140_190_60_60_28_37_2 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 40 190 4491555 215564181 = (7431855, 459717421) := by decide +kernel
private theorem hPK_m140_190_60_60_28_37_3 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 40 150 7431855 459717421 = (8841105, 631340579) := by decide +kernel
private theorem hPK_m140_190_60_60_28_37_4 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 40 110 8841105 631340579 = (9010050, 657653303) := by decide +kernel
private theorem hPK_m140_190_60_60_28_37_5 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 40 70 9010050 657653303 = (9010050, 657653303) := by decide +kernel
private theorem hPK_m140_190_60_60_28_37_6 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 40 30 9010050 657653303 = (9010050, 657653303) := by decide +kernel
private theorem hPK_m140_190_60_60_28_37_7 : pluckerChunk 190 60 60 28 250 37 30 cML_m140_190_60_60_28_37 rIL_m140_190_60_60_28_37 957 30 0 9010050 657653303 = (9010050, 657653303) := by decide +kernel
theorem hPK_m140_190_60_60_28_37 : pluckerUGFast 190 60 60 28 250 37 = (9010050, 657653303) := by
  apply pluckerUGFast_of_chunk hMF_m140_190_60_60_28_37 hsB_m140_190_60_60_28_37 hML_m140_190_60_60_28_37 hRL_m140_190_60_60_28_37
  rw [show 60 + 250 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_37_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_37_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_37_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_37_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_37_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_37_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_37_6]
  exact hPK_m140_190_60_60_28_37_7

private def cML_m137_187_58_58_26_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_m137_187_58_58_26_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867]
private theorem hMF_m137_187_58_58_26_21 : cFastB 58 58 26 245 58 58 = 891 := by decide +kernel
private theorem hsB_m137_187_58_58_26_21 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_m137_187_58_58_26_21 : buildCMid 58 58 26 245 (nmin (187 + 1) 58) 0 = cML_m137_187_58_58_26_21 := by decide +kernel
private theorem hRL_m137_187_58_58_26_21 : buildRInf 21 891 200 1 = rIL_m137_187_58_58_26_21 := by decide +kernel
theorem hTS_m137_187_58_58_26_21 : triStatsFast 187 58 58 26 = (141669, 15232833, 5294376) := by decide +kernel
private theorem hTR_m137_187_58_58_26_21_0 : triRankChunk 137 58 58 26 80 108 0 = 709104 := by decide +kernel
private theorem hTR_m137_187_58_58_26_21_1 : triRankChunk 137 58 58 26 80 28 709104 = 5171403 := by decide +kernel
private theorem hTR_m137_187_58_58_26_21_2 : triRankChunk 137 58 58 26 28 0 5171403 = 5645298 := by decide +kernel
theorem hTR_m137_187_58_58_26_21 : triRankFastB 137 187 58 58 26 = 5645298 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_m137_187_58_58_26_21_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_m137_187_58_58_26_21_1]
  exact hTR_m137_187_58_58_26_21_2
private theorem hPK_m137_187_58_58_26_21_0 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 40 263 0 0 = (883351, 22099229) := by decide +kernel
private theorem hPK_m137_187_58_58_26_21_1 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 40 223 883351 22099229 = (4818558, 156396797) := by decide +kernel
private theorem hPK_m137_187_58_58_26_21_2 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 40 183 4818558 156396797 = (8007698, 374708397) := by decide +kernel
private theorem hPK_m137_187_58_58_26_21_3 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 40 143 8007698 374708397 = (9771238, 564456797) := by decide +kernel
private theorem hPK_m137_187_58_58_26_21_4 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 40 103 9771238 564456797 = (10191698, 624630648) := by decide +kernel
private theorem hPK_m137_187_58_58_26_21_5 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 40 63 10191698 624630648 = (10191809, 624650921) := by decide +kernel
private theorem hPK_m137_187_58_58_26_21_6 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 40 23 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem hPK_m137_187_58_58_26_21_7 : pluckerChunk 187 58 58 26 245 21 29 cML_m137_187_58_58_26_21 rIL_m137_187_58_58_26_21 891 23 0 10191809 624650921 = (10191809, 624650921) := by decide +kernel
theorem hPK_m137_187_58_58_26_21 : pluckerUGFast 187 58 58 26 245 21 = (10191809, 624650921) := by
  apply pluckerUGFast_of_chunk hMF_m137_187_58_58_26_21 hsB_m137_187_58_58_26_21 hML_m137_187_58_58_26_21 hRL_m137_187_58_58_26_21
  rw [show 58 + 245 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_21_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_21_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_21_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_21_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_21_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_21_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_187_58_58_26_21_6]
  exact hPK_m137_187_58_58_26_21_7

private def cML_m133_182_56_56_24_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822, 824]
private def rIL_m133_182_56_56_24_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822]
private theorem hMF_m133_182_56_56_24_24 : cFastB 56 56 24 238 56 56 = 825 := by decide +kernel
private theorem hsB_m133_182_56_56_24_24 : Nat.sqrt 825 = 28 := by decide +kernel
private theorem hML_m133_182_56_56_24_24 : buildCMid 56 56 24 238 (nmin (182 + 1) 56) 0 = cML_m133_182_56_56_24_24 := by decide +kernel
private theorem hRL_m133_182_56_56_24_24 : buildRInf 24 825 200 1 = rIL_m133_182_56_56_24_24 := by decide +kernel
theorem hTS_m133_182_56_56_24_24 : triStatsFast 182 56 56 24 = (127875, 13368025, 4594300) := by decide +kernel
private theorem hTR_m133_182_56_56_24_24_0 : triRankChunk 133 56 56 24 80 103 0 = 664384 := by decide +kernel
private theorem hTR_m133_182_56_56_24_24_1 : triRankChunk 133 56 56 24 80 23 664384 = 4670659 := by decide +kernel
private theorem hTR_m133_182_56_56_24_24_2 : triRankChunk 133 56 56 24 23 0 4670659 = 4938609 := by decide +kernel
theorem hTR_m133_182_56_56_24_24 : triRankFastB 133 182 56 56 24 = 4938609 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_56_56_24_24_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_56_56_24_24_1]
  exact hTR_m133_182_56_56_24_24_2
private theorem hPK_m133_182_56_56_24_24_0 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 40 254 0 0 = (835751, 23417770) := by decide +kernel
private theorem hPK_m133_182_56_56_24_24_1 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 40 214 835751 23417770 = (4325984, 156722083) := by decide +kernel
private theorem hPK_m133_182_56_56_24_24_2 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 40 174 4325984 156722083 = (6974364, 351576483) := by decide +kernel
private theorem hPK_m133_182_56_56_24_24_3 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 40 134 6974364 351576483 = (8302745, 500900956) := by decide +kernel
private theorem hPK_m133_182_56_56_24_24_4 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 40 94 8302745 500900956 = (8498239, 529506678) := by decide +kernel
private theorem hPK_m133_182_56_56_24_24_5 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 40 54 8498239 529506678 = (8498239, 529506678) := by decide +kernel
private theorem hPK_m133_182_56_56_24_24_6 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 40 14 8498239 529506678 = (8498239, 529506678) := by decide +kernel
private theorem hPK_m133_182_56_56_24_24_7 : pluckerChunk 182 56 56 24 238 24 28 cML_m133_182_56_56_24_24 rIL_m133_182_56_56_24_24 825 14 0 8498239 529506678 = (8498239, 529506678) := by decide +kernel
theorem hPK_m133_182_56_56_24_24 : pluckerUGFast 182 56 56 24 238 24 = (8498239, 529506678) := by
  apply pluckerUGFast_of_chunk hMF_m133_182_56_56_24_24 hsB_m133_182_56_56_24_24 hML_m133_182_56_56_24_24 hRL_m133_182_56_56_24_24
  rw [show 56 + 238 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_24_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_24_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_24_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_24_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_24_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_24_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_56_56_24_24_6]
  exact hPK_m133_182_56_56_24_24_7

private def cML_m129_176_53_53_20_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_m129_176_53_53_20_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700]
private theorem hMF_m129_176_53_53_20_24 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem hsB_m129_176_53_53_20_24 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem hML_m129_176_53_53_20_24 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_m129_176_53_53_20_24 := by decide +kernel
private theorem hRL_m129_176_53_53_20_24 : buildRInf 24 714 200 1 = rIL_m129_176_53_53_20_24 := by decide +kernel
theorem hTS_m129_176_53_53_20_24 : triStatsFast 176 53 53 20 = (107457, 10832570, 3595508) := by decide +kernel
private theorem hTR_m129_176_53_53_20_24_0 : triRankChunk 129 53 53 20 80 97 0 = 599434 := by decide +kernel
private theorem hTR_m129_176_53_53_20_24_1 : triRankChunk 129 53 53 20 80 17 599434 = 3947358 := by decide +kernel
private theorem hTR_m129_176_53_53_20_24_2 : triRankChunk 129 53 53 20 17 0 3947358 = 4060731 := by decide +kernel
theorem hTR_m129_176_53_53_20_24 : triRankFastB 129 176 53 53 20 = 4060731 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_m129_176_53_53_20_24_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_m129_176_53_53_20_24_1]
  exact hTR_m129_176_53_53_20_24_2
private theorem hPK_m129_176_53_53_20_24_0 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 40 242 0 0 = (800051, 22419136) := by decide +kernel
private theorem hPK_m129_176_53_53_20_24_1 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 40 202 800051 22419136 = (3756974, 140448770) := by decide +kernel
private theorem hPK_m129_176_53_53_20_24_2 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 40 162 3756974 140448770 = (5831334, 299290430) := by decide +kernel
private theorem hPK_m129_176_53_53_20_24_3 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 40 122 5831334 299290430 = (6763550, 406482827) := by decide +kernel
private theorem hPK_m129_176_53_53_20_24_4 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 40 82 6763550 406482827 = (6839528, 417741533) := by decide +kernel
private theorem hPK_m129_176_53_53_20_24_5 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 40 42 6839528 417741533 = (6839528, 417741533) := by decide +kernel
private theorem hPK_m129_176_53_53_20_24_6 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 40 2 6839528 417741533 = (6839528, 417741533) := by decide +kernel
private theorem hPK_m129_176_53_53_20_24_7 : pluckerChunk 176 53 53 20 229 24 26 cML_m129_176_53_53_20_24 rIL_m129_176_53_53_20_24 714 2 0 6839528 417741533 = (6839528, 417741533) := by decide +kernel
theorem hPK_m129_176_53_53_20_24 : pluckerUGFast 176 53 53 20 229 24 = (6839528, 417741533) := by
  apply pluckerUGFast_of_chunk hMF_m129_176_53_53_20_24 hsB_m129_176_53_53_20_24 hML_m129_176_53_53_20_24 hRL_m129_176_53_53_20_24
  rw [show 53 + 229 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_24_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_24_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_24_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_24_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_24_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_24_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_24_6]
  exact hPK_m129_176_53_53_20_24_7

private def cML_m120_164_50_50_20_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_m120_164_50_50_20_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem hMF_m120_164_50_50_20_20 : cFastB 50 50 20 214 50 50 = 651 := by decide +kernel
private theorem hsB_m120_164_50_50_20_20 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_m120_164_50_50_20_20 : buildCMid 50 50 20 214 (nmin (164 + 1) 50) 0 = cML_m120_164_50_50_20_20 := by decide +kernel
private theorem hRL_m120_164_50_50_20_20 : buildRInf 20 651 200 1 = rIL_m120_164_50_50_20_20 := by decide +kernel
theorem hTS_m120_164_50_50_20_20 : triStatsFast 164 50 50 20 = (91140, 8574755, 2898350) := by decide +kernel
private theorem hTR_m120_164_50_50_20_20_0 : triRankChunk 120 50 50 20 80 85 0 = 592556 := by decide +kernel
private theorem hTR_m120_164_50_50_20_20_1 : triRankChunk 120 50 50 20 80 5 592556 = 3185871 := by decide +kernel
private theorem hTR_m120_164_50_50_20_20_2 : triRankChunk 120 50 50 20 5 0 3185871 = 3189966 := by decide +kernel
theorem hTR_m120_164_50_50_20_20 : triRankFastB 120 164 50 50 20 = 3189966 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_50_50_20_20_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_m120_164_50_50_20_20_1]
  exact hTR_m120_164_50_50_20_20_2
private theorem hPK_m120_164_50_50_20_20_0 : pluckerChunk 164 50 50 20 214 20 25 cML_m120_164_50_50_20_20 rIL_m120_164_50_50_20_20 651 40 224 0 0 = (752451, 18077820) := by decide +kernel
private theorem hPK_m120_164_50_50_20_20_1 : pluckerChunk 164 50 50 20 214 20 25 cML_m120_164_50_50_20_20 rIL_m120_164_50_50_20_20 651 40 184 752451 18077820 = (3307880, 113000784) := by decide +kernel
private theorem hPK_m120_164_50_50_20_20_2 : pluckerChunk 164 50 50 20 214 20 25 cML_m120_164_50_50_20_20 rIL_m120_164_50_50_20_20 651 40 144 3307880 113000784 = (4970660, 236984644) := by decide +kernel
private theorem hPK_m120_164_50_50_20_20_3 : pluckerChunk 164 50 50 20 214 20 25 cML_m120_164_50_50_20_20 rIL_m120_164_50_50_20_20 651 40 104 4970660 236984644 = (5595936, 307013766) := by decide +kernel
private theorem hPK_m120_164_50_50_20_20_4 : pluckerChunk 164 50 50 20 214 20 25 cML_m120_164_50_50_20_20 rIL_m120_164_50_50_20_20 651 40 64 5595936 307013766 = (5613470, 309560386) := by decide +kernel
private theorem hPK_m120_164_50_50_20_20_5 : pluckerChunk 164 50 50 20 214 20 25 cML_m120_164_50_50_20_20 rIL_m120_164_50_50_20_20 651 40 24 5613470 309560386 = (5613470, 309560386) := by decide +kernel
private theorem hPK_m120_164_50_50_20_20_6 : pluckerChunk 164 50 50 20 214 20 25 cML_m120_164_50_50_20_20 rIL_m120_164_50_50_20_20 651 24 0 5613470 309560386 = (5613470, 309560386) := by decide +kernel
theorem hPK_m120_164_50_50_20_20 : pluckerUGFast 164 50 50 20 214 20 = (5613470, 309560386) := by
  apply pluckerUGFast_of_chunk hMF_m120_164_50_50_20_20 hsB_m120_164_50_50_20_20 hML_m120_164_50_50_20_20 hRL_m120_164_50_50_20_20
  rw [show 50 + 214 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_20_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_20_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_20_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_20_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_20_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m120_164_50_50_20_20_5]
  exact hPK_m120_164_50_50_20_20_6

private def cML_m107_146_44_44_18_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_m107_146_44_44_18_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem hMF_m107_146_44_44_18_18 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem hsB_m107_146_44_44_18_18 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_m107_146_44_44_18_18 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_m107_146_44_44_18_18 := by decide +kernel
private theorem hRL_m107_146_44_44_18_18 : buildRInf 18 513 200 1 = rIL_m107_146_44_44_18_18 := by decide +kernel
theorem hTS_m107_146_44_44_18_18 : triStatsFast 146 44 44 18 = (64125, 5363244, 1798863) := by decide +kernel
private theorem hTR_m107_146_44_44_18_18_0 : triRankChunk 107 44 44 18 80 67 0 = 533603 := by decide +kernel
private theorem hTR_m107_146_44_44_18_18_1 : triRankChunk 107 44 44 18 67 0 533603 = 2011224 := by decide +kernel
theorem hTR_m107_146_44_44_18_18 : triRankFastB 107 146 44 44 18 = 2011224 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_m107_146_44_44_18_18_0]
  exact hTR_m107_146_44_44_18_18_1
private theorem hPK_m107_146_44_44_18_18_0 : pluckerChunk 146 44 44 18 190 18 22 cML_m107_146_44_44_18_18 rIL_m107_146_44_44_18_18 513 40 194 0 0 = (656905, 14476651) := by decide +kernel
private theorem hPK_m107_146_44_44_18_18_1 : pluckerChunk 146 44 44 18 190 18 22 cML_m107_146_44_44_18_18 rIL_m107_146_44_44_18_18 513 40 154 656905 14476651 = (2391886, 81413810) := by decide +kernel
private theorem hPK_m107_146_44_44_18_18_2 : pluckerChunk 146 44 44 18 190 18 22 cML_m107_146_44_44_18_18 rIL_m107_146_44_44_18_18 513 40 114 2391886 81413810 = (3327506, 153485970) := by decide +kernel
private theorem hPK_m107_146_44_44_18_18_3 : pluckerChunk 146 44 44 18 190 18 22 cML_m107_146_44_44_18_18 rIL_m107_146_44_44_18_18 513 40 74 3327506 153485970 = (3505866, 173221678) := by decide +kernel
private theorem hPK_m107_146_44_44_18_18_4 : pluckerChunk 146 44 44 18 190 18 22 cML_m107_146_44_44_18_18 rIL_m107_146_44_44_18_18 513 40 34 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem hPK_m107_146_44_44_18_18_5 : pluckerChunk 146 44 44 18 190 18 22 cML_m107_146_44_44_18_18 rIL_m107_146_44_44_18_18 513 34 0 3505866 173221678 = (3505866, 173221678) := by decide +kernel
theorem hPK_m107_146_44_44_18_18 : pluckerUGFast 146 44 44 18 190 18 = (3505866, 173221678) := by
  apply pluckerUGFast_of_chunk hMF_m107_146_44_44_18_18 hsB_m107_146_44_44_18_18 hML_m107_146_44_44_18_18 hRL_m107_146_44_44_18_18
  rw [show 44 + 190 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_18_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_18_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_18_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_18_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_m107_146_44_44_18_18_4]
  exact hPK_m107_146_44_44_18_18_5

private def cML_m95_130_39_39_16_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_m95_130_39_39_16_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_m95_130_39_39_16_16 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem hsB_m95_130_39_39_16_16 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_m95_130_39_39_16_16 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_m95_130_39_39_16_16 := by decide +kernel
private theorem hRL_m95_130_39_39_16_16 : buildRInf 16 408 200 1 = rIL_m95_130_39_39_16_16 := by decide +kernel
theorem hTS_m95_130_39_39_16_16 : triStatsFast 130 39 39 16 = (45492, 3385856, 1130704) := by decide +kernel
private theorem hTR_m95_130_39_39_16_16_0 : triRankChunk 95 39 39 16 80 51 0 = 475242 := by decide +kernel
private theorem hTR_m95_130_39_39_16_16_1 : triRankChunk 95 39 39 16 51 0 475242 = 1264246 := by decide +kernel
theorem hTR_m95_130_39_39_16_16 : triRankFastB 95 130 39 39 16 = 1264246 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_m95_130_39_39_16_16_0]
  exact hTR_m95_130_39_39_16_16_1
private theorem hPK_m95_130_39_39_16_16_0 : pluckerChunk 130 39 39 16 169 16 20 cML_m95_130_39_39_16_16 rIL_m95_130_39_39_16_16 408 40 168 0 0 = (570516, 11462870) := by decide +kernel
private theorem hPK_m95_130_39_39_16_16_1 : pluckerChunk 130 39 39 16 169 16 20 cML_m95_130_39_39_16_16 rIL_m95_130_39_39_16_16 408 40 128 570516 11462870 = (1707846, 57164009) := by decide +kernel
private theorem hPK_m95_130_39_39_16_16_2 : pluckerChunk 130 39 39 16 169 16 20 cML_m95_130_39_39_16_16 rIL_m95_130_39_39_16_16 408 40 88 1707846 57164009 = (2192487, 94959624) := by decide +kernel
private theorem hPK_m95_130_39_39_16_16_3 : pluckerChunk 130 39 39 16 169 16 20 cML_m95_130_39_39_16_16 rIL_m95_130_39_39_16_16 408 40 48 2192487 94959624 = (2218092, 97759205) := by decide +kernel
private theorem hPK_m95_130_39_39_16_16_4 : pluckerChunk 130 39 39 16 169 16 20 cML_m95_130_39_39_16_16 rIL_m95_130_39_39_16_16 408 40 8 2218092 97759205 = (2218092, 97759205) := by decide +kernel
private theorem hPK_m95_130_39_39_16_16_5 : pluckerChunk 130 39 39 16 169 16 20 cML_m95_130_39_39_16_16 rIL_m95_130_39_39_16_16 408 8 0 2218092 97759205 = (2218092, 97759205) := by decide +kernel
theorem hPK_m95_130_39_39_16_16 : pluckerUGFast 130 39 39 16 169 16 = (2218092, 97759205) := by
  apply pluckerUGFast_of_chunk hMF_m95_130_39_39_16_16 hsB_m95_130_39_39_16_16 hML_m95_130_39_39_16_16 hRL_m95_130_39_39_16_16
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_16_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_16_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_16_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_16_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_39_39_16_16_4]
  exact hPK_m95_130_39_39_16_16_5

private def cML_m82_112_34_34_15_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_m82_112_34_34_15_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem hMF_m82_112_34_34_15_7 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem hsB_m82_112_34_34_15_7 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_m82_112_34_34_15_7 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_m82_112_34_34_15_7 := by decide +kernel
private theorem hRL_m82_112_34_34_15_7 : buildRInf 7 320 200 1 = rIL_m82_112_34_34_15_7 := by decide +kernel
theorem hTS_m82_112_34_34_15_7 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem hTR_m82_112_34_34_15_7_0 : triRankChunk 82 34 34 15 80 33 0 = 434981 := by decide +kernel
private theorem hTR_m82_112_34_34_15_7_1 : triRankChunk 82 34 34 15 33 0 434981 = 738150 := by decide +kernel
theorem hTR_m82_112_34_34_15_7 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_m82_112_34_34_15_7_0]
  exact hTR_m82_112_34_34_15_7_1
private theorem hPK_m82_112_34_34_15_7_0 : pluckerChunk 112 34 34 15 146 7 17 cML_m82_112_34_34_15_7 rIL_m82_112_34_34_15_7 320 40 140 0 0 = (493802, 5706141) := by decide +kernel
private theorem hPK_m82_112_34_34_15_7_1 : pluckerChunk 112 34 34 15 146 7 17 cML_m82_112_34_34_15_7 rIL_m82_112_34_34_15_7 320 40 100 493802 5706141 = (1268429, 31607466) := by decide +kernel
private theorem hPK_m82_112_34_34_15_7_2 : pluckerChunk 112 34 34 15 146 7 17 cML_m82_112_34_34_15_7 rIL_m82_112_34_34_15_7 320 40 60 1268429 31607466 = (1534747, 50132384) := by decide +kernel
private theorem hPK_m82_112_34_34_15_7_3 : pluckerChunk 112 34 34 15 146 7 17 cML_m82_112_34_34_15_7 rIL_m82_112_34_34_15_7 320 40 20 1534747 50132384 = (1538067, 50465549) := by decide +kernel
private theorem hPK_m82_112_34_34_15_7_4 : pluckerChunk 112 34 34 15 146 7 17 cML_m82_112_34_34_15_7 rIL_m82_112_34_34_15_7 320 20 0 1538067 50465549 = (1538067, 50465549) := by decide +kernel
theorem hPK_m82_112_34_34_15_7 : pluckerUGFast 112 34 34 15 146 7 = (1538067, 50465549) := by
  apply pluckerUGFast_of_chunk hMF_m82_112_34_34_15_7 hsB_m82_112_34_34_15_7 hML_m82_112_34_34_15_7 hRL_m82_112_34_34_15_7
  rw [show 34 + 146 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_7_0]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_7_1]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_7_2]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_7_3]
  exact hPK_m82_112_34_34_15_7_4

private def cML_m74_101_30_30_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_m74_101_30_30_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem hMF_m74_101_30_30_13_13 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem hsB_m74_101_30_30_13_13 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_m74_101_30_30_13_13 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_m74_101_30_30_13_13 := by decide +kernel
private theorem hRL_m74_101_30_30_13_13 : buildRInf 13 252 200 1 = rIL_m74_101_30_30_13_13 := by decide +kernel
theorem hTS_m74_101_30_30_13_13 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem hTR_m74_101_30_30_13_13_0 : triRankChunk 74 30 30 13 80 22 0 = 367983 := by decide +kernel
private theorem hTR_m74_101_30_30_13_13_1 : triRankChunk 74 30 30 13 22 0 367983 = 478236 := by decide +kernel
theorem hTR_m74_101_30_30_13_13 : triRankFastB 74 101 30 30 13 = 478236 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_m74_101_30_30_13_13_0]
  exact hTR_m74_101_30_30_13_13_1
private theorem hPK_m74_101_30_30_13_13_0 : pluckerChunk 101 30 30 13 131 13 15 cML_m74_101_30_30_13_13 rIL_m74_101_30_30_13_13 252 40 121 0 0 = (359416, 6737109) := by decide +kernel
private theorem hPK_m74_101_30_30_13_13_1 : pluckerChunk 101 30 30 13 131 13 15 cML_m74_101_30_30_13_13 rIL_m74_101_30_30_13_13 252 40 81 359416 6737109 = (765576, 24481949) := by decide +kernel
private theorem hPK_m74_101_30_30_13_13_2 : pluckerChunk 101 30 30 13 131 13 15 cML_m74_101_30_30_13_13 rIL_m74_101_30_30_13_13 252 40 41 765576 24481949 = (819910, 28563655) := by decide +kernel
private theorem hPK_m74_101_30_30_13_13_3 : pluckerChunk 101 30 30 13 131 13 15 cML_m74_101_30_30_13_13 rIL_m74_101_30_30_13_13 252 40 1 819910 28563655 = (819910, 28563655) := by decide +kernel
private theorem hPK_m74_101_30_30_13_13_4 : pluckerChunk 101 30 30 13 131 13 15 cML_m74_101_30_30_13_13 rIL_m74_101_30_30_13_13 252 1 0 819910 28563655 = (819910, 28563655) := by decide +kernel
theorem hPK_m74_101_30_30_13_13 : pluckerUGFast 101 30 30 13 131 13 = (819910, 28563655) := by
  apply pluckerUGFast_of_chunk hMF_m74_101_30_30_13_13 hsB_m74_101_30_30_13_13 hML_m74_101_30_30_13_13 hRL_m74_101_30_30_13_13
  rw [show 30 + 131 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_13_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_13_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_13_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_m74_101_30_30_13_13_3]
  exact hPK_m74_101_30_30_13_13_4

private def cML_m69_94_28_28_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_m69_94_28_28_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem hMF_m69_94_28_28_12_12 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem hsB_m69_94_28_28_12_12 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem hML_m69_94_28_28_12_12 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_m69_94_28_28_12_12 := by decide +kernel
private theorem hRL_m69_94_28_28_12_12 : buildRInf 12 221 200 1 = rIL_m69_94_28_28_12_12 := by decide +kernel
theorem hTS_m69_94_28_28_12_12 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem hTR_m69_94_28_28_12_12_0 : triRankChunk 69 28 28 12 80 15 0 = 325594 := by decide +kernel
private theorem hTR_m69_94_28_28_12_12_1 : triRankChunk 69 28 28 12 15 0 325594 = 365153 := by decide +kernel
theorem hTR_m69_94_28_28_12_12 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_m69_94_28_28_12_12_0]
  exact hTR_m69_94_28_28_12_12_1
private theorem hPK_m69_94_28_28_12_12_0 : pluckerChunk 94 28 28 12 122 12 14 cML_m69_94_28_28_12_12 rIL_m69_94_28_28_12_12 221 40 110 0 0 = (306988, 5628269) := by decide +kernel
private theorem hPK_m69_94_28_28_12_12_1 : pluckerChunk 94 28 28 12 122 12 14 cML_m69_94_28_28_12_12 rIL_m69_94_28_28_12_12 221 40 70 306988 5628269 = (603328, 18610949) := by decide +kernel
private theorem hPK_m69_94_28_28_12_12_2 : pluckerChunk 94 28 28 12 122 12 14 cML_m69_94_28_28_12_12 rIL_m69_94_28_28_12_12 221 40 30 603328 18610949 = (625424, 20246996) := by decide +kernel
private theorem hPK_m69_94_28_28_12_12_3 : pluckerChunk 94 28 28 12 122 12 14 cML_m69_94_28_28_12_12 rIL_m69_94_28_28_12_12 221 30 0 625424 20246996 = (625424, 20246996) := by decide +kernel
theorem hPK_m69_94_28_28_12_12 : pluckerUGFast 94 28 28 12 122 12 = (625424, 20246996) := by
  apply pluckerUGFast_of_chunk hMF_m69_94_28_28_12_12 hsB_m69_94_28_28_12_12 hML_m69_94_28_28_12_12 hRL_m69_94_28_28_12_12
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_12_12_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_12_12_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_12_12_2]
  exact hPK_m69_94_28_28_12_12_3

private def cML_m63_86_25_25_11_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_m63_86_25_25_11_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem hMF_m63_86_25_25_11_11 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem hsB_m63_86_25_25_11_11 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_m63_86_25_25_11_11 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_m63_86_25_25_11_11 := by decide +kernel
private theorem hRL_m63_86_25_25_11_11 : buildRInf 11 180 200 1 = rIL_m63_86_25_25_11_11 := by decide +kernel
theorem hTS_m63_86_25_25_11_11 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem hTR_m63_86_25_25_11_11_0 : triRankChunk 63 25 25 11 80 7 0 = 245489 := by decide +kernel
private theorem hTR_m63_86_25_25_11_11_1 : triRankChunk 63 25 25 11 7 0 245489 = 250403 := by decide +kernel
theorem hTR_m63_86_25_25_11_11 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_m63_86_25_25_11_11_0]
  exact hTR_m63_86_25_25_11_11_1
private theorem hPK_m63_86_25_25_11_11_0 : pluckerChunk 86 25 25 11 111 11 13 cML_m63_86_25_25_11_11 rIL_m63_86_25_25_11_11 180 40 96 0 0 = (242228, 4428102) := by decide +kernel
private theorem hPK_m63_86_25_25_11_11_1 : pluckerChunk 86 25 25 11 111 11 13 cML_m63_86_25_25_11_11 rIL_m63_86_25_25_11_11 180 40 56 242228 4428102 = (424987, 12505661) := by decide +kernel
private theorem hPK_m63_86_25_25_11_11_2 : pluckerChunk 86 25 25 11 111 11 13 cML_m63_86_25_25_11_11 rIL_m63_86_25_25_11_11 180 40 16 424987 12505661 = (428787, 12786498) := by decide +kernel
private theorem hPK_m63_86_25_25_11_11_3 : pluckerChunk 86 25 25 11 111 11 13 cML_m63_86_25_25_11_11 rIL_m63_86_25_25_11_11 180 16 0 428787 12786498 = (428787, 12786498) := by decide +kernel
theorem hPK_m63_86_25_25_11_11 : pluckerUGFast 86 25 25 11 111 11 = (428787, 12786498) := by
  apply pluckerUGFast_of_chunk hMF_m63_86_25_25_11_11 hsB_m63_86_25_25_11_11 hML_m63_86_25_25_11_11 hRL_m63_86_25_25_11_11
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_11_11_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_11_11_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_25_25_11_11_2]
  exact hPK_m63_86_25_25_11_11_3

end Koala7039
