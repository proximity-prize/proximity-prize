import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem stats0 : triStatsFast 247 80 80 38 = (348816, 49819757, 18054426) := by decide +kernel
private theorem rank0_0 : triRankChunk 182 80 80 38 70 178 0 = 714576 := by decide +kernel
private theorem rank0_1 : triRankChunk 182 80 80 38 70 108 714576 = 5826167 := by decide +kernel
private theorem rank0_2 : triRankChunk 182 80 80 38 70 38 5826167 = 16910461 := by decide +kernel
private theorem rank0_3 : triRankChunk 182 80 80 38 38 0 16910461 = 18434451 := by decide +kernel
private theorem rank0 : triRankFastB 182 247 80 80 38 = 18434451 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank0_0]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank0_1]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank0_2]
  exact rank0_3
private def cML_ug0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 974, 1011, 1047, 1082, 1116, 1149, 1181, 1212, 1242, 1271, 1299, 1326, 1352, 1377, 1401, 1424, 1446, 1467, 1487, 1506, 1524, 1541, 1557, 1572, 1586, 1599, 1611, 1622, 1632, 1641, 1649, 1656, 1662, 1667, 1671, 1674, 1676]
private def rIL_ug0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663]
private theorem cMF_ug0 : cFastB 80 80 38 327 80 80 = 1677 := by decide +kernel
private theorem root_ug0 : Nat.sqrt 1677 = 40 := by decide +kernel
private theorem cm_ug0 : buildCMid 80 80 38 327 (nmin (247 + 1) 80) 0 = cML_ug0 := by decide +kernel
private theorem rl_ug0 : buildRInf 3 1677 200 1 = rIL_ug0 := by decide +kernel
private theorem ug0_0 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 381 0 0 = (402633, 2345664) := by decide +kernel
private theorem ug0_1 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 355 402633 2345664 = (2817981, 22599852) := by decide +kernel
private theorem ug0_2 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 329 2817981 22599852 = (8750989, 89704532) := by decide +kernel
private theorem ug0_3 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 303 8750989 89704532 = (17019285, 239592969) := by decide +kernel
private theorem ug0_4 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 277 17019285 239592969 = (24555629, 502894505) := by decide +kernel
private theorem ug0_5 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 251 24555629 502894505 = (31064642, 881257489) := by decide +kernel
private theorem ug0_6 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 225 31064642 881257489 = (36446317, 1332336910) := by decide +kernel
private theorem ug0_7 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 199 36446317 1332336910 = (40694340, 1797988863) := by decide +kernel
private theorem ug0_8 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 173 40694340 1797988863 = (43808711, 2219263444) := by decide +kernel
private theorem ug0_9 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 147 43808711 2219263444 = (45792525, 2537753339) := by decide +kernel
private theorem ug0_10 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 121 45792525 2537753339 = (46739588, 2713221498) := by decide +kernel
private theorem ug0_11 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 95 46739588 2713221498 = (46965528, 2760628711) := by decide +kernel
private theorem ug0_12 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 69 46965528 2760628711 = (46968170, 2761251411) := by decide +kernel
private theorem ug0_13 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 43 46968170 2761251411 = (46968170, 2761251411) := by decide +kernel
private theorem ug0_14 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 17 46968170 2761251411 = (46968170, 2761251411) := by decide +kernel
private theorem ug0_15 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 17 0 46968170 2761251411 = (46968170, 2761251411) := by decide +kernel
private theorem ug0 : pluckerUGFast 247 80 80 38 327 3 = (46968170, 2761251411) := by
  apply pluckerUGFast_of_chunk cMF_ug0 root_ug0 cm_ug0 rl_ug0
  rw [show 80 + 327 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug0_0]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug0_1]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug0_2]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug0_3]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug0_4]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug0_5]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug0_6]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug0_7]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug0_8]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug0_9]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug0_10]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug0_11]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug0_12]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug0_13]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug0_14]
  exact ug0_15
private theorem row0 : rowCheck 3676 3695 1 ⟨182,247,80,80,38,3,75454⟩ = true :=
  rowCheck_of_vals stats0 rank0 ug0 (by decide +kernel)

private theorem stats6 : triStatsFast 331 107 107 52 = (826588, 158176592, 57335930) := by decide +kernel
private theorem rank6_0 : triRankChunk 247 107 107 52 70 262 0 = 1065602 := by decide +kernel
private theorem rank6_1 : triRankChunk 247 107 107 52 70 192 1065602 = 8123766 := by decide +kernel
private theorem rank6_2 : triRankChunk 247 107 107 52 70 122 8123766 = 27039572 := by decide +kernel
private theorem rank6_3 : triRankChunk 247 107 107 52 70 52 27039572 = 55075141 := by decide +kernel
private theorem rank6_4 : triRankChunk 247 107 107 52 52 0 55075141 = 60252976 := by decide +kernel
private theorem rank6 : triRankFastB 247 331 107 107 52 = 60252976 := by
  apply triRankFastB_of_chunk
  rw [show 331 + 1 = 70 + 262 by decide, triRankChunk_add, Nat.zero_add, rank6_0]
  rw [show 262 = 70 + 192 by decide, triRankChunk_add, Nat.zero_add, rank6_1]
  rw [show 192 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, rank6_2]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank6_3]
  exact rank6_4
private def cML_ug6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1642, 1693, 1743, 1792, 1840, 1887, 1933, 1978, 2022, 2065, 2107, 2148, 2188, 2227, 2265, 2302, 2338, 2373, 2407, 2440, 2472, 2503, 2533, 2562, 2590, 2617, 2643, 2668, 2692, 2715, 2737, 2758, 2778, 2797, 2815, 2832, 2848, 2863, 2877, 2890, 2902, 2913, 2923, 2932, 2940, 2947, 2953, 2958, 2962, 2965, 2967]
private def rIL_ug6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641, 2693, 2746, 2799, 2853, 2907, 2962]
private theorem cMF_ug6 : cFastB 107 107 52 438 107 107 = 2968 := by decide +kernel
private theorem root_ug6 : Nat.sqrt 2968 = 54 := by decide +kernel
private theorem cm_ug6 : buildCMid 107 107 52 438 (nmin (331 + 1) 107) 0 = cML_ug6 := by decide +kernel
private theorem rl_ug6 : buildRInf 6 2968 200 1 = rIL_ug6 := by decide +kernel
private theorem ug6_0 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 519 0 0 = (542682, 4787922) := by decide +kernel
private theorem ug6_1 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 493 542682 4787922 = (3850974, 42385371) := by decide +kernel
private theorem ug6_2 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 467 3850974 42385371 = (12141649, 160485710) := by decide +kernel
private theorem ug6_3 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 441 12141649 160485710 = (27212585, 420550866) := by decide +kernel
private theorem ug6_4 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 415 27212585 420550866 = (46811721, 889762670) := by decide +kernel
private theorem ug6_5 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 389 46811721 889762670 = (65222571, 1624818736) := by decide +kernel
private theorem ug6_6 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 363 65222571 1624818736 = (81950536, 2651347915) := by decide +kernel
private theorem ug6_7 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 337 81950536 2651347915 = (96744378, 3926938148) := by decide +kernel
private theorem ug6_8 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 311 96744378 3926938148 = (109534064, 5360640054) := by decide +kernel
private theorem ug6_9 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 285 109534064 5360640054 = (120317382, 6848466576) := by decide +kernel
private theorem ug6_10 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 259 120317382 6848466576 = (129094332, 8286086578) := by decide +kernel
private theorem ug6_11 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 233 129094332 8286086578 = (135864914, 9569168924) := by decide +kernel
private theorem ug6_12 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 207 135864914 9569168924 = (140630843, 10593776872) := by decide +kernel
private theorem ug6_13 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 181 140630843 10593776872 = (143485188, 11279223400) := by decide +kernel
private theorem ug6_14 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 155 143485188 11279223400 = (144766481, 11619341668) := by decide +kernel
private theorem ug6_15 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 129 144766481 11619341668 = (145045942, 11700840057) := by decide +kernel
private theorem ug6_16 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 103 145045942 11700840057 = (145047969, 11701489255) := by decide +kernel
private theorem ug6_17 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 77 145047969 11701489255 = (145047969, 11701489255) := by decide +kernel
private theorem ug6_18 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 51 145047969 11701489255 = (145047969, 11701489255) := by decide +kernel
private theorem ug6_19 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 26 25 145047969 11701489255 = (145047969, 11701489255) := by decide +kernel
private theorem ug6_20 : pluckerChunk 331 107 107 52 438 6 54 cML_ug6 rIL_ug6 2968 25 0 145047969 11701489255 = (145047969, 11701489255) := by decide +kernel
private theorem ug6 : pluckerUGFast 331 107 107 52 438 6 = (145047969, 11701489255) := by
  apply pluckerUGFast_of_chunk cMF_ug6 root_ug6 cm_ug6 rl_ug6
  rw [show 107 + 438 = 26 + 519 by decide, pluckerChunk_add, Nat.zero_add, ug6_0]
  rw [show 519 = 26 + 493 by decide, pluckerChunk_add, Nat.zero_add, ug6_1]
  rw [show 493 = 26 + 467 by decide, pluckerChunk_add, Nat.zero_add, ug6_2]
  rw [show 467 = 26 + 441 by decide, pluckerChunk_add, Nat.zero_add, ug6_3]
  rw [show 441 = 26 + 415 by decide, pluckerChunk_add, Nat.zero_add, ug6_4]
  rw [show 415 = 26 + 389 by decide, pluckerChunk_add, Nat.zero_add, ug6_5]
  rw [show 389 = 26 + 363 by decide, pluckerChunk_add, Nat.zero_add, ug6_6]
  rw [show 363 = 26 + 337 by decide, pluckerChunk_add, Nat.zero_add, ug6_7]
  rw [show 337 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, ug6_8]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, ug6_9]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, ug6_10]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug6_11]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug6_12]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug6_13]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug6_14]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug6_15]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug6_16]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug6_17]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug6_18]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug6_19]
  exact ug6_20
private theorem row6 : rowCheck 3676 3695 1 ⟨247,331,107,107,52,6,247533⟩ = true :=
  rowCheck_of_vals stats6 rank6 ug6 (by decide +kernel)

private theorem stats7 : triStatsFast 388 129 128 62 = (1389898, 312922544, 116139594) := by decide +kernel
private theorem rank7_0 : triRankChunk 285 129 128 62 70 319 0 = 1229034 := by decide +kernel
private theorem rank7_1 : triRankChunk 285 129 128 62 70 249 1229034 = 9399578 := by decide +kernel
private theorem rank7_2 : triRankChunk 285 129 128 62 70 179 9399578 = 31926664 := by decide +kernel
private theorem rank7_3 : triRankChunk 285 129 128 62 70 109 31926664 = 74094334 := by decide +kernel
private theorem rank7_4 : triRankChunk 285 129 128 62 70 39 74094334 = 111046565 := by decide +kernel
private theorem rank7_5 : triRankChunk 285 129 128 62 39 0 111046565 = 113780855 := by decide +kernel
private theorem rank7 : triRankFastB 285 388 129 128 62 = 113780855 := by
  apply triRankFastB_of_chunk
  rw [show 388 + 1 = 70 + 319 by decide, triRankChunk_add, Nat.zero_add, rank7_0]
  rw [show 319 = 70 + 249 by decide, triRankChunk_add, Nat.zero_add, rank7_1]
  rw [show 249 = 70 + 179 by decide, triRankChunk_add, Nat.zero_add, rank7_2]
  rw [show 179 = 70 + 109 by decide, triRankChunk_add, Nat.zero_add, rank7_3]
  rw [show 109 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, rank7_4]
  exact rank7_5
private def cML_ug7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2393, 2454, 2514, 2573, 2631, 2688, 2744, 2799, 2853, 2906, 2958, 3009, 3059, 3108, 3156, 3203, 3249, 3294, 3338, 3381, 3423, 3464, 3504, 3543, 3581, 3618, 3654, 3689, 3723, 3756, 3788, 3819, 3849, 3878, 3906, 3933, 3959, 3984, 4008, 4031, 4053, 4074, 4094, 4113, 4131, 4148, 4164, 4179, 4193, 4206, 4218, 4229, 4239, 4248, 4256, 4263, 4269, 4274, 4278, 4281]
private def rIL_ug7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221]
private theorem cMF_ug7 : cFastB 129 128 62 517 128 129 = 4283 := by decide +kernel
private theorem root_ug7 : Nat.sqrt 4283 = 65 := by decide +kernel
private theorem cm_ug7 : buildCMid 129 128 62 517 (nmin (388 + 1) 128) 0 = cML_ug7 := by decide +kernel
private theorem rl_ug7 : buildRInf 9 4283 200 1 = rIL_ug7 := by decide +kernel
private theorem ug7_0 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 620 0 0 = (636048, 7518972) := by decide +kernel
private theorem ug7_1 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 594 636048 7518972 = (4539636, 63558663) := by decide +kernel
private theorem ug7_2 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 568 4539636 63558663 = (14402089, 233377451) := by decide +kernel
private theorem ug7_3 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 542 14402089 233377451 = (32495837, 598858395) := by decide +kernel
private theorem ug7_4 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 516 32495837 598858395 = (60669932, 1254434350) := by decide +kernel
private theorem ug7_5 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 490 60669932 1254434350 = (93317472, 2292138266) := by decide +kernel
private theorem ug7_6 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 464 93317472 2292138266 = (124057858, 3784841894) := by decide +kernel
private theorem ug7_7 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 438 124057858 3784841894 = (152388646, 5763614709) := by decide +kernel
private theorem ug7_8 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 412 152388646 5763614709 = (177978285, 8174968548) := by decide +kernel
private theorem ug7_9 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 386 177978285 8174968548 = (200686568, 10900266409) := by decide +kernel
private theorem ug7_10 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 360 200686568 10900266409 = (220499543, 13791545930) := by decide +kernel
private theorem ug7_11 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 334 220499543 13791545930 = (237417210, 16698251095) := by decide +kernel
private theorem ug7_12 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 308 237417210 16698251095 = (251439569, 19469825888) := by decide +kernel
private theorem ug7_13 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 282 251439569 19469825888 = (262566620, 21955714293) := by decide +kernel
private theorem ug7_14 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 256 262566620 21955714293 = (270799278, 24005601843) := by decide +kernel
private theorem ug7_15 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 230 270799278 24005601843 = (276228182, 25495009663) := by decide +kernel
private theorem ug7_16 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 204 276228182 25495009663 = (279219430, 26391800320) := by decide +kernel
private theorem ug7_17 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 178 279219430 26391800320 = (280379394, 26770269314) := by decide +kernel
private theorem ug7_18 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 152 280379394 26770269314 = (280542930, 26828107870) := by decide +kernel
private theorem ug7_19 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 126 280542930 26828107870 = (280542930, 26828107870) := by decide +kernel
private theorem ug7_20 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 100 280542930 26828107870 = (280542930, 26828107870) := by decide +kernel
private theorem ug7_21 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 74 280542930 26828107870 = (280542930, 26828107870) := by decide +kernel
private theorem ug7_22 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 48 280542930 26828107870 = (280542930, 26828107870) := by decide +kernel
private theorem ug7_23 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 26 22 280542930 26828107870 = (280542930, 26828107870) := by decide +kernel
private theorem ug7_24 : pluckerChunk 388 129 128 62 517 9 65 cML_ug7 rIL_ug7 4283 22 0 280542930 26828107870 = (280542930, 26828107870) := by decide +kernel
private theorem ug7 : pluckerUGFast 388 129 128 62 517 9 = (280542930, 26828107870) := by
  apply pluckerUGFast_of_chunk cMF_ug7 root_ug7 cm_ug7 rl_ug7
  rw [show 129 + 517 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug7_0]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug7_1]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug7_2]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug7_3]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug7_4]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug7_5]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug7_6]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug7_7]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug7_8]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug7_9]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug7_10]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug7_11]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug7_12]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug7_13]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug7_14]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug7_15]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug7_16]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug7_17]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug7_18]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug7_19]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug7_20]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug7_21]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug7_22]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug7_23]
  exact ug7_24
private theorem row7 : rowCheck 3676 3695 1 ⟨285,388,129,128,62,9,42904⟩ = true :=
  rowCheck_of_vals stats7 rank7 ug7 (by decide +kernel)

private theorem stats8 : triStatsFast 493 160 159 74 = (2701016, 770241149, 279727160) := by decide +kernel
private theorem rank8_0 : triRankChunk 362 160 159 74 70 424 0 = 1398156 := by decide +kernel
private theorem rank8_1 : triRankChunk 362 160 159 74 70 354 1398156 = 10761508 := by decide +kernel
private theorem rank8_2 : triRankChunk 362 160 159 74 70 284 10761508 = 37233813 := by decide +kernel
private theorem rank8_3 : triRankChunk 362 160 159 74 70 214 37233813 = 89741023 := by decide +kernel
private theorem rank8_4 : triRankChunk 362 160 159 74 70 144 89741023 = 173370788 := by decide +kernel
private theorem rank8_5 : triRankChunk 362 160 159 74 70 74 173370788 = 260141316 := by decide +kernel
private theorem rank8_6 : triRankChunk 362 160 159 74 70 4 260141316 = 281733796 := by decide +kernel
private theorem rank8_7 : triRankChunk 362 160 159 74 4 0 281733796 = 281740991 := by decide +kernel
private theorem rank8 : triRankFastB 362 493 160 159 74 = 281740991 := by
  apply triRankFastB_of_chunk
  rw [show 493 + 1 = 70 + 424 by decide, triRankChunk_add, Nat.zero_add, rank8_0]
  rw [show 424 = 70 + 354 by decide, triRankChunk_add, Nat.zero_add, rank8_1]
  rw [show 354 = 70 + 284 by decide, triRankChunk_add, Nat.zero_add, rank8_2]
  rw [show 284 = 70 + 214 by decide, triRankChunk_add, Nat.zero_add, rank8_3]
  rw [show 214 = 70 + 144 by decide, triRankChunk_add, Nat.zero_add, rank8_4]
  rw [show 144 = 70 + 74 by decide, triRankChunk_add, Nat.zero_add, rank8_5]
  rw [show 74 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, rank8_6]
  exact rank8_7
private def cML_ug8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2925, 3000, 3075, 3150, 3225, 3300, 3375, 3450, 3525, 3600, 3675, 3750, 3824, 3897, 3969, 4040, 4110, 4179, 4247, 4314, 4380, 4445, 4509, 4572, 4634, 4695, 4755, 4814, 4872, 4929, 4985, 5040, 5094, 5147, 5199, 5250, 5300, 5349, 5397, 5444, 5490, 5535, 5579, 5622, 5664, 5705, 5745, 5784, 5822, 5859, 5895, 5930, 5964, 5997, 6029, 6060, 6090, 6119, 6147, 6174, 6200, 6225, 6249, 6272, 6294, 6315, 6335, 6354, 6372, 6389, 6405, 6420, 6434, 6447, 6459, 6470, 6480, 6489, 6497, 6504, 6510, 6515, 6519, 6522]
private def rIL_ug8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049, 3107, 3166, 3225, 3285, 3345, 3406, 3467, 3529, 3591, 3654, 3717, 3781, 3845, 3910, 3975, 4041, 4107, 4174, 4241, 4309, 4377, 4446, 4515, 4585, 4655, 4726, 4797, 4869, 4941, 5014, 5087, 5161, 5235, 5310, 5385, 5461, 5537, 5614, 5691, 5769, 5847, 5926, 6005, 6085, 6165, 6246, 6327, 6409, 6491]
private theorem cMF_ug8 : cFastB 160 159 74 653 159 160 = 6524 := by decide +kernel
private theorem root_ug8 : Nat.sqrt 6524 = 80 := by decide +kernel
private theorem cm_ug8 : buildCMid 160 159 74 653 (nmin (493 + 1) 159) 0 = cML_ug8 := by decide +kernel
private theorem rl_ug8 : buildRInf 14 6524 200 1 = rIL_ug8 := by decide +kernel
private theorem ug8_0 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 787 0 0 = (808948, 13606312) := by decide +kernel
private theorem ug8_1 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 761 808948 13606312 = (5814936, 110448843) := by decide +kernel
private theorem ug8_2 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 735 5814936 110448843 = (18588089, 393848996) := by decide +kernel
private theorem ug8_3 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 709 18588089 393848996 = (42279637, 989274680) := by decide +kernel
private theorem ug8_4 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 683 42279637 989274680 = (79621916, 2040269362) := by decide +kernel
private theorem ug8_5 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 657 79621916 2040269362 = (132914183, 3704365075) := by decide +kernel
private theorem ug8_6 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 631 132914183 3704365075 = (196516982, 6134918222) := by decide +kernel
private theorem ug8_7 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 605 196516982 6134918222 = (257598298, 9449831654) := by decide +kernel
private theorem ug8_8 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 579 257598298 9449831654 = (315239055, 13728611564) := by decide +kernel
private theorem ug8_9 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 553 315239055 13728611564 = (368932512, 18949599325) := by decide +kernel
private theorem ug8_10 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 527 368932512 18949599325 = (418356397, 24992109659) := by decide +kernel
private theorem ug8_11 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 501 418356397 24992109659 = (463378855, 31662532743) := by decide +kernel
private theorem ug8_12 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 475 463378855 31662532743 = (503991089, 38733571003) := by decide +kernel
private theorem ug8_13 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 449 503991089 38733571003 = (540193099, 45975892791) := by decide +kernel
private theorem ug8_14 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 423 540193099 45975892791 = (571984885, 53160166459) := by decide +kernel
private theorem ug8_15 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 397 571984885 53160166459 = (599366447, 60057060359) := by decide +kernel
private theorem ug8_16 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 371 599366447 60057060359 = (622337785, 66437242843) := by decide +kernel
private theorem ug8_17 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 345 622337785 66437242843 = (640898899, 72071382263) := by decide +kernel
private theorem ug8_18 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 319 640898899 72071382263 = (655052953, 76731234227) := by decide +kernel
private theorem ug8_19 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 293 655052953 76731234227 = (664946590, 80241341802) := by decide +kernel
private theorem ug8_20 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 267 664946590 80241341802 = (671064091, 82569157250) := by decide +kernel
private theorem ug8_21 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 241 671064091 82569157250 = (674134860, 83819328954) := by decide +kernel
private theorem ug8_22 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 215 674134860 83819328954 = (675116789, 84247129553) := by decide +kernel
private theorem ug8_23 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 189 675116789 84247129553 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_24 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 163 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_25 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 137 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_26 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 111 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_27 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 85 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_28 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 59 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_29 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 33 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_30 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 26 7 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8_31 : pluckerChunk 493 160 159 74 653 14 80 cML_ug8 rIL_ug8 6524 7 0 675187406 84279966285 = (675187406, 84279966285) := by decide +kernel
private theorem ug8 : pluckerUGFast 493 160 159 74 653 14 = (675187406, 84279966285) := by
  apply pluckerUGFast_of_chunk cMF_ug8 root_ug8 cm_ug8 rl_ug8
  rw [show 160 + 653 = 26 + 787 by decide, pluckerChunk_add, Nat.zero_add, ug8_0]
  rw [show 787 = 26 + 761 by decide, pluckerChunk_add, Nat.zero_add, ug8_1]
  rw [show 761 = 26 + 735 by decide, pluckerChunk_add, Nat.zero_add, ug8_2]
  rw [show 735 = 26 + 709 by decide, pluckerChunk_add, Nat.zero_add, ug8_3]
  rw [show 709 = 26 + 683 by decide, pluckerChunk_add, Nat.zero_add, ug8_4]
  rw [show 683 = 26 + 657 by decide, pluckerChunk_add, Nat.zero_add, ug8_5]
  rw [show 657 = 26 + 631 by decide, pluckerChunk_add, Nat.zero_add, ug8_6]
  rw [show 631 = 26 + 605 by decide, pluckerChunk_add, Nat.zero_add, ug8_7]
  rw [show 605 = 26 + 579 by decide, pluckerChunk_add, Nat.zero_add, ug8_8]
  rw [show 579 = 26 + 553 by decide, pluckerChunk_add, Nat.zero_add, ug8_9]
  rw [show 553 = 26 + 527 by decide, pluckerChunk_add, Nat.zero_add, ug8_10]
  rw [show 527 = 26 + 501 by decide, pluckerChunk_add, Nat.zero_add, ug8_11]
  rw [show 501 = 26 + 475 by decide, pluckerChunk_add, Nat.zero_add, ug8_12]
  rw [show 475 = 26 + 449 by decide, pluckerChunk_add, Nat.zero_add, ug8_13]
  rw [show 449 = 26 + 423 by decide, pluckerChunk_add, Nat.zero_add, ug8_14]
  rw [show 423 = 26 + 397 by decide, pluckerChunk_add, Nat.zero_add, ug8_15]
  rw [show 397 = 26 + 371 by decide, pluckerChunk_add, Nat.zero_add, ug8_16]
  rw [show 371 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, ug8_17]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, ug8_18]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, ug8_19]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug8_20]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug8_21]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug8_22]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug8_23]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug8_24]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug8_25]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug8_26]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug8_27]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug8_28]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug8_29]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug8_30]
  exact ug8_31
private theorem row8 : rowCheck 3676 3695 1 ⟨362,493,160,159,74,14,1326325⟩ = true :=
  rowCheck_of_vals stats8 rank8 ug8 (by decide +kernel)

private theorem stats9 : triStatsFast 361 116 116 57 = (1057920, 220624750, 79608364) := by decide +kernel
private theorem rank9_0 : triRankChunk 265 116 116 57 70 292 0 = 954198 := by decide +kernel
private theorem rank9_1 : triRankChunk 265 116 116 57 70 222 954198 = 7908379 := by decide +kernel
private theorem rank9_2 : triRankChunk 265 116 116 57 70 152 7908379 = 27457489 := by decide +kernel
private theorem rank9_3 : triRankChunk 265 116 116 57 70 82 27457489 = 62384378 := by decide +kernel
private theorem rank9_4 : triRankChunk 265 116 116 57 70 12 62384378 = 80876286 := by decide +kernel
private theorem rank9_5 : triRankChunk 265 116 116 57 12 0 80876286 = 80969743 := by decide +kernel
private theorem rank9 : triRankFastB 265 361 116 116 57 = 80969743 := by
  apply triRankFastB_of_chunk
  rw [show 361 + 1 = 70 + 292 by decide, triRankChunk_add, Nat.zero_add, rank9_0]
  rw [show 292 = 70 + 222 by decide, triRankChunk_add, Nat.zero_add, rank9_1]
  rw [show 222 = 70 + 152 by decide, triRankChunk_add, Nat.zero_add, rank9_2]
  rw [show 152 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, rank9_3]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, rank9_4]
  exact rank9_5
private def cML_ug9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1884, 1940, 1995, 2049, 2102, 2154, 2205, 2255, 2304, 2352, 2399, 2445, 2490, 2534, 2577, 2619, 2660, 2700, 2739, 2777, 2814, 2850, 2885, 2919, 2952, 2984, 3015, 3045, 3074, 3102, 3129, 3155, 3180, 3204, 3227, 3249, 3270, 3290, 3309, 3327, 3344, 3360, 3375, 3389, 3402, 3414, 3425, 3435, 3444, 3452, 3459, 3465, 3470, 3474, 3477, 3479]
private def rIL_ug9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451]
private theorem cMF_ug9 : cFastB 116 116 57 477 116 116 = 3480 := by decide +kernel
private theorem root_ug9 : Nat.sqrt 3480 = 58 := by decide +kernel
private theorem cm_ug9 : buildCMid 116 116 57 477 (nmin (361 + 1) 116) 0 = cML_ug9 := by decide +kernel
private theorem rl_ug9 : buildRInf 4 3480 200 1 = rIL_ug9 := by decide +kernel
private theorem ug9_0 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 567 0 0 = (598010, 4079550) := by decide +kernel
private theorem ug9_1 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 541 598010 4079550 = (4259070, 38343903) := by decide +kernel
private theorem ug9_2 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 515 4259070 38343903 = (13481169, 151114764) := by decide +kernel
private theorem ug9_3 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 489 13481169 151114764 = (30343401, 407757408) := by decide +kernel
private theorem ug9_4 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 463 30343401 407757408 = (54991397, 885484547) := by decide +kernel
private theorem ug9_5 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 437 54991397 885484547 = (79687929, 1658321985) := by decide +kernel
private theorem ug9_6 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 411 79687929 1658321985 = (102745685, 2788263984) := by decide +kernel
private theorem ug9_7 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 385 102745685 2788263984 = (123737032, 4289320565) := by decide +kernel
private theorem ug9_8 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 359 123737032 4289320565 = (142430438, 6097648463) := by decide +kernel
private theorem ug9_9 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 333 142430438 6097648463 = (158772478, 8101588453) := by decide +kernel
private theorem ug9_10 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 307 158772478 8101588453 = (172762038, 10178996123) := by decide +kernel
private theorem ug9_11 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 281 172762038 10178996123 = (184399118, 12207542513) := by decide +kernel
private theorem ug9_12 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 255 184399118 12207542513 = (193683718, 14064898663) := by decide +kernel
private theorem ug9_13 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 229 193683718 14064898663 = (200615987, 15628771373) := by decide +kernel
private theorem ug9_14 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 203 200615987 15628771373 = (205242193, 16789115983) := by decide +kernel
private theorem ug9_15 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 177 205242193 16789115983 = (207812683, 17498428982) := by decide +kernel
private theorem ug9_16 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 151 207812683 17498428982 = (208810797, 17799645361) := by decide +kernel
private theorem ug9_17 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 125 208810797 17799645361 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_18 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 99 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_19 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 73 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_20 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 47 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_21 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 21 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_22 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 21 0 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9 : pluckerUGFast 361 116 116 57 477 4 = (208948333, 17844799126) := by
  apply pluckerUGFast_of_chunk cMF_ug9 root_ug9 cm_ug9 rl_ug9
  rw [show 116 + 477 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, ug9_0]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, ug9_1]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, ug9_2]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, ug9_3]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, ug9_4]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug9_5]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug9_6]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug9_7]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug9_8]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug9_9]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug9_10]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug9_11]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug9_12]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug9_13]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug9_14]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug9_15]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug9_16]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug9_17]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug9_18]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug9_19]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug9_20]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug9_21]
  exact ug9_22
private theorem row9 : rowCheck 3676 3695 1 ⟨265,361,116,116,57,4,1765⟩ = true :=
  rowCheck_of_vals stats9 rank9 ug9 (by decide +kernel)

private theorem stats10 : triStatsFast 61 19 19 9 = (5775, 202565, 70180) := by decide +kernel
private theorem rank10_0 : triRankChunk 45 19 19 9 62 0 0 = 77271 := by decide +kernel
private theorem rank10 : triRankFastB 45 61 19 19 9 = 77271 := by
  apply triRankFastB_of_chunk
  exact rank10_0
private def cML_ug10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_ug10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_ug10 : cFastB 19 19 9 80 19 19 = 110 := by decide +kernel
private theorem root_ug10 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem cm_ug10 : buildCMid 19 19 9 80 (nmin (61 + 1) 19) 0 = cML_ug10 := by decide +kernel
private theorem rl_ug10 : buildRInf 2 110 200 1 = rIL_ug10 := by decide +kernel
private theorem ug10_0 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 26 73 0 0 = (71651, 397991) := by decide +kernel
private theorem ug10_1 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 26 47 71651 397991 = (158548, 2160607) := by decide +kernel
private theorem ug10_2 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 26 21 158548 2160607 = (176252, 2895707) := by decide +kernel
private theorem ug10_3 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 21 0 176252 2895707 = (176252, 2895707) := by decide +kernel
private theorem ug10 : pluckerUGFast 61 19 19 9 80 2 = (176252, 2895707) := by
  apply pluckerUGFast_of_chunk cMF_ug10 root_ug10 cm_ug10 rl_ug10
  rw [show 19 + 80 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug10_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug10_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug10_2]
  exact ug10_3
private theorem row10 : rowCheck 3676 3695 2 ⟨45,61,19,19,9,2,70⟩ = true :=
  rowCheck_of_vals stats10 rank10 ug10 (by decide +kernel)

private theorem stats11 : triStatsFast 64 20 20 9 = (6600, 242990, 84205) := by decide +kernel
private theorem rank11_0 : triRankChunk 47 20 20 9 65 0 0 = 91561 := by decide +kernel
private theorem rank11 : triRankFastB 47 64 20 20 9 = 91561 := by
  apply triRankFastB_of_chunk
  exact rank11_0
private def cML_ug11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_ug11 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem cMF_ug11 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem root_ug11 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_ug11 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_ug11 := by decide +kernel
private theorem rl_ug11 : buildRInf 1 120 200 1 = rIL_ug11 := by decide +kernel
private theorem ug11_0 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 78 0 0 = (80801, 344484) := by decide +kernel
private theorem ug11_1 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 52 80801 344484 = (192983, 2311210) := by decide +kernel
private theorem ug11_2 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 26 192983 2311210 = (226346, 3645995) := by decide +kernel
private theorem ug11_3 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 0 226346 3645995 = (226472, 3653534) := by decide +kernel
private theorem ug11 : pluckerUGFast 64 20 20 9 84 1 = (226472, 3653534) := by
  apply pluckerUGFast_of_chunk cMF_ug11 root_ug11 cm_ug11 rl_ug11
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug11_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug11_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug11_2]
  exact ug11_3
private theorem row11 : rowCheck 3676 3695 2 ⟨47,64,20,20,9,1,54⟩ = true :=
  rowCheck_of_vals stats11 rank11 ug11 (by decide +kernel)

private theorem stats12 : triStatsFast 203 63 63 25 = (174915, 20416045, 7006220) := by decide +kernel
private theorem rank12_0 : triRankChunk 149 63 63 25 70 134 0 = 488508 := by decide +kernel
private theorem rank12_1 : triRankChunk 149 63 63 25 70 64 488508 = 4153016 := by decide +kernel
private theorem rank12_2 : triRankChunk 149 63 63 25 64 0 4153016 = 7598926 := by decide +kernel
private theorem rank12 : triRankFastB 149 203 63 63 25 = 7598926 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank12_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank12_1]
  exact rank12_2
private def cML_ug12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 714, 738, 761, 783, 804, 824, 843, 861, 878, 894, 909, 923, 936, 948, 959, 969, 978, 986, 993, 999, 1004, 1008, 1011, 1013]
private def rIL_ug12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_ug12 : cFastB 63 63 25 266 63 63 = 1014 := by decide +kernel
private theorem root_ug12 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem cm_ug12 : buildCMid 63 63 25 266 (nmin (203 + 1) 63) 0 = cML_ug12 := by decide +kernel
private theorem rl_ug12 : buildRInf 48 1014 200 1 = rIL_ug12 := by decide +kernel
private theorem ug12_0 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 303 0 0 = (248752, 12644876) := by decide +kernel
private theorem ug12_1 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 277 248752 12644876 = (1682964, 89287539) := by decide +kernel
private theorem ug12_2 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 251 1682964 89287539 = (4473841, 258127521) := by decide +kernel
private theorem ug12_3 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 225 4473841 258127521 = (6807289, 454049338) := by decide +kernel
private theorem ug12_4 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 199 6807289 454049338 = (8455273, 635245847) := by decide +kernel
private theorem ug12_5 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 173 8455273 635245847 = (9417793, 766072458) := by decide +kernel
private theorem ug12_6 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 147 9417793 766072458 = (9728064, 816226834) := by decide +kernel
private theorem ug12_7 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 121 9728064 816226834 = (9736024, 817719541) := by decide +kernel
private theorem ug12_8 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 95 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_9 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 69 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_10 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 43 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_11 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 17 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_12 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 17 0 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12 : pluckerUGFast 203 63 63 25 266 48 = (9736024, 817719541) := by
  apply pluckerUGFast_of_chunk cMF_ug12 root_ug12 cm_ug12 rl_ug12
  rw [show 63 + 266 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug12_0]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug12_1]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug12_2]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug12_3]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug12_4]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug12_5]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug12_6]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug12_7]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug12_8]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug12_9]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug12_10]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug12_11]
  exact ug12_12
private def cML_skew12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 714, 738, 761, 783, 804, 824, 843, 861, 878, 894, 909, 923, 936, 948, 959, 969, 978, 986, 993, 999, 1004, 1008, 1011, 1013]
private def rIL_skew12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991]
private theorem cMF_skew12 : cFastB 63 63 25 266 63 63 = 1014 := by decide +kernel
private theorem root_skew12 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem cm_skew12 : buildCMid 63 63 25 266 (nmin (203 + 1) 63) 0 = cML_skew12 := by decide +kernel
private theorem rl_skew12 : buildRInf 12 1014 200 1 = rIL_skew12 := by decide +kernel
private theorem skew12_0 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 303 0 0 = (310996, 4611872) := by decide +kernel
private theorem skew12_1 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 277 310996 4611872 = (2142072, 36491739) := by decide +kernel
private theorem skew12_2 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 251 2142072 36491739 = (5845443, 123430237) := by decide +kernel
private theorem skew12_3 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 225 5845443 123430237 = (9220801, 272851758) := by decide +kernel
private theorem skew12_4 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 199 9220801 272851758 = (11914531, 461486581) := by decide +kernel
private theorem skew12_5 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 173 11914531 461486581 = (13922797, 654130760) := by decide +kernel
private theorem skew12_6 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 147 13922797 654130760 = (15245599, 815140167) := by decide +kernel
private theorem skew12_7 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 121 15245599 815140167 = (15888142, 909673715) := by decide +kernel
private theorem skew12_8 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 95 15888142 909673715 = (16012526, 931004266) := by decide +kernel
private theorem skew12_9 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 69 16012526 931004266 = (16012630, 931024938) := by decide +kernel
private theorem skew12_10 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 43 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem skew12_11 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 17 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem skew12_12 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 17 0 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem skew12 : pluckerUGFast 203 63 63 25 266 12 = (16012630, 931024938) := by
  apply pluckerUGFast_of_chunk cMF_skew12 root_skew12 cm_skew12 rl_skew12
  rw [show 63 + 266 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, skew12_0]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, skew12_1]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, skew12_2]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, skew12_3]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, skew12_4]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, skew12_5]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, skew12_6]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, skew12_7]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, skew12_8]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, skew12_9]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, skew12_10]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, skew12_11]
  exact skew12_12
private theorem row12 : skewCheck 3676 3695 25000 12 ⟨149,203,63,63,25,48,146⟩ = true :=
  skewCheck_of_vals stats12 rank12 skew12 ug12 (by decide +kernel)

private theorem stats13 : triStatsFast 131 39 39 14 = (43875, 3286985, 1070470) := by decide +kernel
private theorem rank13_0 : triRankChunk 96 39 39 14 70 62 0 = 300814 := by decide +kernel
private theorem rank13_1 : triRankChunk 96 39 39 14 62 0 300814 = 1239500 := by decide +kernel
private theorem rank13 : triRankFastB 96 131 39 39 14 = 1239500 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, rank13_0]
  exact rank13_1
private def cML_ug13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_ug13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360]
private theorem cMF_ug13 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem root_ug13 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_ug13 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_ug13 := by decide +kernel
private theorem rl_ug13 : buildRInf 19 390 200 1 = rIL_ug13 := by decide +kernel
private theorem ug13_0 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 183 0 0 = (174405, 3809280) := by decide +kernel
private theorem ug13_1 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 157 174405 3809280 = (929773, 24704097) := by decide +kernel
private theorem ug13_2 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 131 929773 24704097 = (1560533, 56088892) := by decide +kernel
private theorem ug13_3 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 105 1560533 56088892 = (1927653, 83759067) := by decide +kernel
private theorem ug13_4 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 79 1927653 83759067 = (2037694, 94699758) := by decide +kernel
private theorem ug13_5 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 53 2037694 94699758 = (2038293, 94773859) := by decide +kernel
private theorem ug13_6 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 27 2038293 94773859 = (2038293, 94773859) := by decide +kernel
private theorem ug13_7 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 26 1 2038293 94773859 = (2038293, 94773859) := by decide +kernel
private theorem ug13_8 : pluckerChunk 131 39 39 14 170 19 19 cML_ug13 rIL_ug13 390 1 0 2038293 94773859 = (2038293, 94773859) := by decide +kernel
private theorem ug13 : pluckerUGFast 131 39 39 14 170 19 = (2038293, 94773859) := by
  apply pluckerUGFast_of_chunk cMF_ug13 root_ug13 cm_ug13 rl_ug13
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug13_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug13_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug13_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug13_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug13_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug13_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug13_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug13_7]
  exact ug13_8
private def cML_skew13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_skew13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_skew13 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem root_skew13 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_skew13 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_skew13 := by decide +kernel
private theorem rl_skew13 : buildRInf 14 390 200 1 = rIL_skew13 := by decide +kernel
private theorem skew13_0 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 183 0 0 = (183050, 3082610) := by decide +kernel
private theorem skew13_1 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 157 183050 3082610 = (983419, 21126682) := by decide +kernel
private theorem skew13_2 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 131 983419 21126682 = (1667791, 51572019) := by decide +kernel
private theorem skew13_3 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 105 1667791 51572019 = (2088523, 81090560) := by decide +kernel
private theorem skew13_4 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 79 2088523 81090560 = (2247400, 96152734) := by decide +kernel
private theorem skew13_5 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 53 2247400 96152734 = (2253118, 96823426) := by decide +kernel
private theorem skew13_6 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 27 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem skew13_7 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 1 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem skew13_8 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 1 0 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem skew13 : pluckerUGFast 131 39 39 14 170 14 = (2253118, 96823426) := by
  apply pluckerUGFast_of_chunk cMF_skew13 root_skew13 cm_skew13 rl_skew13
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, skew13_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, skew13_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, skew13_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, skew13_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, skew13_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, skew13_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, skew13_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, skew13_7]
  exact skew13_8
private theorem row13 : skewCheck 3676 3695 25000 14 ⟨96,131,39,39,14,19,139⟩ = true :=
  skewCheck_of_vals stats13 rank13 skew13 ug13 (by decide +kernel)

private theorem stats14 : triStatsFast 205 61 61 23 = (164268, 19260852, 6332196) := by decide +kernel
private theorem rank14_0 : triRankChunk 150 61 61 23 70 136 0 = 414243 := by decide +kernel
private theorem rank14_1 : triRankChunk 150 61 61 23 70 66 414243 = 3730401 := by decide +kernel
private theorem rank14_2 : triRankChunk 150 61 61 23 66 0 3730401 = 7209669 := by decide +kernel
private theorem rank14 : triRankFastB 150 205 61 61 23 = 7209669 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank14_0]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank14_1]
  exact rank14_2
private def cML_ug14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_ug14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug14 : cFastB 61 61 23 266 61 61 = 936 := by decide +kernel
private theorem root_ug14 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem cm_ug14 : buildCMid 61 61 23 266 (nmin (205 + 1) 61) 0 = cML_ug14 := by decide +kernel
private theorem rl_ug14 : buildRInf 37 936 200 1 = rIL_ug14 := by decide +kernel
private theorem ug14_0 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 301 0 0 = (271229, 10803498) := by decide +kernel
private theorem ug14_1 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 275 271229 10803498 = (1846788, 77673319) := by decide +kernel
private theorem ug14_2 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 249 1846788 77673319 = (4769255, 225755375) := by decide +kernel
private theorem ug14_3 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 223 4769255 225755375 = (7216193, 409064735) := by decide +kernel
private theorem ug14_4 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 197 7216193 409064735 = (9030395, 592118567) := by decide +kernel
private theorem ug14_5 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 171 9030395 592118567 = (10211861, 742014599) := by decide +kernel
private theorem ug14_6 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 145 10211861 742014599 = (10762992, 826204217) := by decide +kernel
private theorem ug14_7 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 119 10762992 826204217 = (10835669, 839100478) := by decide +kernel
private theorem ug14_8 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 93 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_9 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 67 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_10 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 41 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_11 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 15 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_12 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 15 0 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14 : pluckerUGFast 205 61 61 23 266 37 = (10835669, 839100478) := by
  apply pluckerUGFast_of_chunk cMF_ug14 root_ug14 cm_ug14 rl_ug14
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug14_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug14_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug14_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug14_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug14_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug14_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug14_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug14_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug14_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug14_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug14_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug14_11]
  exact ug14_12
private def cML_skew14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_skew14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894]
private theorem cMF_skew14 : cFastB 61 61 23 266 61 61 = 936 := by decide +kernel
private theorem root_skew14 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem cm_skew14 : buildCMid 61 61 23 266 (nmin (205 + 1) 61) 0 = cML_skew14 := by decide +kernel
private theorem rl_skew14 : buildRInf 23 936 200 1 = rIL_skew14 := by decide +kernel
private theorem skew14_0 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 301 0 0 = (295435, 7631140) := by decide +kernel
private theorem skew14_1 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 275 295435 7631140 = (2025148, 56809175) := by decide +kernel
private theorem skew14_2 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 249 2025148 56809175 = (5277587, 175440447) := by decide +kernel
private theorem skew14_3 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 223 5277587 175440447 = (8073757, 344722417) := by decide +kernel
private theorem skew14_4 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 197 8073757 344722417 = (10237191, 531908923) := by decide +kernel
private theorem skew14_5 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 171 10237191 531908923 = (11767889, 704097693) := by decide +kernel
private theorem skew14_6 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 145 11767889 704097693 = (12665851, 828386203) := by decide +kernel
private theorem skew14_7 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 119 12665851 828386203 = (12959637, 876560152) := by decide +kernel
private theorem skew14_8 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 93 12959637 876560152 = (12968582, 878252557) := by decide +kernel
private theorem skew14_9 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 67 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14_10 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 41 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14_11 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 15 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14_12 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 15 0 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14 : pluckerUGFast 205 61 61 23 266 23 = (12968582, 878252557) := by
  apply pluckerUGFast_of_chunk cMF_skew14 root_skew14 cm_skew14 rl_skew14
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, skew14_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, skew14_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, skew14_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, skew14_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, skew14_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, skew14_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, skew14_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, skew14_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, skew14_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, skew14_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, skew14_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, skew14_11]
  exact skew14_12
private theorem row14 : skewCheck 3676 3695 25000 23 ⟨150,205,61,61,23,37,189⟩ = true :=
  skewCheck_of_vals stats14 rank14 skew14 ug14 (by decide +kernel)

theorem win24_skewI : skewCheck win24.lo win24.hi 25000 win24.mI win24.skI = true := row12
theorem win24_skewT : skewCheck win24.lo win24.hi 25000 win24.mT win24.skT = true := row13
theorem win24_skewU : skewCheck win24.lo win24.hi 25000 win24.mU win24.skU = true := row14
theorem win24_ok : windowCheck win24 = true :=
  windowCheck_of_rows (W := win24) (by decide) (by decide) (by decide) row0 row0 row0 row0 row0 row0 row6 row7 row8 row9 row10 row11
end Koala7000.MiddleBanks
