import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem stats0 : triStatsFast 249 80 79 37 = (350950, 50473541, 18137062) := by decide +kernel
private theorem rank0_0 : triRankChunk 183 80 79 37 70 180 0 = 681252 := by decide +kernel
private theorem rank0_1 : triRankChunk 183 80 79 37 70 110 681252 = 5680722 := by decide +kernel
private theorem rank0_2 : triRankChunk 183 80 79 37 70 40 5680722 = 16847834 := by decide +kernel
private theorem rank0_3 : triRankChunk 183 80 79 37 40 0 16847834 = 18612307 := by decide +kernel
private theorem rank0 : triRankFastB 183 249 80 79 37 = 18612307 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 70 + 180 by decide, triRankChunk_add, Nat.zero_add, rank0_0]
  rw [show 180 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, rank0_1]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank0_2]
  exact rank0_3
private def cML_ug0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669]
private def rIL_ug0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663]
private theorem cMF_ug0 : cFastB 80 79 37 329 79 80 = 1671 := by decide +kernel
private theorem root_ug0 : Nat.sqrt 1671 = 40 := by decide +kernel
private theorem cm_ug0 : buildCMid 80 79 37 329 (nmin (249 + 1) 79) 0 = cML_ug0 := by decide +kernel
private theorem rl_ug0 : buildRInf 3 1671 200 1 = rIL_ug0 := by decide +kernel
private theorem ug0_0 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 383 0 0 = (406091, 2365768) := by decide +kernel
private theorem ug0_1 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 357 406091 2365768 = (2843487, 22803126) := by decide +kernel
private theorem ug0_2 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 331 2843487 22803126 = (8834074, 90552600) := by decide +kernel
private theorem ug0_3 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 305 8834074 90552600 = (17158585, 241973271) := by decide +kernel
private theorem ug0_4 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 279 17158585 241973271 = (24751420, 508075995) := by decide +kernel
private theorem ug0_5 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 253 24751420 508075995 = (31320105, 890728853) := by decide +kernel
private theorem ug0_6 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 227 31320105 890728853 = (36765194, 1347874308) := by decide +kernel
private theorem ug0_7 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 201 36765194 1347874308 = (41080687, 1821552695) := by decide +kernel
private theorem ug0_8 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 175 41080687 1821552695 = (44266584, 2253025022) := by decide +kernel
private theorem ug0_9 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 149 44266584 2253025022 = (46324791, 2583887536) := by decide +kernel
private theorem ug0_10 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 123 46324791 2583887536 = (47335775, 2771451291) := by decide +kernel
private theorem ug0_11 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 97 47335775 2771451291 = (47597244, 2826391979) := by decide +kernel
private theorem ug0_12 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 71 47597244 2826391979 = (47602394, 2827604344) := by decide +kernel
private theorem ug0_13 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 45 47602394 2827604344 = (47602394, 2827604344) := by decide +kernel
private theorem ug0_14 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 26 19 47602394 2827604344 = (47602394, 2827604344) := by decide +kernel
private theorem ug0_15 : pluckerChunk 249 80 79 37 329 3 40 cML_ug0 rIL_ug0 1671 19 0 47602394 2827604344 = (47602394, 2827604344) := by decide +kernel
private theorem ug0 : pluckerUGFast 249 80 79 37 329 3 = (47602394, 2827604344) := by
  apply pluckerUGFast_of_chunk cMF_ug0 root_ug0 cm_ug0 rl_ug0
  rw [show 80 + 329 = 26 + 383 by decide, pluckerChunk_add, Nat.zero_add, ug0_0]
  rw [show 383 = 26 + 357 by decide, pluckerChunk_add, Nat.zero_add, ug0_1]
  rw [show 357 = 26 + 331 by decide, pluckerChunk_add, Nat.zero_add, ug0_2]
  rw [show 331 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, ug0_3]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, ug0_4]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, ug0_5]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug0_6]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug0_7]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug0_8]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug0_9]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug0_10]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug0_11]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug0_12]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug0_13]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug0_14]
  exact ug0_15
private theorem row0 : rowCheck 3735 3747 1 ⟨183,249,80,79,37,3,221160⟩ = true :=
  rowCheck_of_vals stats0 rank0 ug0 (by decide +kernel)

private theorem stats6 : triStatsFast 386 126 126 59 = (1321920, 295373300, 107821360) := by decide +kernel
private theorem rank6_0 : triRankChunk 284 126 126 59 70 317 0 = 1131664 := by decide +kernel
private theorem rank6_1 : triRankChunk 284 126 126 59 70 247 1131664 = 8899183 := by decide +kernel
private theorem rank6_2 : triRankChunk 284 126 126 59 70 177 8899183 = 30524591 := by decide +kernel
private theorem rank6_3 : triRankChunk 284 126 126 59 70 107 30524591 = 70995581 := by decide +kernel
private theorem rank6_4 : triRankChunk 284 126 126 59 70 37 70995581 = 106088263 := by decide +kernel
private theorem rank6_5 : triRankChunk 284 126 126 59 37 0 106088263 = 108436986 := by decide +kernel
private theorem rank6 : triRankFastB 284 386 126 126 59 = 108436986 := by
  apply triRankFastB_of_chunk
  rw [show 386 + 1 = 70 + 317 by decide, triRankChunk_add, Nat.zero_add, rank6_0]
  rw [show 317 = 70 + 247 by decide, triRankChunk_add, Nat.zero_add, rank6_1]
  rw [show 247 = 70 + 177 by decide, triRankChunk_add, Nat.zero_add, rank6_2]
  rw [show 177 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank6_3]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank6_4]
  exact rank6_5
private def cML_ug6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2369, 2427, 2484, 2540, 2595, 2649, 2702, 2754, 2805, 2855, 2904, 2952, 2999, 3045, 3090, 3134, 3177, 3219, 3260, 3300, 3339, 3377, 3414, 3450, 3485, 3519, 3552, 3584, 3615, 3645, 3674, 3702, 3729, 3755, 3780, 3804, 3827, 3849, 3870, 3890, 3909, 3927, 3944, 3960, 3975, 3989, 4002, 4014, 4025, 4035, 4044, 4052, 4059, 4065, 4070, 4074, 4077, 4079]
private def rIL_ug6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025]
private theorem cMF_ug6 : cFastB 126 126 59 512 126 126 = 4080 := by decide +kernel
private theorem root_ug6 : Nat.sqrt 4080 = 63 := by decide +kernel
private theorem cm_ug6 : buildCMid 126 126 59 512 (nmin (386 + 1) 126) 0 = cML_ug6 := by decide +kernel
private theorem rl_ug6 : buildRInf 9 4080 200 1 = rIL_ug6 := by decide +kernel
private theorem ug6_0 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 612 0 0 = (632590, 7478120) := by decide +kernel
private theorem ug6_1 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 586 632590 7478120 = (4514130, 63202353) := by decide +kernel
private theorem ug6_2 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 560 4514130 63202353 = (14318369, 232026829) := by decide +kernel
private theorem ug6_3 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 534 14318369 232026829 = (32300161, 595278033) := by decide +kernel
private theorem ug6_4 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 508 32300161 595278033 = (60151026, 1246539344) := by decide +kernel
private theorem ug6_5 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 482 60151026 1246539344 = (91031144, 2274491664) := by decide +kernel
private theorem ug6_6 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 456 91031144 2274491664 = (120009698, 3748353297) := by decide +kernel
private theorem ug6_7 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 430 120009698 3748353297 = (146621238, 5686915166) := by decide +kernel
private theorem ug6_8 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 404 146621238 5686915166 = (170580317, 8026753073) := by decide +kernel
private theorem ug6_9 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 378 170580317 8026753073 = (191786567, 10646452493) := by decide +kernel
private theorem ug6_10 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 352 191786567 10646452493 = (210234737, 13403548913) := by decide +kernel
private theorem ug6_11 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 326 210234737 13403548913 = (225924827, 16154622173) := by decide +kernel
private theorem ug6_12 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 300 225924827 16154622173 = (238856837, 18756252113) := by decide +kernel
private theorem ug6_13 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 274 238856837 18756252113 = (249030767, 21065018573) := by decide +kernel
private theorem ug6_14 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 248 249030767 21065018573 = (256448397, 22937976527) := by decide +kernel
private theorem ug6_15 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 222 256448397 22937976527 = (261217512, 24263085568) := by decide +kernel
private theorem ug6_16 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 196 261217512 24263085568 = (263724731, 25023727999) := by decide +kernel
private theorem ug6_17 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 170 263724731 25023727999 = (264594002, 25310639565) := by decide +kernel
private theorem ug6_18 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 144 264594002 25310639565 = (264675252, 25339671226) := by decide +kernel
private theorem ug6_19 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 118 264675252 25339671226 = (264675252, 25339671226) := by decide +kernel
private theorem ug6_20 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 92 264675252 25339671226 = (264675252, 25339671226) := by decide +kernel
private theorem ug6_21 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 66 264675252 25339671226 = (264675252, 25339671226) := by decide +kernel
private theorem ug6_22 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 40 264675252 25339671226 = (264675252, 25339671226) := by decide +kernel
private theorem ug6_23 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 26 14 264675252 25339671226 = (264675252, 25339671226) := by decide +kernel
private theorem ug6_24 : pluckerChunk 386 126 126 59 512 9 63 cML_ug6 rIL_ug6 4080 14 0 264675252 25339671226 = (264675252, 25339671226) := by decide +kernel
private theorem ug6 : pluckerUGFast 386 126 126 59 512 9 = (264675252, 25339671226) := by
  apply pluckerUGFast_of_chunk cMF_ug6 root_ug6 cm_ug6 rl_ug6
  rw [show 126 + 512 = 26 + 612 by decide, pluckerChunk_add, Nat.zero_add, ug6_0]
  rw [show 612 = 26 + 586 by decide, pluckerChunk_add, Nat.zero_add, ug6_1]
  rw [show 586 = 26 + 560 by decide, pluckerChunk_add, Nat.zero_add, ug6_2]
  rw [show 560 = 26 + 534 by decide, pluckerChunk_add, Nat.zero_add, ug6_3]
  rw [show 534 = 26 + 508 by decide, pluckerChunk_add, Nat.zero_add, ug6_4]
  rw [show 508 = 26 + 482 by decide, pluckerChunk_add, Nat.zero_add, ug6_5]
  rw [show 482 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, ug6_6]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, ug6_7]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, ug6_8]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, ug6_9]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug6_10]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug6_11]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug6_12]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug6_13]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug6_14]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug6_15]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug6_16]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug6_17]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug6_18]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug6_19]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug6_20]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug6_21]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug6_22]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug6_23]
  exact ug6_24
private theorem row6 : rowCheck 3735 3747 1 ⟨284,386,126,126,59,9,228344⟩ = true :=
  rowCheck_of_vals stats6 rank6 ug6 (by decide +kernel)

private theorem stats7 : triStatsFast 431 141 140 67 = (1843359, 460034524, 168403163) := by decide +kernel
private theorem rank7_0 : triRankChunk 317 141 140 67 70 362 0 = 1286779 := by decide +kernel
private theorem rank7_1 : triRankChunk 317 141 140 67 70 292 1286779 = 9923686 := by decide +kernel
private theorem rank7_2 : triRankChunk 317 141 140 67 70 222 9923686 = 34025027 := by decide +kernel
private theorem rank7_3 : triRankChunk 317 141 140 67 70 152 34025027 = 80674892 := by decide +kernel
private theorem rank7_4 : triRankChunk 317 141 140 67 70 82 80674892 = 144315716 := by decide +kernel
private theorem rank7_5 : triRankChunk 317 141 140 67 70 12 144315716 = 168465926 := by decide +kernel
private theorem rank7_6 : triRankChunk 317 141 140 67 12 0 168465926 = 168578311 := by decide +kernel
private theorem rank7 : triRankFastB 317 431 141 140 67 = 168578311 := by
  apply triRankFastB_of_chunk
  rw [show 431 + 1 = 70 + 362 by decide, triRankChunk_add, Nat.zero_add, rank7_0]
  rw [show 362 = 70 + 292 by decide, triRankChunk_add, Nat.zero_add, rank7_1]
  rw [show 292 = 70 + 222 by decide, triRankChunk_add, Nat.zero_add, rank7_2]
  rw [show 222 = 70 + 152 by decide, triRankChunk_add, Nat.zero_add, rank7_3]
  rw [show 152 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, rank7_4]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, rank7_5]
  exact rank7_6
private def cML_ug7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2889, 2955, 3020, 3084, 3147, 3209, 3270, 3330, 3389, 3447, 3504, 3560, 3615, 3669, 3722, 3774, 3825, 3875, 3924, 3972, 4019, 4065, 4110, 4154, 4197, 4239, 4280, 4320, 4359, 4397, 4434, 4470, 4505, 4539, 4572, 4604, 4635, 4665, 4694, 4722, 4749, 4775, 4800, 4824, 4847, 4869, 4890, 4910, 4929, 4947, 4964, 4980, 4995, 5009, 5022, 5034, 5045, 5055, 5064, 5072, 5079, 5085, 5090, 5094, 5097]
private def rIL_ug7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584, 3646, 3708, 3771, 3834, 3898, 3962, 4027, 4092, 4158, 4224, 4291, 4358, 4426, 4494, 4563, 4632, 4702, 4772, 4843, 4914, 4986, 5058]
private theorem cMF_ug7 : cFastB 141 140 67 572 140 141 = 5099 := by decide +kernel
private theorem root_ug7 : Nat.sqrt 5099 = 71 := by decide +kernel
private theorem cm_ug7 : buildCMid 141 140 67 572 (nmin (431 + 1) 140) 0 = cML_ug7 := by decide +kernel
private theorem rl_ug7 : buildRInf 11 5099 200 1 = rIL_ug7 := by decide +kernel
private theorem ug7_0 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 687 0 0 = (706937, 9770312) := by decide +kernel
private theorem ug7_1 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 661 706937 9770312 = (5062509, 80988036) := by decide +kernel
private theorem ug7_2 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 635 5062509 80988036 = (16118349, 293301900) := by decide +kernel
private theorem ug7_3 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 609 16118349 293301900 = (36507195, 745270206) := by decide +kernel
private theorem ug7_4 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 583 36507195 745270206 = (68442891, 1550289938) := by decide +kernel
private theorem ug7_5 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 557 68442891 1550289938 = (111142701, 2828830820) := by decide +kernel
private theorem ug7_6 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 531 111142701 2828830820 = (153292247, 4679749114) := by decide +kernel
private theorem ug7_7 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 505 153292247 4679749114 = (192851405, 7176058902) := by decide +kernel
private theorem ug7_8 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 479 192851405 7176058902 = (229345777, 10312116461) := by decide +kernel
private theorem ug7_9 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 453 229345777 10312116461 = (262494265, 13992014899) := by decide +kernel
private theorem ug7_10 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 427 262494265 13992014899 = (292199954, 18059299523) := by decide +kernel
private theorem ug7_11 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 401 292199954 18059299523 = (318458719, 22335549267) := by decide +kernel
private theorem ug7_12 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 375 318458719 22335549267 = (341270560, 26641524083) := by decide +kernel
private theorem ug7_13 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 349 341270560 26641524083 = (360635477, 30797983923) := by decide +kernel
private theorem ug7_14 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 323 360635477 30797983923 = (376553470, 34625688739) := by decide +kernel
private theorem ug7_15 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 297 376553470 34625688739 = (389024539, 37945398483) := by decide +kernel
private theorem ug7_16 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 271 389024539 37945398483 = (398062830, 40582193775) := by decide +kernel
private theorem ug7_17 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 245 398062830 40582193775 = (403883866, 42428422475) := by decide +kernel
private theorem ug7_18 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 219 403883866 42428422475 = (406994987, 43495428453) := by decide +kernel
private theorem ug7_19 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 193 406994987 43495428453 = (408134385, 43917198533) := by decide +kernel
private theorem ug7_20 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 167 408134385 43917198533 = (408268255, 43970513076) := by decide +kernel
private theorem ug7_21 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 141 408268255 43970513076 = (408268255, 43970513076) := by decide +kernel
private theorem ug7_22 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 115 408268255 43970513076 = (408268255, 43970513076) := by decide +kernel
private theorem ug7_23 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 89 408268255 43970513076 = (408268255, 43970513076) := by decide +kernel
private theorem ug7_24 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 63 408268255 43970513076 = (408268255, 43970513076) := by decide +kernel
private theorem ug7_25 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 37 408268255 43970513076 = (408268255, 43970513076) := by decide +kernel
private theorem ug7_26 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 26 11 408268255 43970513076 = (408268255, 43970513076) := by decide +kernel
private theorem ug7_27 : pluckerChunk 431 141 140 67 572 11 71 cML_ug7 rIL_ug7 5099 11 0 408268255 43970513076 = (408268255, 43970513076) := by decide +kernel
private theorem ug7 : pluckerUGFast 431 141 140 67 572 11 = (408268255, 43970513076) := by
  apply pluckerUGFast_of_chunk cMF_ug7 root_ug7 cm_ug7 rl_ug7
  rw [show 141 + 572 = 26 + 687 by decide, pluckerChunk_add, Nat.zero_add, ug7_0]
  rw [show 687 = 26 + 661 by decide, pluckerChunk_add, Nat.zero_add, ug7_1]
  rw [show 661 = 26 + 635 by decide, pluckerChunk_add, Nat.zero_add, ug7_2]
  rw [show 635 = 26 + 609 by decide, pluckerChunk_add, Nat.zero_add, ug7_3]
  rw [show 609 = 26 + 583 by decide, pluckerChunk_add, Nat.zero_add, ug7_4]
  rw [show 583 = 26 + 557 by decide, pluckerChunk_add, Nat.zero_add, ug7_5]
  rw [show 557 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, ug7_6]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, ug7_7]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, ug7_8]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, ug7_9]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, ug7_10]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, ug7_11]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, ug7_12]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug7_13]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug7_14]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug7_15]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug7_16]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug7_17]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug7_18]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug7_19]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug7_20]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug7_21]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug7_22]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug7_23]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug7_24]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug7_25]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug7_26]
  exact ug7_27
private theorem row7 : rowCheck 3735 3747 1 ⟨317,431,141,140,67,11,195962⟩ = true :=
  rowCheck_of_vals stats7 rank7 ug7 (by decide +kernel)

private theorem stats8 : triStatsFast 499 162 160 74 = (2795809, 806976876, 292871547) := by decide +kernel
private theorem rank8_0 : triRankChunk 367 162 160 74 70 430 0 = 1449967 := by decide +kernel
private theorem rank8_1 : triRankChunk 367 162 160 74 70 360 1449967 = 11005718 := by decide +kernel
private theorem rank8_2 : triRankChunk 367 162 160 74 70 290 11005718 = 37914494 := by decide +kernel
private theorem rank8_3 : triRankChunk 367 162 160 74 70 220 37914494 = 91232109 := by decide +kernel
private theorem rank8_4 : triRankChunk 367 162 160 74 70 150 91232109 = 176397129 := by decide +kernel
private theorem rank8_5 : triRankChunk 367 162 160 74 70 80 176397129 = 269062716 := by decide +kernel
private theorem rank8_6 : triRankChunk 367 162 160 74 70 10 269062716 = 296227686 := by decide +kernel
private theorem rank8_7 : triRankChunk 367 162 160 74 10 0 296227686 = 296306941 := by decide +kernel
private theorem rank8 : triRankFastB 367 499 162 160 74 = 296306941 := by
  apply triRankFastB_of_chunk
  rw [show 499 + 1 = 70 + 430 by decide, triRankChunk_add, Nat.zero_add, rank8_0]
  rw [show 430 = 70 + 360 by decide, triRankChunk_add, Nat.zero_add, rank8_1]
  rw [show 360 = 70 + 290 by decide, triRankChunk_add, Nat.zero_add, rank8_2]
  rw [show 290 = 70 + 220 by decide, triRankChunk_add, Nat.zero_add, rank8_3]
  rw [show 220 = 70 + 150 by decide, triRankChunk_add, Nat.zero_add, rank8_4]
  rw [show 150 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank8_5]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank8_6]
  exact rank8_7
private def cML_ug8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2925, 3000, 3075, 3150, 3225, 3300, 3375, 3450, 3525, 3600, 3675, 3750, 3825, 3900, 3974, 4047, 4119, 4190, 4260, 4329, 4397, 4464, 4530, 4595, 4659, 4722, 4784, 4845, 4905, 4964, 5022, 5079, 5135, 5190, 5244, 5297, 5349, 5400, 5450, 5499, 5547, 5594, 5640, 5685, 5729, 5772, 5814, 5855, 5895, 5934, 5972, 6009, 6045, 6080, 6114, 6147, 6179, 6210, 6240, 6269, 6297, 6324, 6350, 6375, 6399, 6422, 6444, 6465, 6485, 6504, 6522, 6539, 6555, 6570, 6584, 6597, 6609, 6620, 6630, 6639, 6647, 6654, 6660, 6665, 6669]
private def rIL_ug8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049, 3107, 3166, 3225, 3285, 3345, 3406, 3467, 3529, 3591, 3654, 3717, 3781, 3845, 3910, 3975, 4041, 4107, 4174, 4241, 4309, 4377, 4446, 4515, 4585, 4655, 4726, 4797, 4869, 4941, 5014, 5087, 5161, 5235, 5310, 5385, 5461, 5537, 5614, 5691, 5769, 5847, 5926, 6005, 6085, 6165, 6246, 6327, 6409, 6491, 6574, 6657]
private theorem cMF_ug8 : cFastB 162 160 74 661 160 162 = 6672 := by decide +kernel
private theorem root_ug8 : Nat.sqrt 6672 = 81 := by decide +kernel
private theorem cm_ug8 : buildCMid 162 160 74 661 (nmin (499 + 1) 160) 0 = cML_ug8 := by decide +kernel
private theorem rl_ug8 : buildRInf 14 6672 200 1 = rIL_ug8 := by decide +kernel
private theorem ug8_0 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 797 0 0 = (819322, 13780738) := by decide +kernel
private theorem ug8_1 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 771 819322 13780738 = (5891454, 111900363) := by decide +kernel
private theorem ug8_2 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 745 5891454 111900363 = (18839249, 399156662) := by decide +kernel
private theorem ug8_3 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 719 18839249 399156662 = (42866665, 1002950906) := by decide +kernel
private theorem ug8_4 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 693 42866665 1002950906 = (80758766, 2069216896) := by decide +kernel
private theorem ug8_5 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 667 80758766 2069216896 = (134867333, 3758333977) := by decide +kernel
private theorem ug8_6 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 641 134867333 3758333977 = (200624921, 6229228282) := by decide +kernel
private theorem ug8_7 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 615 200624921 6229228282 = (264170788, 9604556454) := by decide +kernel
private theorem ug8_8 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 589 264170788 9604556454 = (324267458, 13972080925) := by decide +kernel
private theorem ug8_9 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 563 324267458 13972080925 = (380380056, 19323255857) := by decide +kernel
private theorem ug8_10 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 537 380380056 19323255857 = (432159028, 25546067286) := by decide +kernel
private theorem ug8_11 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 511 432159028 25546067286 = (479443148, 32451268017) := by decide +kernel
private theorem ug8_12 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 485 479443148 32451268017 = (522216996, 39808009032) := by decide +kernel
private theorem ug8_13 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 459 522216996 39808009032 = (560480572, 47381756187) := by decide +kernel
private theorem ug8_14 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 433 560480572 47381756187 = (594233876, 54937975338) := by decide +kernel
private theorem ug8_15 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 407 594233876 54937975338 = (623476908, 62242132341) := by decide +kernel
private theorem ug8_16 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 381 623476908 62242132341 = (648209668, 69059693052) := by decide +kernel
private theorem ug8_17 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 355 648209668 69059693052 = (668432156, 75156123327) := by decide +kernel
private theorem ug8_18 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 329 668432156 75156123327 = (684144782, 80297028832) := by decide +kernel
private theorem ug8_19 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 303 684144782 80297028832 = (695432790, 84279001943) := by decide +kernel
private theorem ug8_20 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 277 695432790 84279001943 = (702708773, 87032346388) := by decide +kernel
private theorem ug8_21 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 251 702708773 87032346388 = (706649372, 88627149983) := by decide +kernel
private theorem ug8_22 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 225 706649372 88627149983 = (708159751, 89280672985) := by decide +kernel
private theorem ug8_23 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 199 708159751 89280672985 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_24 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 173 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_25 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 147 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_26 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 121 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_27 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 95 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_28 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 69 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_29 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 43 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_30 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 26 17 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8_31 : pluckerChunk 499 162 160 74 661 14 81 cML_ug8 rIL_ug8 6672 17 0 708373562 89379434126 = (708373562, 89379434126) := by decide +kernel
private theorem ug8 : pluckerUGFast 499 162 160 74 661 14 = (708373562, 89379434126) := by
  apply pluckerUGFast_of_chunk cMF_ug8 root_ug8 cm_ug8 rl_ug8
  rw [show 162 + 661 = 26 + 797 by decide, pluckerChunk_add, Nat.zero_add, ug8_0]
  rw [show 797 = 26 + 771 by decide, pluckerChunk_add, Nat.zero_add, ug8_1]
  rw [show 771 = 26 + 745 by decide, pluckerChunk_add, Nat.zero_add, ug8_2]
  rw [show 745 = 26 + 719 by decide, pluckerChunk_add, Nat.zero_add, ug8_3]
  rw [show 719 = 26 + 693 by decide, pluckerChunk_add, Nat.zero_add, ug8_4]
  rw [show 693 = 26 + 667 by decide, pluckerChunk_add, Nat.zero_add, ug8_5]
  rw [show 667 = 26 + 641 by decide, pluckerChunk_add, Nat.zero_add, ug8_6]
  rw [show 641 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug8_7]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug8_8]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug8_9]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug8_10]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug8_11]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug8_12]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug8_13]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug8_14]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug8_15]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug8_16]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug8_17]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug8_18]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug8_19]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug8_20]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug8_21]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug8_22]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug8_23]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug8_24]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug8_25]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug8_26]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug8_27]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug8_28]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug8_29]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug8_30]
  exact ug8_31
private theorem row8 : rowCheck 3735 3747 1 ⟨367,499,162,160,74,14,869577⟩ = true :=
  rowCheck_of_vals stats8 rank8 ug8 (by decide +kernel)

private theorem stats9 : triStatsFast 346 113 113 53 = (956907, 191666880, 69980706) := by decide +kernel
private theorem rank9_0 : triRankChunk 254 113 113 53 70 277 0 = 988479 := by decide +kernel
private theorem rank9_1 : triRankChunk 254 113 113 53 70 207 988479 = 7959145 := by decide +kernel
private theorem rank9_2 : triRankChunk 254 113 113 53 70 137 7959145 = 27269573 := by decide +kernel
private theorem rank9_3 : triRankChunk 254 113 113 53 70 67 27269573 = 59393251 := by decide +kernel
private theorem rank9_4 : triRankChunk 254 113 113 53 67 0 59393251 = 70010321 := by decide +kernel
private theorem rank9 : triRankFastB 254 346 113 113 53 = 70010321 := by
  apply triRankFastB_of_chunk
  rw [show 346 + 1 = 70 + 277 by decide, triRankChunk_add, Nat.zero_add, rank9_0]
  rw [show 277 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, rank9_1]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, rank9_2]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, rank9_3]
  exact rank9_4
private def cML_ug9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1916, 1968, 2019, 2069, 2118, 2166, 2213, 2259, 2304, 2348, 2391, 2433, 2474, 2514, 2553, 2591, 2628, 2664, 2699, 2733, 2766, 2798, 2829, 2859, 2888, 2916, 2943, 2969, 2994, 3018, 3041, 3063, 3084, 3104, 3123, 3141, 3158, 3174, 3189, 3203, 3216, 3228, 3239, 3249, 3258, 3266, 3273, 3279, 3284, 3288, 3291, 3293]
private def rIL_ug9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276]
private theorem cMF_ug9 : cFastB 113 113 53 459 113 113 = 3294 := by decide +kernel
private theorem root_ug9 : Nat.sqrt 3294 = 57 := by decide +kernel
private theorem cm_ug9 : buildCMid 113 113 53 459 (nmin (346 + 1) 113) 0 = cML_ug9 := by decide +kernel
private theorem rl_ug9 : buildRInf 4 3294 200 1 = rIL_ug9 := by decide +kernel
private theorem ug9_0 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 546 0 0 = (572075, 3902835) := by decide +kernel
private theorem ug9_1 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 520 572075 3902835 = (4067775, 36628053) := by decide +kernel
private theorem ug9_2 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 494 4067775 36628053 = (12853269, 144124599) := by decide +kernel
private theorem ug9_3 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 468 12853269 144124599 = (28875831, 388242543) := by decide +kernel
private theorem ug9_4 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 442 28875831 388242543 = (51487365, 840919960) := by decide +kernel
private theorem ug9_5 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 416 51487365 840919960 = (73557593, 1569094503) := by decide +kernel
private theorem ug9_6 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 390 73557593 1569094503 = (93998264, 2623984536) := by decide +kernel
private theorem ug9_7 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 364 93998264 2623984536 = (112425162, 4002378209) := by decide +kernel
private theorem ug9_8 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 338 112425162 4002378209 = (128655332, 5630341782) := by decide +kernel
private theorem ug9_9 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 312 128655332 5630341782 = (142658880, 7397498017) := by decide +kernel
private theorem ug9_10 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 286 142658880 7397498017 = (154435684, 9188074272) := by decide +kernel
private theorem ug9_11 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 260 154435684 9188074272 = (163985744, 10886279859) := by decide +kernel
private theorem ug9_12 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 234 163985744 10886279859 = (171309060, 12376324090) := by decide +kernel
private theorem ug9_13 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 208 171309060 12376324090 = (176416397, 13545041650) := by decide +kernel
private theorem ug9_14 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 182 176416397 13545041650 = (179458241, 14317476899) := by decide +kernel
private theorem ug9_15 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 156 179458241 14317476899 = (180821070, 14698216168) := by decide +kernel
private theorem ug9_16 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 130 180821070 14698216168 = (181120044, 14789662664) := by decide +kernel
private theorem ug9_17 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 104 181120044 14789662664 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_18 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 78 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_19 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 52 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_20 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 26 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_21 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 0 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9 : pluckerUGFast 346 113 113 53 459 4 = (181122406, 14790453452) := by
  apply pluckerUGFast_of_chunk cMF_ug9 root_ug9 cm_ug9 rl_ug9
  rw [show 113 + 459 = 26 + 546 by decide, pluckerChunk_add, Nat.zero_add, ug9_0]
  rw [show 546 = 26 + 520 by decide, pluckerChunk_add, Nat.zero_add, ug9_1]
  rw [show 520 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, ug9_2]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, ug9_3]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, ug9_4]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug9_5]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug9_6]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug9_7]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug9_8]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug9_9]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug9_10]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug9_11]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug9_12]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug9_13]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug9_14]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug9_15]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug9_16]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug9_17]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug9_18]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug9_19]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug9_20]
  exact ug9_21
private theorem row9 : rowCheck 3735 3747 1 ⟨254,346,113,113,53,4,1960⟩ = true :=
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
private theorem row10 : rowCheck 3735 3747 2 ⟨45,61,19,19,9,2,69⟩ = true :=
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
private theorem row11 : rowCheck 3735 3747 2 ⟨47,64,20,20,9,1,54⟩ = true :=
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
private theorem row12 : skewCheck 3735 3747 25000 12 ⟨149,203,63,63,25,48,146⟩ = true :=
  skewCheck_of_vals stats12 rank12 skew12 ug12 (by decide +kernel)

private theorem stats13 : triStatsFast 130 39 39 14 = (43485, 3235895, 1060695) := by decide +kernel
private theorem rank13_0 : triRankChunk 95 39 39 14 70 61 0 = 300814 := by decide +kernel
private theorem rank13_1 : triRankChunk 95 39 39 14 61 0 300814 = 1209665 := by decide +kernel
private theorem rank13 : triRankFastB 95 130 39 39 14 = 1209665 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, rank13_0]
  exact rank13_1
private def cML_ug13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_ug13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387]
private theorem cMF_ug13 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem root_ug13 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_ug13 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_ug13 := by decide +kernel
private theorem rl_ug13 : buildRInf 18 390 200 1 = rIL_ug13 := by decide +kernel
private theorem ug13_0 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 182 0 0 = (174405, 3634875) := by decide +kernel
private theorem ug13_1 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 156 174405 3634875 = (929875, 23768489) := by decide +kernel
private theorem ug13_2 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 130 929875 23768489 = (1560869, 54517870) := by decide +kernel
private theorem ug13_3 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 104 1560869 54517870 = (1928223, 81828439) := by decide +kernel
private theorem ug13_4 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 78 1928223 81828439 = (2038498, 92679050) := by decide +kernel
private theorem ug13_5 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 52 2038498 92679050 = (2039132, 92756784) := by decide +kernel
private theorem ug13_6 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 26 2039132 92756784 = (2039132, 92756784) := by decide +kernel
private theorem ug13_7 : pluckerChunk 130 39 39 14 169 18 19 cML_ug13 rIL_ug13 390 26 0 2039132 92756784 = (2039132, 92756784) := by decide +kernel
private theorem ug13 : pluckerUGFast 130 39 39 14 169 18 = (2039132, 92756784) := by
  apply pluckerUGFast_of_chunk cMF_ug13 root_ug13 cm_ug13 rl_ug13
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug13_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug13_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug13_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug13_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug13_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug13_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug13_6]
  exact ug13_7
private def cML_skew13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_skew13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_skew13 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem root_skew13 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_skew13 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_skew13 := by decide +kernel
private theorem rl_skew13 : buildRInf 14 390 200 1 = rIL_skew13 := by decide +kernel
private theorem skew13_0 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 182 0 0 = (181321, 3053539) := by decide +kernel
private theorem skew13_1 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 156 181321 3053539 = (972914, 20899071) := by decide +kernel
private theorem skew13_2 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 130 972914 20899071 = (1647146, 50888030) := by decide +kernel
private theorem skew13_3 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 104 1647146 50888030 = (2057738, 79686553) := by decide +kernel
private theorem skew13_4 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 78 2057738 79686553 = (2207091, 93827555) := by decide +kernel
private theorem skew13_5 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 52 2207091 93827555 = (2211416, 94334951) := by decide +kernel
private theorem skew13_6 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 26 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem skew13_7 : pluckerChunk 130 39 39 14 169 14 19 cML_skew13 rIL_skew13 390 26 0 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem skew13 : pluckerUGFast 130 39 39 14 169 14 = (2211416, 94334951) := by
  apply pluckerUGFast_of_chunk cMF_skew13 root_skew13 cm_skew13 rl_skew13
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, skew13_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, skew13_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, skew13_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, skew13_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, skew13_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, skew13_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, skew13_6]
  exact skew13_7
private theorem row13 : skewCheck 3735 3747 25000 14 ⟨95,130,39,39,14,18,132⟩ = true :=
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
private theorem row14 : skewCheck 3735 3747 25000 23 ⟨150,205,61,61,23,37,189⟩ = true :=
  skewCheck_of_vals stats14 rank14 skew14 ug14 (by decide +kernel)

theorem win28_skewI : skewCheck win28.lo win28.hi 25000 win28.mI win28.skI = true := row12
theorem win28_skewT : skewCheck win28.lo win28.hi 25000 win28.mT win28.skT = true := row13
theorem win28_skewU : skewCheck win28.lo win28.hi 25000 win28.mU win28.skU = true := row14
theorem win28_ok : windowCheck win28 = true :=
  windowCheck_of_rows (W := win28) (by decide) (by decide) (by decide) row0 row0 row0 row0 row0 row0 row6 row7 row8 row9 row10 row11
end Koala7000.MiddleBanks
