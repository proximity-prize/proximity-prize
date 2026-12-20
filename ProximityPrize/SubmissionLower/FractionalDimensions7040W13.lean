import ProximityPrize.SubmissionLower.FractionalDimensions7040W12
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704013 : WindowCert :=
  { lo := 3001, hi := 3100
    ones := ![
    ⟨194,264,84,84,39,2,127573⟩,
    ⟨194,264,84,84,39,2,127573⟩,
    ⟨194,264,84,84,39,2,127573⟩,
    ⟨194,264,84,84,39,2,127573⟩,
    ⟨194,264,84,84,39,2,127573⟩,
    ⟨194,264,84,84,39,2,127573⟩,
    ⟨285,387,127,127,60,7,22957⟩,
    ⟨297,404,132,132,62,8,118916⟩,
    ⟨297,404,132,132,62,8,118916⟩,
    ⟨304,413,137,137,65,3,1593⟩]
    h0 := ⟨58,79,26,25,12,1,63⟩
    h1 := ⟨58,79,26,25,12,1,63⟩
    mI := 0
    skI := ⟨128,201,65,65,30,187,1⟩
    mT := 0
    skT := ⟨64,202,69,69,32,197,1⟩
    mU := 0
    skU := ⟨64,202,69,69,32,197,1⟩
  }

private theorem stats_r0 : triStatsFast 264 84 84 39 = (410320, 62494220, 22288020) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 194 84 84 39 70 195 0 = 691916 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 194 84 84 39 70 125 691916 = 5857935 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 194 84 84 39 70 55 5857935 = 18725200 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 194 84 84 39 55 0 18725200 = 23095600 := by decide +kernel
private theorem rank_r0 : triRankFastB 194 264 84 84 39 = 23095600 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 70 + 195 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 195 = 70 + 125 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 125 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797]
private theorem cMF_ug_r0 : cFastB 84 84 39 348 84 84 = 1840 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 84 84 39 348 (nmin (264 + 1) 84) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 2 1840 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 406 0 0 = (433755, 2092845) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 380 433755 2092845 = (3047535, 21381783) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 354 3047535 21381783 = (9504469, 87834781) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 328 9504469 87834781 = (19279945, 240964076) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 302 19279945 240964076 = (28503516, 518912680) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 276 28503516 518912680 = (36686327, 940045347) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 250 36686327 940045347 = (43651635, 1474362969) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 224 43651635 1474362969 = (49373169, 2061156059) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 198 49373169 2061156059 = (53850863, 2635752757) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 172 53850863 2635752757 = (57084717, 3133473383) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 146 57084717 3133473383 = (59086612, 3491938803) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 120 59086612 3491938803 = (59999654, 3678015627) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 94 59999654 3678015627 = (60192925, 3722177555) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 68 60192925 3722177555 = (60193774, 3722394666) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 42 60193774 3722394666 = (60193774, 3722394666) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 26 16 60193774 3722394666 = (60193774, 3722394666) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 264 84 84 39 348 2 42 cML_ug_r0 rIL_ug_r0 1840 16 0 60193774 3722394666 = (60193774, 3722394666) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 264 84 84 39 348 2 = (60193774, 3722394666) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 84 + 348 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 3001 3100 1 ⟨194,264,84,84,39,2,127573⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 387 127 127 60 = (1346026, 301750408, 110696944) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 285 127 127 60 70 318 0 = 1179591 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 285 127 127 60 70 248 1179591 = 9131731 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 285 127 127 60 70 178 9131731 = 31143476 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 285 127 127 60 70 108 31143476 = 72293277 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 285 127 127 60 70 38 72293277 = 108294074 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 285 127 127 60 38 0 108294074 = 110835704 := by decide +kernel
private theorem rank_r6 : triRankFastB 285 387 127 127 60 = 110835704 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2196, 2257, 2318, 2378, 2437, 2495, 2552, 2608, 2663, 2717, 2770, 2822, 2873, 2923, 2972, 3020, 3067, 3113, 3158, 3202, 3245, 3287, 3328, 3368, 3407, 3445, 3482, 3518, 3553, 3587, 3620, 3652, 3683, 3713, 3742, 3770, 3797, 3823, 3848, 3872, 3895, 3917, 3938, 3958, 3977, 3995, 4012, 4028, 4043, 4057, 4070, 4082, 4093, 4103, 4112, 4120, 4127, 4133, 4138, 4142, 4145, 4147]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141]
private theorem cMF_ug_r6 : cFastB 127 127 60 514 127 127 = 4148 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 4148 = 64 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 127 127 60 514 (nmin (387 + 1) 127) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 7 4148 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 615 0 0 = (637777, 6263844) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 589 637777 6263844 = (4552389, 54632040) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 563 4552389 54632040 = (14443949, 205164864) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 537 14443949 205164864 = (32593675, 535461226) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 511 32593675 535461226 = (60788172, 1136524777) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 485 60788172 1136524777 = (92567208, 2098113933) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 459 92567208 2098113933 = (122544990, 3495257249) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 433 122544990 3495257249 = (150220950, 5365707919) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 407 150220950 5365707919 = (175252077, 7665319510) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 381 175252077 7665319510 = (197495207, 10281523256) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 355 197495207 10281523256 = (216934289, 13071550938) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 329 216934289 13071550938 = (233569323, 15889592060) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 303 233569323 15889592060 = (247400309, 18589836126) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 277 247400309 18589836126 = (258427247, 21026472640) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 251 258427247 21026472640 = (266650761, 23053853970) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 225 266650761 23053853970 = (272146550, 24547819336) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 199 272146550 24547819336 = (275240004, 25467121624) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 173 275240004 25467121624 = (276493555, 25872519237) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 147 276493555 25872519237 = (276698123, 25944259799) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 121 276698123 25944259799 = (276698130, 25944262499) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 95 276698130 25944262499 = (276698130, 25944262499) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 69 276698130 25944262499 = (276698130, 25944262499) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 43 276698130 25944262499 = (276698130, 25944262499) := by decide +kernel
private theorem ug_r6_23 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 26 17 276698130 25944262499 = (276698130, 25944262499) := by decide +kernel
private theorem ug_r6_24 : pluckerChunk 387 127 127 60 514 7 64 cML_ug_r6 rIL_ug_r6 4148 17 0 276698130 25944262499 = (276698130, 25944262499) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 387 127 127 60 514 7 = (276698130, 25944262499) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_23]
  exact ug_r6_24
private theorem r6 : rowCheck 3001 3100 1 ⟨285,387,127,127,60,7,22957⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 404 132 132 62 = (1516347, 354662679, 129603831) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 297 132 132 62 70 335 0 = 1183419 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 297 132 132 62 70 265 1183419 = 9266638 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 297 132 132 62 70 195 9266638 = 31837490 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 297 132 132 62 70 125 31837490 = 74889378 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 297 132 132 62 70 55 74889378 = 122386590 := by decide +kernel
private theorem rank_r7_5 : triRankChunk 297 132 132 62 55 0 122386590 = 129891780 := by decide +kernel
private theorem rank_r7 : triRankFastB 297 404 132 132 62 = 129891780 := by
  apply triRankFastB_of_chunk
  rw [show 404 + 1 = 70 + 335 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 335 = 70 + 265 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 265 = 70 + 195 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 195 = 70 + 125 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  rw [show 125 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, rank_r7_4]
  exact rank_r7_5
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448]
private theorem cMF_ug_r7 : cFastB 132 132 62 536 132 132 = 4473 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 132 132 62 536 (nmin (404 + 1) 132) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 8 4473 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 642 0 0 = (665441, 7200773) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 616 665441 7200773 = (4756437, 61830861) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 590 4756437 61830861 = (15113709, 229744029) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 564 15113709 229744029 = (34159083, 595132389) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 538 34159083 595132389 = (63891059, 1256452102) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 512 63891059 1256452102 = (99904838, 2314425220) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 486 99904838 2314425220 = (134120730, 3852892146) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 460 134120730 3852892146 = (165951069, 5925344730) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 434 165951069 5925344730 = (194995942, 8504392375) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 408 194995942 8504392375 = (221056406, 11484016974) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 382 221056406 11484016974 = (244093329, 14715092562) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 356 244093329 14715092562 = (264106504, 18040420126) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 330 264106504 18040420126 = (281095931, 21302764770) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 304 281095931 21302764770 = (295061610, 24344891598) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 278 295061610 24344891598 = (306003541, 27009565714) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 252 306003541 27009565714 = (313931009, 29142187160) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 226 313931009 29142187160 = (319013749, 30638149389) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 200 319013749 30638149389 = (321689422, 31494138653) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 174 321689422 31494138653 = (322625916, 31818919296) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 148 322625916 31818919296 = (322717591, 31853238950) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 122 322717591 31853238950 = (322717591, 31853238950) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 96 322717591 31853238950 = (322717591, 31853238950) := by decide +kernel
private theorem ug_r7_22 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 70 322717591 31853238950 = (322717591, 31853238950) := by decide +kernel
private theorem ug_r7_23 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 44 322717591 31853238950 = (322717591, 31853238950) := by decide +kernel
private theorem ug_r7_24 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 26 18 322717591 31853238950 = (322717591, 31853238950) := by decide +kernel
private theorem ug_r7_25 : pluckerChunk 404 132 132 62 536 8 66 cML_ug_r7 rIL_ug_r7 4473 18 0 322717591 31853238950 = (322717591, 31853238950) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 404 132 132 62 536 8 = (322717591, 31853238950) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 132 + 536 = 26 + 642 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 642 = 26 + 616 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 616 = 26 + 590 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 590 = 26 + 564 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 564 = 26 + 538 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 538 = 26 + 512 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 512 = 26 + 486 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 486 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_21]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_22]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_23]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_24]
  exact ug_r7_25
private theorem r7 : rowCheck 3001 3100 1 ⟨297,404,132,132,62,8,118916⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r9 : triStatsFast 413 137 137 65 = (1664619, 398813162, 147687617) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 304 137 137 65 70 344 0 = 1336440 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 304 137 137 65 70 274 1336440 = 10033983 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 304 137 137 65 70 204 10033983 = 33981728 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 304 137 137 65 70 134 33981728 = 79709144 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 304 137 137 65 70 64 79709144 = 134047253 := by decide +kernel
private theorem rank_r9_5 : triRankChunk 304 137 137 65 64 0 134047253 = 145796133 := by decide +kernel
private theorem rank_r9 : triRankFastB 304 413 137 137 65 = 145796133 := by
  apply triRankFastB_of_chunk
  rw [show 413 + 1 = 70 + 344 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 344 = 70 + 274 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 274 = 70 + 204 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 204 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_r9_4]
  exact rank_r9_5
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2277, 2343, 2409, 2475, 2541, 2607, 2673, 2738, 2802, 2865, 2927, 2988, 3048, 3107, 3165, 3222, 3278, 3333, 3387, 3440, 3492, 3543, 3593, 3642, 3690, 3737, 3783, 3828, 3872, 3915, 3957, 3998, 4038, 4077, 4115, 4152, 4188, 4223, 4257, 4290, 4322, 4353, 4383, 4412, 4440, 4467, 4493, 4518, 4542, 4565, 4587, 4608, 4628, 4647, 4665, 4682, 4698, 4713, 4727, 4740, 4752, 4763, 4773, 4782, 4790, 4797, 4803, 4808, 4812, 4815, 4817]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812]
private theorem cMF_ug_r9 : cFastB 137 137 65 550 137 137 = 4818 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 4818 = 69 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 137 137 65 550 (nmin (413 + 1) 137) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 3 4818 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 661 0 0 = (689647, 4014296) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 635 689647 4014296 = (4934979, 39471594) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 609 4934979 39471594 = (15699749, 160113598) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 583 15699749 160113598 = (35528815, 441181116) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 557 35528815 441181116 = (66548141, 975343170) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 531 66548141 975343170 = (106579279, 1865510508) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 505 106579279 1865510508 = (145595929, 3207628034) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 479 145595929 3207628034 = (182493714, 5086471981) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 453 182493714 5086471981 = (216725522, 7544739707) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 427 216725522 7544739707 = (247898422, 10536559294) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 401 247898422 10536559294 = (275839317, 13935667615) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 375 275839317 13935667615 = (300523301, 17577732184) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 349 300523301 17577732184 = (321950317, 21293400309) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 323 321950317 21293400309 = (340120365, 24913309654) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 297 340120365 24913309654 = (355033445, 28268097883) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 271 355033445 28268097883 = (366689637, 31188423860) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 245 366689637 31188423860 = (375126832, 33515951582) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 219 375126832 33515951582 = (380570868, 35154844923) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 193 380570868 35154844923 = (383478721, 36104512039) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 167 383478721 36104512039 = (384535855, 36478210847) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 141 384535855 36478210847 = (384655557, 36523845427) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 115 384655557 36523845427 = (384655557, 36523845427) := by decide +kernel
private theorem ug_r9_22 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 89 384655557 36523845427 = (384655557, 36523845427) := by decide +kernel
private theorem ug_r9_23 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 63 384655557 36523845427 = (384655557, 36523845427) := by decide +kernel
private theorem ug_r9_24 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 37 384655557 36523845427 = (384655557, 36523845427) := by decide +kernel
private theorem ug_r9_25 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 26 11 384655557 36523845427 = (384655557, 36523845427) := by decide +kernel
private theorem ug_r9_26 : pluckerChunk 413 137 137 65 550 3 69 cML_ug_r9 rIL_ug_r9 4818 11 0 384655557 36523845427 = (384655557, 36523845427) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 413 137 137 65 550 3 = (384655557, 36523845427) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 137 + 550 = 26 + 661 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 661 = 26 + 635 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 635 = 26 + 609 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 609 = 26 + 583 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 583 = 26 + 557 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 557 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_21]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_22]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_23]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_24]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_25]
  exact ug_r9_26
private theorem r9 : rowCheck 3001 3100 1 ⟨304,413,137,137,65,3,1593⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 79 26 25 12 = (13011, 594970, 216073) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 58 26 25 12 70 10 0 = 208842 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 58 26 25 12 10 0 208842 = 220117 := by decide +kernel
private theorem rank_r10 : triRankFastB 58 79 26 25 12 = 220117 := by
  apply triRankFastB_of_chunk
  rw [show 79 + 1 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192]
private def rIL_ug_r10 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_ug_r10 : cFastB 26 25 12 105 25 26 = 194 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 194 = 13 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 26 25 12 105 (nmin (79 + 1) 25) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 1 194 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 79 26 25 12 105 1 13 cML_ug_r10 rIL_ug_r10 194 26 105 0 0 = (115619, 445794) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 79 26 25 12 105 1 13 cML_ug_r10 rIL_ug_r10 194 26 79 115619 445794 = (386280, 3887504) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 79 26 25 12 105 1 13 cML_ug_r10 rIL_ug_r10 194 26 53 386280 3887504 = (532452, 9149839) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 79 26 25 12 105 1 13 cML_ug_r10 rIL_ug_r10 194 26 27 532452 9149839 = (561091, 10793860) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 79 26 25 12 105 1 13 cML_ug_r10 rIL_ug_r10 194 26 1 561091 10793860 = (561091, 10793860) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 79 26 25 12 105 1 13 cML_ug_r10 rIL_ug_r10 194 1 0 561091 10793860 = (561091, 10793860) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 79 26 25 12 105 1 = (561091, 10793860) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 26 + 105 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 3001 3100 2 ⟨58,79,26,25,12,1,63⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w13_stage0 : triStatsFast 201 65 65 30 = (189162, 21979806, 7934760) := by decide +kernel
private theorem rank_w13_stage0_0 : triRankChunk 148 65 65 30 70 132 0 = 583851 := by decide +kernel
private theorem rank_w13_stage0_1 : triRankChunk 148 65 65 30 70 62 583851 = 4694766 := by decide +kernel
private theorem rank_w13_stage0_2 : triRankChunk 148 65 65 30 62 0 4694766 = 8133831 := by decide +kernel
private theorem rank_w13_stage0 : triRankFastB 148 201 65 65 30 = 8133831 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 70 + 132 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage0_0]
  rw [show 132 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage0_1]
  exact rank_w13_stage0_2
private def cML_ug_w13_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_ug_w13_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w13_stage0 : cFastB 65 65 30 266 65 65 = 1116 := by decide +kernel
private theorem root_ug_w13_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_ug_w13_stage0 : buildCMid 65 65 30 266 (nmin (201 + 1) 65) 0 = cML_ug_w13_stage0 := by decide +kernel
private theorem rl_ug_w13_stage0 : buildRInf 61 1116 200 1 = rIL_ug_w13_stage0 := by decide +kernel
private theorem ug_w13_stage0_0 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 305 0 0 = (222817, 14223642) := by decide +kernel
private theorem ug_w13_stage0_1 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 279 222817 14223642 = (1491669, 98546406) := by decide +kernel
private theorem ug_w13_stage0_2 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 253 1491669 98546406 = (4086121, 286152672) := by decide +kernel
private theorem ug_w13_stage0_3 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 227 4086121 286152672 = (6254027, 491528544) := by decide +kernel
private theorem ug_w13_stage0_4 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 201 6254027 491528544 = (7667517, 662147200) := by decide +kernel
private theorem ug_w13_stage0_5 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 175 7667517 662147200 = (8330687, 759366736) := by decide +kernel
private theorem ug_w13_stage0_6 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 149 8330687 759366736 = (8425342, 775597542) := by decide +kernel
private theorem ug_w13_stage0_7 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 123 8425342 775597542 = (8425342, 775597542) := by decide +kernel
private theorem ug_w13_stage0_8 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 97 8425342 775597542 = (8425342, 775597542) := by decide +kernel
private theorem ug_w13_stage0_9 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 71 8425342 775597542 = (8425342, 775597542) := by decide +kernel
private theorem ug_w13_stage0_10 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 45 8425342 775597542 = (8425342, 775597542) := by decide +kernel
private theorem ug_w13_stage0_11 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 26 19 8425342 775597542 = (8425342, 775597542) := by decide +kernel
private theorem ug_w13_stage0_12 : pluckerChunk 201 65 65 30 266 61 33 cML_ug_w13_stage0 rIL_ug_w13_stage0 1116 19 0 8425342 775597542 = (8425342, 775597542) := by decide +kernel
private theorem ug_w13_stage0 : pluckerUGFast 201 65 65 30 266 61 = (8425342, 775597542) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage0 root_ug_w13_stage0 cm_ug_w13_stage0 rl_ug_w13_stage0
  rw [show 65 + 266 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage0_11]
  exact ug_w13_stage0_12
private def cML_other_w13_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_other_w13_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w13_stage0 : cFastB 65 65 30 266 65 65 = 1116 := by decide +kernel
private theorem root_other_w13_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_other_w13_stage0 : buildCMid 65 65 30 266 (nmin (201 + 1) 65) 0 = cML_other_w13_stage0 := by decide +kernel
private theorem rl_other_w13_stage0 : buildRInf 4 1116 200 1 = rIL_other_w13_stage0 := by decide +kernel
private theorem other_w13_stage0_0 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 305 0 0 = (321370, 2194590) := by decide +kernel
private theorem other_w13_stage0_1 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 279 321370 2194590 = (2218590, 20041503) := by decide +kernel
private theorem other_w13_stage0_2 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 253 2218590 20041503 = (6353865, 76250191) := by decide +kernel
private theorem other_w13_stage0_3 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 227 6353865 76250191 = (10441457, 192421029) := by decide +kernel
private theorem other_w13_stage0_4 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 201 10441457 192421029 = (13839068, 368411591) := by decide +kernel
private theorem other_w13_stage0_5 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 175 13839068 368411591 = (16484074, 573499357) := by decide +kernel
private theorem other_w13_stage0_6 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 149 16484074 573499357 = (18374664, 768639107) := by decide +kernel
private theorem other_w13_stage0_7 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 123 18374664 768639107 = (19511683, 914721918) := by decide +kernel
private theorem other_w13_stage0_8 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 97 19511683 914721918 = (19963355, 983786261) := by decide +kernel
private theorem other_w13_stage0_9 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 71 19963355 983786261 = (20016419, 993120622) := by decide +kernel
private theorem other_w13_stage0_10 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 45 20016419 993120622 = (20016419, 993120622) := by decide +kernel
private theorem other_w13_stage0_11 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 26 19 20016419 993120622 = (20016419, 993120622) := by decide +kernel
private theorem other_w13_stage0_12 : pluckerChunk 201 65 65 30 266 4 33 cML_other_w13_stage0 rIL_other_w13_stage0 1116 19 0 20016419 993120622 = (20016419, 993120622) := by decide +kernel
private theorem other_w13_stage0 : pluckerUGFast 201 65 65 30 266 4 = (20016419, 993120622) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage0 root_other_w13_stage0 cm_other_w13_stage0 rl_other_w13_stage0
  rw [show 65 + 266 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage0_11]
  exact other_w13_stage0_12
theorem w13_stage0 : skewCheck 3001 3100 25000 4 ⟨148,201,65,65,30,61,123⟩ = true :=
  skewCheck_of_vals stats_w13_stage0 rank_w13_stage0 other_w13_stage0 ug_w13_stage0 (by decide +kernel)

private theorem stats_w13_stage1 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w13_stage1_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem rank_w13_stage1_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem rank_w13_stage1_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
private theorem rank_w13_stage1 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage1_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage1_1]
  exact rank_w13_stage1_2
private def cML_ug_w13_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w13_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w13_stage1 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_ug_w13_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w13_stage1 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_ug_w13_stage1 := by decide +kernel
private theorem rl_ug_w13_stage1 : buildRInf 40 896 200 1 = rIL_ug_w13_stage1 := by decide +kernel
private theorem ug_w13_stage1_0 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 274 0 0 = (229733, 9840585) := by decide +kernel
private theorem ug_w13_stage1_1 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 248 229733 9840585 = (1542681, 69515349) := by decide +kernel
private theorem ug_w13_stage1_2 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 222 1542681 69515349 = (3849000, 195751450) := by decide +kernel
private theorem ug_w13_stage1_3 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 196 3849000 195751450 = (5620432, 337059240) := by decide +kernel
private theorem ug_w13_stage1_4 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 170 5620432 337059240 = (6786168, 460244822) := by decide +kernel
private theorem ug_w13_stage1_5 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 144 6786168 460244822 = (7347504, 533978946) := by decide +kernel
private theorem ug_w13_stage1_6 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 118 7347504 533978946 = (7430521, 546893397) := by decide +kernel
private theorem ug_w13_stage1_7 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 92 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w13_stage1_8 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 66 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w13_stage1_9 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 40 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w13_stage1_10 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 26 14 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w13_stage1_11 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w13_stage1 rIL_ug_w13_stage1 896 14 0 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w13_stage1 : pluckerUGFast 184 58 58 27 242 40 = (7430521, 546893397) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage1 root_ug_w13_stage1 cm_ug_w13_stage1 rl_ug_w13_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage1_10]
  exact ug_w13_stage1_11
private def cML_other_w13_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w13_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w13_stage1 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_other_w13_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w13_stage1 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_other_w13_stage1 := by decide +kernel
private theorem rl_other_w13_stage1 : buildRInf 8 896 200 1 = rIL_other_w13_stage1 := by decide +kernel
private theorem other_w13_stage1_0 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 274 0 0 = (285061, 3087433) := by decide +kernel
private theorem other_w13_stage1_1 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 248 285061 3087433 = (1950777, 25442421) := by decide +kernel
private theorem other_w13_stage1_2 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 222 1950777 25442421 = (5035222, 88835100) := by decide +kernel
private theorem other_w13_stage1_3 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 196 5035222 88835100 = (7679205, 200134844) := by decide +kernel
private theorem other_w13_stage1_4 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 170 7679205 200134844 = (9720933, 338511680) := by decide +kernel
private theorem other_w13_stage1_5 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 144 9720933 338511680 = (11156965, 472821700) := by decide +kernel
private theorem other_w13_stage1_6 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 118 11156965 472821700 = (11987382, 571579359) := by decide +kernel
private theorem other_w13_stage1_7 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 92 11987382 571579359 = (12264827, 611340743) := by decide +kernel
private theorem other_w13_stage1_8 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 66 12264827 611340743 = (12279611, 613797238) := by decide +kernel
private theorem other_w13_stage1_9 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 40 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w13_stage1_10 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 26 14 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w13_stage1_11 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w13_stage1 rIL_other_w13_stage1 896 14 0 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w13_stage1 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage1 root_other_w13_stage1 cm_other_w13_stage1 rl_other_w13_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage1_10]
  exact other_w13_stage1_11
theorem w13_stage1 : skewCheck 3001 3100 25000 8 ⟨135,184,58,58,27,40,122⟩ = true :=
  skewCheck_of_vals stats_w13_stage1 rank_w13_stage1 other_w13_stage1 ug_w13_stage1 (by decide +kernel)

private theorem stats_w13_stage2 : triStatsFast 181 57 56 25 = (131578, 13717987, 4817656) := by decide +kernel
private theorem rank_w13_stage2_0 : triRankChunk 133 57 56 25 70 112 0 = 480445 := by decide +kernel
private theorem rank_w13_stage2_1 : triRankChunk 133 57 56 25 70 42 480445 = 3838774 := by decide +kernel
private theorem rank_w13_stage2_2 : triRankChunk 133 57 56 25 42 0 3838774 = 5099331 := by decide +kernel
private theorem rank_w13_stage2 : triRankFastB 133 181 57 56 25 = 5099331 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage2_0]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage2_1]
  exact rank_w13_stage2_2
private def cML_ug_w13_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855]
private def rIL_ug_w13_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814]
private theorem cMF_ug_w13_stage2 : cFastB 57 56 25 238 56 57 = 857 := by decide +kernel
private theorem root_ug_w13_stage2 : Nat.sqrt 857 = 29 := by decide +kernel
private theorem cm_ug_w13_stage2 : buildCMid 57 56 25 238 (nmin (181 + 1) 56) 0 = cML_ug_w13_stage2 := by decide +kernel
private theorem rl_ug_w13_stage2 : buildRInf 30 857 200 1 = rIL_ug_w13_stage2 := by decide +kernel
private theorem ug_w13_stage2_0 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 269 0 0 = (241836, 7940400) := by decide +kernel
private theorem ug_w13_stage2_1 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 243 241836 7940400 = (1631952, 57210315) := by decide +kernel
private theorem ug_w13_stage2_2 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 217 1631952 57210315 = (4001441, 164995912) := by decide +kernel
private theorem ug_w13_stage2_3 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 191 4001441 164995912 = (5840486, 295227117) := by decide +kernel
private theorem ug_w13_stage2_4 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 165 5840486 295227117 = (7100199, 417079302) := by decide +kernel
private theorem ug_w13_stage2_5 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 139 7100199 417079302 = (7780619, 500430725) := by decide +kernel
private theorem ug_w13_stage2_6 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 113 7780619 500430725 = (7939349, 523801266) := by decide +kernel
private theorem ug_w13_stage2_7 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 87 7939349 523801266 = (7939525, 523832200) := by decide +kernel
private theorem ug_w13_stage2_8 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 61 7939525 523832200 = (7939525, 523832200) := by decide +kernel
private theorem ug_w13_stage2_9 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 35 7939525 523832200 = (7939525, 523832200) := by decide +kernel
private theorem ug_w13_stage2_10 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 26 9 7939525 523832200 = (7939525, 523832200) := by decide +kernel
private theorem ug_w13_stage2_11 : pluckerChunk 181 57 56 25 238 30 29 cML_ug_w13_stage2 rIL_ug_w13_stage2 857 9 0 7939525 523832200 = (7939525, 523832200) := by decide +kernel
private theorem ug_w13_stage2 : pluckerUGFast 181 57 56 25 238 30 = (7939525, 523832200) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage2 root_ug_w13_stage2 cm_ug_w13_stage2 rl_ug_w13_stage2
  rw [show 57 + 238 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage2_10]
  exact ug_w13_stage2_11
private def cML_other_w13_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855]
private def rIL_other_w13_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem cMF_other_w13_stage2 : cFastB 57 56 25 238 56 57 = 857 := by decide +kernel
private theorem root_other_w13_stage2 : Nat.sqrt 857 = 29 := by decide +kernel
private theorem cm_other_w13_stage2 : buildCMid 57 56 25 238 (nmin (181 + 1) 56) 0 = cML_other_w13_stage2 := by decide +kernel
private theorem rl_other_w13_stage2 : buildRInf 12 857 200 1 = rIL_other_w13_stage2 := by decide +kernel
private theorem other_w13_stage2_0 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 269 0 0 = (272958, 4048386) := by decide +kernel
private theorem other_w13_stage2_1 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 243 272958 4048386 = (1861506, 31730631) := by decide +kernel
private theorem other_w13_stage2_2 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 217 1861506 31730631 = (4657597, 104565076) := by decide +kernel
private theorem other_w13_stage2_3 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 191 4657597 104565076 = (6961093, 219305797) := by decide +kernel
private theorem other_w13_stage2_4 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 165 6961093 219305797 = (8685374, 349814474) := by decide +kernel
private theorem other_w13_stage2_5 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 139 8685374 349814474 = (9830323, 465976403) := by decide +kernel
private theorem other_w13_stage2_6 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 113 9830323 465976403 = (10397725, 537907047) := by decide +kernel
private theorem other_w13_stage2_7 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 87 10397725 537907047 = (10506340, 554270870) := by decide +kernel
private theorem other_w13_stage2_8 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 61 10506340 554270870 = (10506379, 554277811) := by decide +kernel
private theorem other_w13_stage2_9 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 35 10506379 554277811 = (10506379, 554277811) := by decide +kernel
private theorem other_w13_stage2_10 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 26 9 10506379 554277811 = (10506379, 554277811) := by decide +kernel
private theorem other_w13_stage2_11 : pluckerChunk 181 57 56 25 238 12 29 cML_other_w13_stage2 rIL_other_w13_stage2 857 9 0 10506379 554277811 = (10506379, 554277811) := by decide +kernel
private theorem other_w13_stage2 : pluckerUGFast 181 57 56 25 238 12 = (10506379, 554277811) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage2 root_other_w13_stage2 cm_other_w13_stage2 rl_other_w13_stage2
  rw [show 57 + 238 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage2_10]
  exact other_w13_stage2_11
theorem w13_stage2 : skewCheck 3001 3100 25000 12 ⟨133,181,57,56,25,30,123⟩ = true :=
  skewCheck_of_vals stats_w13_stage2 rank_w13_stage2 other_w13_stage2 ug_w13_stage2 (by decide +kernel)

private theorem stats_w13_stage3 : triStatsFast 155 49 49 24 = (85475, 7636200, 2707575) := by decide +kernel
private theorem rank_w13_stage3_0 : triRankChunk 114 49 49 24 70 86 0 = 436106 := by decide +kernel
private theorem rank_w13_stage3_1 : triRankChunk 114 49 49 24 70 16 436106 = 2759476 := by decide +kernel
private theorem rank_w13_stage3_2 : triRankChunk 114 49 49 24 16 0 2759476 = 2843320 := by decide +kernel
private theorem rank_w13_stage3 : triRankFastB 114 155 49 49 24 = 2843320 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 70 + 86 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage3_0]
  rw [show 86 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage3_1]
  exact rank_w13_stage3_2
private def cML_ug_w13_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 374, 397, 419, 440, 460, 479, 497, 514, 530, 545, 559, 572, 584, 595, 605, 614, 622, 629, 635, 640, 644, 647, 649]
private def rIL_ug_w13_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616]
private theorem cMF_ug_w13_stage3 : cFastB 49 49 24 204 49 49 = 650 := by decide +kernel
private theorem root_ug_w13_stage3 : Nat.sqrt 650 = 25 := by decide +kernel
private theorem cm_ug_w13_stage3 : buildCMid 49 49 24 204 (nmin (155 + 1) 49) 0 = cML_ug_w13_stage3 := by decide +kernel
private theorem rl_ug_w13_stage3 : buildRInf 23 650 200 1 = rIL_ug_w13_stage3 := by decide +kernel
private theorem ug_w13_stage3_0 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 227 0 0 = (208985, 5399540) := by decide +kernel
private theorem ug_w13_stage3_1 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 201 208985 5399540 = (1380896, 38932304) := by decide +kernel
private theorem ug_w13_stage3_2 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 175 1380896 38932304 = (2845797, 104132549) := by decide +kernel
private theorem ug_w13_stage3_3 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 149 2845797 104132549 = (3871237, 176303544) := by decide +kernel
private theorem ug_w13_stage3_4 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 123 3871237 176303544 = (4457277, 232591913) := by decide +kernel
private theorem ug_w13_stage3_5 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 97 4457277 232591913 = (4624653, 252756653) := by decide +kernel
private theorem ug_w13_stage3_6 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 71 4624653 252756653 = (4625912, 252940271) := by decide +kernel
private theorem ug_w13_stage3_7 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 45 4625912 252940271 = (4625912, 252940271) := by decide +kernel
private theorem ug_w13_stage3_8 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 26 19 4625912 252940271 = (4625912, 252940271) := by decide +kernel
private theorem ug_w13_stage3_9 : pluckerChunk 155 49 49 24 204 23 25 cML_ug_w13_stage3 rIL_ug_w13_stage3 650 19 0 4625912 252940271 = (4625912, 252940271) := by decide +kernel
private theorem ug_w13_stage3 : pluckerUGFast 155 49 49 24 204 23 = (4625912, 252940271) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage3 root_ug_w13_stage3 cm_ug_w13_stage3 rl_ug_w13_stage3
  rw [show 49 + 204 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage3_8]
  exact ug_w13_stage3_9
private def cML_other_w13_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 374, 397, 419, 440, 460, 479, 497, 514, 530, 545, 559, 572, 584, 595, 605, 614, 622, 629, 635, 640, 644, 647, 649]
private def rIL_other_w13_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636]
private theorem cMF_other_w13_stage3 : cFastB 49 49 24 204 49 49 = 650 := by decide +kernel
private theorem root_other_w13_stage3 : Nat.sqrt 650 = 25 := by decide +kernel
private theorem cm_other_w13_stage3 : buildCMid 49 49 24 204 (nmin (155 + 1) 49) 0 = cML_other_w13_stage3 := by decide +kernel
private theorem rl_other_w13_stage3 : buildRInf 12 650 200 1 = rIL_other_w13_stage3 := by decide +kernel
private theorem other_w13_stage3_0 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 227 0 0 = (228004, 3382448) := by decide +kernel
private theorem other_w13_stage3_1 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 201 228004 3382448 = (1520758, 26084880) := by decide +kernel
private theorem other_w13_stage3_2 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 175 1520758 26084880 = (3197061, 79704430) := by decide +kernel
private theorem other_w13_stage3_3 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 149 3197061 79704430 = (4437989, 151122205) := by decide +kernel
private theorem other_w13_stage3_4 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 123 4437989 151122205 = (5239517, 217862736) := by decide +kernel
private theorem other_w13_stage3_5 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 97 5239517 217862736 = (5603430, 257285080) := by decide +kernel
private theorem other_w13_stage3_6 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 71 5603430 257285080 = (5648024, 263131298) := by decide +kernel
private theorem other_w13_stage3_7 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 45 5648024 263131298 = (5648024, 263131298) := by decide +kernel
private theorem other_w13_stage3_8 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 26 19 5648024 263131298 = (5648024, 263131298) := by decide +kernel
private theorem other_w13_stage3_9 : pluckerChunk 155 49 49 24 204 12 25 cML_other_w13_stage3 rIL_other_w13_stage3 650 19 0 5648024 263131298 = (5648024, 263131298) := by decide +kernel
private theorem other_w13_stage3 : pluckerUGFast 155 49 49 24 204 12 = (5648024, 263131298) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage3 root_other_w13_stage3 cm_other_w13_stage3 rl_other_w13_stage3
  rw [show 49 + 204 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage3_8]
  exact other_w13_stage3_9
theorem w13_stage3 : skewCheck 3001 3100 25000 12 ⟨114,155,49,49,24,23,119⟩ = true :=
  skewCheck_of_vals stats_w13_stage3 rank_w13_stage3 other_w13_stage3 ug_w13_stage3 (by decide +kernel)

private theorem stats_w13_stage4 : triStatsFast 162 51 51 25 = (96525, 9008181, 3183687) := by decide +kernel
private theorem rank_w13_stage4_0 : triRankChunk 119 51 51 25 70 93 0 = 444612 := by decide +kernel
private theorem rank_w13_stage4_1 : triRankChunk 119 51 51 25 70 23 444612 = 3111632 := by decide +kernel
private theorem rank_w13_stage4_2 : triRankChunk 119 51 51 25 23 0 3111632 = 3347382 := by decide +kernel
private theorem rank_w13_stage4 : triRankFastB 119 162 51 51 25 = 3347382 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 70 + 93 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage4_0]
  rw [show 93 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage4_1]
  exact rank_w13_stage4_2
private def cML_ug_w13_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 402, 426, 449, 471, 492, 512, 531, 549, 566, 582, 597, 611, 624, 636, 647, 657, 666, 674, 681, 687, 692, 696, 699, 701]
private def rIL_ug_w13_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem cMF_ug_w13_stage4 : cFastB 51 51 25 213 51 51 = 702 := by decide +kernel
private theorem root_ug_w13_stage4 : Nat.sqrt 702 = 26 := by decide +kernel
private theorem cm_ug_w13_stage4 : buildCMid 51 51 25 213 (nmin (162 + 1) 51) 0 = cML_ug_w13_stage4 := by decide +kernel
private theorem rl_ug_w13_stage4 : buildRInf 19 702 200 1 = rIL_ug_w13_stage4 := by decide +kernel
private theorem ug_w13_stage4_0 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 238 0 0 = (228004, 4978476) := by decide +kernel
private theorem ug_w13_stage4_1 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 212 228004 4978476 = (1529928, 36813363) := by decide +kernel
private theorem ug_w13_stage4_2 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 186 1529928 36813363 = (3332600, 106156492) := by decide +kernel
private theorem ug_w13_stage4_3 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 160 3332600 106156492 = (4661174, 191633013) := by decide +kernel
private theorem ug_w13_stage4_4 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 134 4661174 191633013 = (5515196, 268606130) := by decide +kernel
private theorem ug_w13_stage4_5 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 108 5515196 268606130 = (5896451, 312610711) := by decide +kernel
private theorem ug_w13_stage4_6 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 82 5896451 312610711 = (5936401, 318150856) := by decide +kernel
private theorem ug_w13_stage4_7 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 56 5936401 318150856 = (5936401, 318150856) := by decide +kernel
private theorem ug_w13_stage4_8 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 30 5936401 318150856 = (5936401, 318150856) := by decide +kernel
private theorem ug_w13_stage4_9 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 26 4 5936401 318150856 = (5936401, 318150856) := by decide +kernel
private theorem ug_w13_stage4_10 : pluckerChunk 162 51 51 25 213 19 26 cML_ug_w13_stage4 rIL_ug_w13_stage4 702 4 0 5936401 318150856 = (5936401, 318150856) := by decide +kernel
private theorem ug_w13_stage4 : pluckerUGFast 162 51 51 25 213 19 = (5936401, 318150856) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage4 root_ug_w13_stage4 cm_ug_w13_stage4 rl_ug_w13_stage4
  rw [show 51 + 213 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_0]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_1]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_2]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_3]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_4]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_5]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_6]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_7]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_8]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage4_9]
  exact ug_w13_stage4_10
private def cML_other_w13_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 402, 426, 449, 471, 492, 512, 531, 549, 566, 582, 597, 611, 624, 636, 647, 657, 666, 674, 681, 687, 692, 696, 699, 701]
private def rIL_other_w13_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem cMF_other_w13_stage4 : cFastB 51 51 25 213 51 51 = 702 := by decide +kernel
private theorem root_other_w13_stage4 : Nat.sqrt 702 = 26 := by decide +kernel
private theorem cm_other_w13_stage4 : buildCMid 51 51 25 213 (nmin (162 + 1) 51) 0 = cML_other_w13_stage4 := by decide +kernel
private theorem rl_other_w13_stage4 : buildRInf 16 702 200 1 = rIL_other_w13_stage4 := by decide +kernel
private theorem other_w13_stage4_0 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 238 0 0 = (233191, 4392051) := by decide +kernel
private theorem other_w13_stage4_1 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 212 233191 4392051 = (1568187, 33025857) := by decide +kernel
private theorem other_w13_stage4_2 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 186 1568187 33025857 = (3432800, 98421159) := by decide +kernel
private theorem other_w13_stage4_3 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 160 3432800 98421159 = (4824892, 183102236) := by decide +kernel
private theorem other_w13_stage4_4 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 134 4824892 183102236 = (5742432, 262582845) := by decide +kernel
private theorem other_w13_stage4_5 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 108 5742432 262582845 = (6186045, 312258483) := by decide +kernel
private theorem other_w13_stage4_6 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 82 6186045 312258483 = (6252777, 321289540) := by decide +kernel
private theorem other_w13_stage4_7 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 56 6252777 321289540 = (6252777, 321289540) := by decide +kernel
private theorem other_w13_stage4_8 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 30 6252777 321289540 = (6252777, 321289540) := by decide +kernel
private theorem other_w13_stage4_9 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 26 4 6252777 321289540 = (6252777, 321289540) := by decide +kernel
private theorem other_w13_stage4_10 : pluckerChunk 162 51 51 25 213 16 26 cML_other_w13_stage4 rIL_other_w13_stage4 702 4 0 6252777 321289540 = (6252777, 321289540) := by decide +kernel
private theorem other_w13_stage4 : pluckerUGFast 162 51 51 25 213 16 = (6252777, 321289540) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage4 root_other_w13_stage4 cm_other_w13_stage4 rl_other_w13_stage4
  rw [show 51 + 213 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_0]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_1]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_2]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_3]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_4]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_5]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_6]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_7]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_8]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage4_9]
  exact other_w13_stage4_10
theorem w13_stage4 : skewCheck 3001 3100 25000 16 ⟨119,162,51,51,25,19,119⟩ = true :=
  skewCheck_of_vals stats_w13_stage4 rank_w13_stage4 other_w13_stage4 ug_w13_stage4 (by decide +kernel)

private theorem stats_w13_stage5 : triStatsFast 149 47 47 21 = (75141, 6450939, 2270818) := by decide +kernel
private theorem rank_w13_stage5_0 : triRankChunk 109 47 47 21 70 80 0 = 404575 := by decide +kernel
private theorem rank_w13_stage5_1 : triRankChunk 109 47 47 21 70 10 404575 = 2352174 := by decide +kernel
private theorem rank_w13_stage5_2 : triRankChunk 109 47 47 21 10 0 2352174 = 2374669 := by decide +kernel
private theorem rank_w13_stage5 : triRankFastB 109 149 47 47 21 = 2374669 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage5_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage5_1]
  exact rank_w13_stage5_2
private def cML_ug_w13_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_ug_w13_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584]
private theorem cMF_ug_w13_stage5 : cFastB 47 47 21 196 47 47 = 594 := by decide +kernel
private theorem root_ug_w13_stage5 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_ug_w13_stage5 : buildCMid 47 47 21 196 (nmin (149 + 1) 47) 0 = cML_ug_w13_stage5 := by decide +kernel
private theorem rl_ug_w13_stage5 : buildRInf 16 594 200 1 = rIL_ug_w13_stage5 := by decide +kernel
private theorem ug_w13_stage5_0 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 217 0 0 = (210714, 3969174) := by decide +kernel
private theorem ug_w13_stage5_1 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 191 210714 3969174 = (1370161, 29366851) := by decide +kernel
private theorem ug_w13_stage5_2 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 165 1370161 29366851 = (2718521, 81727885) := by decide +kernel
private theorem ug_w13_stage5_3 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 139 2718521 81727885 = (3665571, 142961850) := by decide +kernel
private theorem ug_w13_stage5_4 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 113 3665571 142961850 = (4211077, 192206955) := by decide +kernel
private theorem ug_w13_stage5_5 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 87 4211077 192206955 = (4372459, 210696545) := by decide +kernel
private theorem ug_w13_stage5_6 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 61 4372459 210696545 = (4374451, 210972850) := by decide +kernel
private theorem ug_w13_stage5_7 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 35 4374451 210972850 = (4374451, 210972850) := by decide +kernel
private theorem ug_w13_stage5_8 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 26 9 4374451 210972850 = (4374451, 210972850) := by decide +kernel
private theorem ug_w13_stage5_9 : pluckerChunk 149 47 47 21 196 16 24 cML_ug_w13_stage5 rIL_ug_w13_stage5 594 9 0 4374451 210972850 = (4374451, 210972850) := by decide +kernel
private theorem ug_w13_stage5 : pluckerUGFast 149 47 47 21 196 16 = (4374451, 210972850) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage5 root_ug_w13_stage5 cm_ug_w13_stage5 rl_ug_w13_stage5
  rw [show 47 + 196 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage5_8]
  exact ug_w13_stage5_9
private def cML_other_w13_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_other_w13_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584]
private theorem cMF_other_w13_stage5 : cFastB 47 47 21 196 47 47 = 594 := by decide +kernel
private theorem root_other_w13_stage5 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_other_w13_stage5 : buildCMid 47 47 21 196 (nmin (149 + 1) 47) 0 = cML_other_w13_stage5 := by decide +kernel
private theorem rl_other_w13_stage5 : buildRInf 16 594 200 1 = rIL_other_w13_stage5 := by decide +kernel
private theorem other_w13_stage5_0 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 217 0 0 = (210714, 3969174) := by decide +kernel
private theorem other_w13_stage5_1 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 191 210714 3969174 = (1370161, 29366851) := by decide +kernel
private theorem other_w13_stage5_2 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 165 1370161 29366851 = (2718521, 81727885) := by decide +kernel
private theorem other_w13_stage5_3 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 139 2718521 81727885 = (3665571, 142961850) := by decide +kernel
private theorem other_w13_stage5_4 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 113 3665571 142961850 = (4211077, 192206955) := by decide +kernel
private theorem other_w13_stage5_5 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 87 4211077 192206955 = (4372459, 210696545) := by decide +kernel
private theorem other_w13_stage5_6 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 61 4372459 210696545 = (4374451, 210972850) := by decide +kernel
private theorem other_w13_stage5_7 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 35 4374451 210972850 = (4374451, 210972850) := by decide +kernel
private theorem other_w13_stage5_8 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 26 9 4374451 210972850 = (4374451, 210972850) := by decide +kernel
private theorem other_w13_stage5_9 : pluckerChunk 149 47 47 21 196 16 24 cML_other_w13_stage5 rIL_other_w13_stage5 594 9 0 4374451 210972850 = (4374451, 210972850) := by decide +kernel
private theorem other_w13_stage5 : pluckerUGFast 149 47 47 21 196 16 = (4374451, 210972850) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage5 root_other_w13_stage5 cm_other_w13_stage5 rl_other_w13_stage5
  rw [show 47 + 196 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage5_8]
  exact other_w13_stage5_9
theorem w13_stage5 : skewCheck 3001 3100 25000 16 ⟨109,149,47,47,21,16,118⟩ = true :=
  skewCheck_of_vals stats_w13_stage5 rank_w13_stage5 other_w13_stage5 ug_w13_stage5 (by decide +kernel)

private theorem stats_w13_stage6 : triStatsFast 158 48 48 18 = (79515, 7203470, 2405305) := by decide +kernel
private theorem rank_w13_stage6_0 : triRankChunk 116 48 48 18 70 89 0 = 373180 := by decide +kernel
private theorem rank_w13_stage6_1 : triRankChunk 116 48 48 18 70 19 373180 = 2569863 := by decide +kernel
private theorem rank_w13_stage6_2 : triRankChunk 116 48 48 18 19 0 2569863 = 2706188 := by decide +kernel
private theorem rank_w13_stage6 : triRankFastB 116 158 48 48 18 = 2706188 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage6_0]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage6_1]
  exact rank_w13_stage6_2
private def cML_ug_w13_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 436, 453, 469, 484, 498, 511, 523, 534, 544, 553, 561, 568, 574, 579, 583, 586, 588]
private def rIL_ug_w13_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585]
private theorem cMF_ug_w13_stage6 : cFastB 48 48 18 206 48 48 = 589 := by decide +kernel
private theorem root_ug_w13_stage6 : Nat.sqrt 589 = 24 := by decide +kernel
private theorem cm_ug_w13_stage6 : buildCMid 48 48 18 206 (nmin (158 + 1) 48) 0 = cML_ug_w13_stage6 := by decide +kernel
private theorem rl_ug_w13_stage6 : buildRInf 14 589 200 1 = rIL_ug_w13_stage6 := by decide +kernel
private theorem ug_w13_stage6_0 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 228 0 0 = (229733, 3867527) := by decide +kernel
private theorem ug_w13_stage6_1 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 202 229733 3867527 = (1490344, 29006111) := by decide +kernel
private theorem ug_w13_stage6_2 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 176 1490344 29006111 = (2999599, 83589049) := by decide +kernel
private theorem ug_w13_stage6_3 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 150 2999599 83589049 = (4111632, 152512137) := by decide +kernel
private theorem ug_w13_stage6_4 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 124 4111632 152512137 = (4825501, 215156537) := by decide +kernel
private theorem ug_w13_stage6_5 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 98 4825501 215156537 = (5142502, 250968910) := by decide +kernel
private theorem ug_w13_stage6_6 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 72 5142502 250968910 = (5174776, 255358304) := by decide +kernel
private theorem ug_w13_stage6_7 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 46 5174776 255358304 = (5174776, 255358304) := by decide +kernel
private theorem ug_w13_stage6_8 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 26 20 5174776 255358304 = (5174776, 255358304) := by decide +kernel
private theorem ug_w13_stage6_9 : pluckerChunk 158 48 48 18 206 14 24 cML_ug_w13_stage6 rIL_ug_w13_stage6 589 20 0 5174776 255358304 = (5174776, 255358304) := by decide +kernel
private theorem ug_w13_stage6 : pluckerUGFast 158 48 48 18 206 14 = (5174776, 255358304) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage6 root_ug_w13_stage6 cm_ug_w13_stage6 rl_ug_w13_stage6
  rw [show 48 + 206 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage6_8]
  exact ug_w13_stage6_9
private def cML_other_w13_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 436, 453, 469, 484, 498, 511, 523, 534, 544, 553, 561, 568, 574, 579, 583, 586, 588]
private def rIL_other_w13_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576]
private theorem cMF_other_w13_stage6 : cFastB 48 48 18 206 48 48 = 589 := by decide +kernel
private theorem root_other_w13_stage6 : Nat.sqrt 589 = 24 := by decide +kernel
private theorem cm_other_w13_stage6 : buildCMid 48 48 18 206 (nmin (158 + 1) 48) 0 = cML_other_w13_stage6 := by decide +kernel
private theorem rl_other_w13_stage6 : buildRInf 18 589 200 1 = rIL_other_w13_stage6 := by decide +kernel
private theorem other_w13_stage6_0 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 228 0 0 = (222817, 4642511) := by decide +kernel
private theorem other_w13_stage6_1 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 202 222817 4642511 = (1440736, 33838059) := by decide +kernel
private theorem other_w13_stage6_2 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 176 1440736 33838059 = (2879750, 92498245) := by decide +kernel
private theorem other_w13_stage6_3 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 150 2879750 92498245 = (3920699, 161879531) := by decide +kernel
private theorem other_w13_stage6_4 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 124 3920699 161879531 = (4563484, 221285761) := by decide +kernel
private theorem other_w13_stage6_5 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 98 4563484 221285761 = (4812201, 250507356) := by decide +kernel
private theorem other_w13_stage6_6 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 72 4812201 250507356 = (4824814, 252284129) := by decide +kernel
private theorem other_w13_stage6_7 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 46 4824814 252284129 = (4824814, 252284129) := by decide +kernel
private theorem other_w13_stage6_8 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 26 20 4824814 252284129 = (4824814, 252284129) := by decide +kernel
private theorem other_w13_stage6_9 : pluckerChunk 158 48 48 18 206 18 24 cML_other_w13_stage6 rIL_other_w13_stage6 589 20 0 4824814 252284129 = (4824814, 252284129) := by decide +kernel
private theorem other_w13_stage6 : pluckerUGFast 158 48 48 18 206 18 = (4824814, 252284129) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage6 root_other_w13_stage6 cm_other_w13_stage6 rl_other_w13_stage6
  rw [show 48 + 206 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage6_8]
  exact other_w13_stage6_9
theorem w13_stage6 : skewCheck 3001 3100 25000 18 ⟨116,158,48,48,18,14,121⟩ = true :=
  skewCheck_of_vals stats_w13_stage6 rank_w13_stage6 other_w13_stage6 ug_w13_stage6 (by decide +kernel)

private theorem stats_w13_stage7 : triStatsFast 144 43 43 15 = (57304, 4720736, 1535496) := by decide +kernel
private theorem rank_w13_stage7_0 : triRankChunk 105 43 43 15 70 75 0 = 314115 := by decide +kernel
private theorem rank_w13_stage7_1 : triRankChunk 105 43 43 15 70 5 314115 = 1753484 := by decide +kernel
private theorem rank_w13_stage7_2 : triRankChunk 105 43 43 15 5 0 1753484 = 1757054 := by decide +kernel
private theorem rank_w13_stage7 : triRankFastB 105 144 43 43 15 = 1757054 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage7_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage7_1]
  exact rank_w13_stage7_2
private def cML_ug_w13_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_ug_w13_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem cMF_ug_w13_stage7 : cFastB 43 43 15 187 43 43 = 464 := by decide +kernel
private theorem root_ug_w13_stage7 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem cm_ug_w13_stage7 : buildCMid 43 43 15 187 (nmin (144 + 1) 43) 0 = cML_ug_w13_stage7 := by decide +kernel
private theorem rl_ug_w13_stage7 : buildRInf 13 464 200 1 = rIL_ug_w13_stage7 := by decide +kernel
private theorem ug_w13_stage7_0 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 204 0 0 = (207256, 3282348) := by decide +kernel
private theorem ug_w13_stage7_1 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 178 207256 3282348 = (1223190, 23795167) := by decide +kernel
private theorem ug_w13_stage7_2 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 152 1223190 23795167 = (2227745, 63822598) := by decide +kernel
private theorem ug_w13_stage7_3 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 126 2227745 63822598 = (2918669, 109193326) := by decide +kernel
private theorem ug_w13_stage7_4 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 100 2918669 109193326 = (3295929, 143599328) := by decide +kernel
private theorem ug_w13_stage7_5 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 74 3295929 143599328 = (3383224, 153623726) := by decide +kernel
private theorem ug_w13_stage7_6 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 48 3383224 153623726 = (3383275, 153630906) := by decide +kernel
private theorem ug_w13_stage7_7 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 26 22 3383275 153630906 = (3383275, 153630906) := by decide +kernel
private theorem ug_w13_stage7_8 : pluckerChunk 144 43 43 15 187 13 21 cML_ug_w13_stage7 rIL_ug_w13_stage7 464 22 0 3383275 153630906 = (3383275, 153630906) := by decide +kernel
private theorem ug_w13_stage7 : pluckerUGFast 144 43 43 15 187 13 = (3383275, 153630906) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage7 root_ug_w13_stage7 cm_ug_w13_stage7 rl_ug_w13_stage7
  rw [show 43 + 187 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage7_7]
  exact ug_w13_stage7_8
private def cML_other_w13_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_other_w13_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem cMF_other_w13_stage7 : cFastB 43 43 15 187 43 43 = 464 := by decide +kernel
private theorem root_other_w13_stage7 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem cm_other_w13_stage7 : buildCMid 43 43 15 187 (nmin (144 + 1) 43) 0 = cML_other_w13_stage7 := by decide +kernel
private theorem rl_other_w13_stage7 : buildRInf 15 464 200 1 = rIL_other_w13_stage7 := by decide +kernel
private theorem other_w13_stage7_0 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 204 0 0 = (203798, 3635260) := by decide +kernel
private theorem other_w13_stage7_1 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 178 203798 3635260 = (1199838, 25802518) := by decide +kernel
private theorem other_w13_stage7_2 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 152 1199838 25802518 = (2176345, 66993870) := by decide +kernel
private theorem other_w13_stage7_3 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 126 2176345 66993870 = (2839189, 112070798) := by decide +kernel
private theorem other_w13_stage7_4 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 100 2839189 112070798 = (3188369, 144722720) := by decide +kernel
private theorem other_w13_stage7_5 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 74 3188369 144722720 = (3256385, 152668261) := by decide +kernel
private theorem other_w13_stage7_6 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 48 3256385 152668261 = (3256385, 152668261) := by decide +kernel
private theorem other_w13_stage7_7 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 26 22 3256385 152668261 = (3256385, 152668261) := by decide +kernel
private theorem other_w13_stage7_8 : pluckerChunk 144 43 43 15 187 15 21 cML_other_w13_stage7 rIL_other_w13_stage7 464 22 0 3256385 152668261 = (3256385, 152668261) := by decide +kernel
private theorem other_w13_stage7 : pluckerUGFast 144 43 43 15 187 15 = (3256385, 152668261) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage7 root_other_w13_stage7 cm_other_w13_stage7 rl_other_w13_stage7
  rw [show 43 + 187 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage7_7]
  exact other_w13_stage7_8
theorem w13_stage7 : skewCheck 3001 3100 25000 15 ⟨105,144,43,43,15,13,123⟩ = true :=
  skewCheck_of_vals stats_w13_stage7 rank_w13_stage7 other_w13_stage7 ug_w13_stage7 (by decide +kernel)

private theorem stats_w13_stage8 : triStatsFast 128 38 38 13 = (40040, 2929745, 944580) := by decide +kernel
private theorem rank_w13_stage8_0 : triRankChunk 94 38 38 13 70 59 0 = 290731 := by decide +kernel
private theorem rank_w13_stage8_1 : triRankChunk 94 38 38 13 59 0 290731 = 1112010 := by decide +kernel
private theorem rank_w13_stage8 : triRankFastB 94 128 38 38 13 = 1112010 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage8_0]
  exact rank_w13_stage8_1
private def cML_ug_w13_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_ug_w13_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354]
private theorem cMF_ug_w13_stage8 : cFastB 38 38 13 166 38 38 = 364 := by decide +kernel
private theorem root_ug_w13_stage8 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_ug_w13_stage8 : buildCMid 38 38 13 166 (nmin (128 + 1) 38) 0 = cML_ug_w13_stage8 := by decide +kernel
private theorem rl_ug_w13_stage8 : buildRInf 11 364 200 1 = rIL_ug_w13_stage8 := by decide +kernel
private theorem ug_w13_stage8_0 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 26 178 0 0 = (183050, 2533460) := by decide +kernel
private theorem ug_w13_stage8_1 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 26 152 183050 2533460 = (946267, 17713949) := by decide +kernel
private theorem ug_w13_stage8_2 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 26 126 946267 17713949 = (1584099, 44534717) := by decide +kernel
private theorem ug_w13_stage8_3 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 26 100 1584099 44534717 = (1975867, 71058045) := by decide +kernel
private theorem ug_w13_stage8_4 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 26 74 1975867 71058045 = (2123356, 84665556) := by decide +kernel
private theorem ug_w13_stage8_5 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 26 48 2123356 84665556 = (2128876, 85297511) := by decide +kernel
private theorem ug_w13_stage8_6 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 26 22 2128876 85297511 = (2128876, 85297511) := by decide +kernel
private theorem ug_w13_stage8_7 : pluckerChunk 128 38 38 13 166 11 19 cML_ug_w13_stage8 rIL_ug_w13_stage8 364 22 0 2128876 85297511 = (2128876, 85297511) := by decide +kernel
private theorem ug_w13_stage8 : pluckerUGFast 128 38 38 13 166 11 = (2128876, 85297511) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage8 root_ug_w13_stage8 cm_ug_w13_stage8 rl_ug_w13_stage8
  rw [show 38 + 166 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage8_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage8_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage8_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage8_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage8_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage8_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage8_6]
  exact ug_w13_stage8_7
private def cML_other_w13_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_other_w13_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem cMF_other_w13_stage8 : cFastB 38 38 13 166 38 38 = 364 := by decide +kernel
private theorem root_other_w13_stage8 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_other_w13_stage8 : buildCMid 38 38 13 166 (nmin (128 + 1) 38) 0 = cML_other_w13_stage8 := by decide +kernel
private theorem rl_other_w13_stage8 : buildRInf 13 364 200 1 = rIL_other_w13_stage8 := by decide +kernel
private theorem other_w13_stage8_0 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 26 178 0 0 = (179592, 2844876) := by decide +kernel
private theorem other_w13_stage8_1 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 26 152 179592 2844876 = (924845, 19257813) := by decide +kernel
private theorem other_w13_stage8_2 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 26 126 924845 19257813 = (1540343, 46595591) := by decide +kernel
private theorem other_w13_stage8_3 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 26 100 1540343 46595591 = (1909777, 72474561) := by decide +kernel
private theorem other_w13_stage8_4 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 26 74 1909777 72474561 = (2036311, 84419091) := by decide +kernel
private theorem other_w13_stage8_5 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 26 48 2036311 84419091 = (2038763, 84706475) := by decide +kernel
private theorem other_w13_stage8_6 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 26 22 2038763 84706475 = (2038763, 84706475) := by decide +kernel
private theorem other_w13_stage8_7 : pluckerChunk 128 38 38 13 166 13 19 cML_other_w13_stage8 rIL_other_w13_stage8 364 22 0 2038763 84706475 = (2038763, 84706475) := by decide +kernel
private theorem other_w13_stage8 : pluckerUGFast 128 38 38 13 166 13 = (2038763, 84706475) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage8 root_other_w13_stage8 cm_other_w13_stage8 rl_other_w13_stage8
  rw [show 38 + 166 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage8_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage8_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage8_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage8_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage8_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage8_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage8_6]
  exact other_w13_stage8_7
theorem w13_stage8 : skewCheck 3001 3100 25000 13 ⟨94,128,38,38,13,11,122⟩ = true :=
  skewCheck_of_vals stats_w13_stage8 rank_w13_stage8 other_w13_stage8 ug_w13_stage8 (by decide +kernel)

private theorem stats_w13_stage9 : triStatsFast 123 36 36 15 = (37312, 2619672, 857728) := by decide +kernel
private theorem rank_w13_stage9_0 : triRankChunk 90 36 36 15 70 54 0 = 287244 := by decide +kernel
private theorem rank_w13_stage9_1 : triRankChunk 90 36 36 15 54 0 287244 = 988692 := by decide +kernel
private theorem rank_w13_stage9 : triRankFastB 90 123 36 36 15 = 988692 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, rank_w13_stage9_0]
  exact rank_w13_stage9_1
private def cML_ug_w13_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_ug_w13_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem cMF_ug_w13_stage9 : cFastB 36 36 15 159 36 36 = 352 := by decide +kernel
private theorem root_ug_w13_stage9 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_ug_w13_stage9 : buildCMid 36 36 15 159 (nmin (123 + 1) 36) 0 = cML_ug_w13_stage9 := by decide +kernel
private theorem rl_ug_w13_stage9 : buildRInf 10 352 200 1 = rIL_ug_w13_stage9 := by decide +kernel
private theorem ug_w13_stage9_0 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 26 169 0 0 = (176134, 2261790) := by decide +kernel
private theorem ug_w13_stage9_1 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 26 143 176134 2261790 = (899494, 16177288) := by decide +kernel
private theorem ug_w13_stage9_2 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 26 117 899494 16177288 = (1479216, 40510168) := by decide +kernel
private theorem ug_w13_stage9_3 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 26 91 1479216 40510168 = (1820986, 63578928) := by decide +kernel
private theorem ug_w13_stage9_4 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 26 65 1820986 63578928 = (1929954, 73532213) := by decide +kernel
private theorem ug_w13_stage9_5 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 26 39 1929954 73532213 = (1931470, 73704484) := by decide +kernel
private theorem ug_w13_stage9_6 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 26 13 1931470 73704484 = (1931470, 73704484) := by decide +kernel
private theorem ug_w13_stage9_7 : pluckerChunk 123 36 36 15 159 10 18 cML_ug_w13_stage9 rIL_ug_w13_stage9 352 13 0 1931470 73704484 = (1931470, 73704484) := by decide +kernel
private theorem ug_w13_stage9 : pluckerUGFast 123 36 36 15 159 10 = (1931470, 73704484) := by
  apply pluckerUGFast_of_chunk cMF_ug_w13_stage9 root_ug_w13_stage9 cm_ug_w13_stage9 rl_ug_w13_stage9
  rw [show 36 + 159 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage9_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage9_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage9_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage9_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage9_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage9_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w13_stage9_6]
  exact ug_w13_stage9_7
private def cML_other_w13_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_other_w13_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem cMF_other_w13_stage9 : cFastB 36 36 15 159 36 36 = 352 := by decide +kernel
private theorem root_other_w13_stage9 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_other_w13_stage9 : buildCMid 36 36 15 159 (nmin (123 + 1) 36) 0 = cML_other_w13_stage9 := by decide +kernel
private theorem rl_other_w13_stage9 : buildRInf 15 352 200 1 = rIL_other_w13_stage9 := by decide +kernel
private theorem other_w13_stage9_0 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 26 169 0 0 = (167489, 2988460) := by decide +kernel
private theorem other_w13_stage9_1 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 26 143 167489 2988460 = (846276, 19677353) := by decide +kernel
private theorem other_w13_stage9_2 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 26 117 846276 19677353 = (1373114, 44833861) := by decide +kernel
private theorem other_w13_stage9_3 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 26 91 1373114 44833861 = (1662000, 65976281) := by decide +kernel
private theorem other_w13_stage9_4 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 26 65 1662000 65976281 = (1727505, 72271179) := by decide +kernel
private theorem other_w13_stage9_5 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 26 39 1727505 72271179 = (1727505, 72271179) := by decide +kernel
private theorem other_w13_stage9_6 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 26 13 1727505 72271179 = (1727505, 72271179) := by decide +kernel
private theorem other_w13_stage9_7 : pluckerChunk 123 36 36 15 159 15 18 cML_other_w13_stage9 rIL_other_w13_stage9 352 13 0 1727505 72271179 = (1727505, 72271179) := by decide +kernel
private theorem other_w13_stage9 : pluckerUGFast 123 36 36 15 159 15 = (1727505, 72271179) := by
  apply pluckerUGFast_of_chunk cMF_other_w13_stage9 root_other_w13_stage9 cm_other_w13_stage9 rl_other_w13_stage9
  rw [show 36 + 159 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage9_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage9_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage9_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage9_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage9_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage9_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w13_stage9_6]
  exact other_w13_stage9_7
theorem w13_stage9 : skewCheck 3001 3100 25000 15 ⟨90,123,36,36,15,10,120⟩ = true :=
  skewCheck_of_vals stats_w13_stage9 rank_w13_stage9 other_w13_stage9 ug_w13_stage9 (by decide +kernel)

theorem w13_window_dimensions : windowCheck win704013 = true :=
  windowCheck_of_rows (W := win704013) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r7 r9 r10 r10

#print axioms w13_window_dimensions

end Koala7000.MiddleBanks
