import ProximityPrize.SubmissionLower.FractionalDimensions7040W13
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704014 : WindowCert :=
  { lo := 3101, hi := 3200
    ones := ![
    ⟨193,263,85,85,40,2,151844⟩,
    ⟨193,263,85,85,40,2,151844⟩,
    ⟨193,263,85,85,40,2,151844⟩,
    ⟨193,263,85,85,40,2,151844⟩,
    ⟨193,263,85,85,40,2,151844⟩,
    ⟨193,263,85,85,40,2,151844⟩,
    ⟨289,393,127,127,61,7,31365⟩,
    ⟨302,410,134,134,64,8,178547⟩,
    ⟨329,448,144,144,67,9,23100⟩,
    ⟨318,432,142,142,67,3,1594⟩]
    h0 := ⟨54,74,24,24,10,1,63⟩
    h1 := ⟨54,74,24,24,10,1,63⟩
    mI := 0
    skI := ⟨64,202,65,65,30,167,1⟩
    mT := 0
    skT := ⟨64,202,69,69,32,194,1⟩
    mU := 0
    skU := ⟨64,202,69,69,32,194,1⟩
  }

private theorem stats_r0 : triStatsFast 263 85 85 40 = (417749, 63512936, 22970045) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 193 85 85 40 70 194 0 = 725876 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 193 85 85 40 70 124 725876 = 6038045 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 193 85 85 40 70 54 6038045 = 19117946 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 193 85 85 40 54 0 19117946 = 23283961 := by decide +kernel
private theorem rank_r0 : triRankFastB 193 263 85 85 40 = 23283961 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 70 + 194 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 194 = 70 + 124 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 124 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1106, 1145, 1183, 1220, 1256, 1291, 1325, 1358, 1390, 1421, 1451, 1480, 1508, 1535, 1561, 1586, 1610, 1633, 1655, 1676, 1696, 1715, 1733, 1750, 1766, 1781, 1795, 1808, 1820, 1831, 1841, 1850, 1858, 1865, 1871, 1876, 1880, 1883, 1885]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883]
private theorem cMF_ug_r0 : cFastB 85 85 40 348 85 85 = 1886 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1886 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 85 85 40 348 (nmin (263 + 1) 85) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 2 1886 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 407 0 0 = (432026, 2084522) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 381 432026 2084522 = (3034782, 21292899) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 355 3034782 21292899 = (9462609, 87452490) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 329 9462609 87452490 = (19370536, 239980550) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 303 19370536 239980550 = (28786851, 517107942) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 277 28786851 517107942 = (37153729, 938725206) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 251 37153729 938725206 = (44278642, 1476617711) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 225 44278642 1476617711 = (50128824, 2069445518) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 199 50128824 2069445518 = (54704070, 2650936129) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 173 54704070 2650936129 = (58004380, 3154792872) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 147 58004380 3154792872 = (60043542, 3517373803) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 121 60043542 3517373803 = (60972717, 3705577919) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 95 60972717 3705577919 = (61169784, 3750371896) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 69 61169784 3750371896 = (61170685, 3750601290) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 43 61170685 3750601290 = (61170685, 3750601290) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 26 17 61170685 3750601290 = (61170685, 3750601290) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 263 85 85 40 348 2 43 cML_ug_r0 rIL_ug_r0 1886 17 0 61170685 3750601290 = (61170685, 3750601290) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 263 85 85 40 348 2 = (61170685, 3750601290) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 85 + 348 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 3101 3200 1 ⟨193,263,85,85,40,2,151844⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 393 127 127 61 = (1372897, 311921783, 113043918) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 289 127 127 61 70 324 0 = 1089440 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 289 127 127 61 70 254 1089440 = 8759725 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 289 127 127 61 70 184 8759725 = 30305299 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 289 127 127 61 70 114 30305299 = 71085815 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 289 127 127 61 70 44 71085815 = 110821300 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 289 127 127 61 44 0 110821300 = 114718765 := by decide +kernel
private theorem rank_r6 : triRankFastB 289 393 127 127 61 = 114718765 := by
  apply triRankFastB_of_chunk
  rw [show 393 + 1 = 70 + 324 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 324 = 70 + 254 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 254 = 70 + 184 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 184 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2324, 2384, 2443, 2501, 2558, 2614, 2669, 2723, 2776, 2828, 2879, 2929, 2978, 3026, 3073, 3119, 3164, 3208, 3251, 3293, 3334, 3374, 3413, 3451, 3488, 3524, 3559, 3593, 3626, 3658, 3689, 3719, 3748, 3776, 3803, 3829, 3854, 3878, 3901, 3923, 3944, 3964, 3983, 4001, 4018, 4034, 4049, 4063, 4076, 4088, 4099, 4109, 4118, 4126, 4133, 4139, 4144, 4148, 4151, 4153]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141]
private theorem cMF_ug_r6 : cFastB 127 127 61 520 127 127 = 4154 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 4154 = 64 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 127 127 61 520 (nmin (393 + 1) 127) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 7 4154 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 621 0 0 = (648151, 6365652) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 595 648151 6365652 = (4628907, 55547934) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 569 4628907 55547934 = (14695109, 208714410) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 543 14695109 208714410 = (33180703, 545028256) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 517 33180703 545028256 = (61934428, 1157522248) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 491 61934428 1157522248 = (94412110, 2138488040) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 465 94412110 2138488040 = (125087923, 3566084738) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 439 125087923 3566084738 = (153458473, 5481822662) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 413 153458473 5481822662 = (179180254, 7843583349) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 387 179180254 7843583349 = (202110174, 10539454748) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 361 202110174 10539454748 = (222231990, 13426592911) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 335 222231990 13426592911 = (239545702, 16358976430) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 309 239545702 16358976430 = (254051310, 19190583897) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 283 254051310 19190583897 = (265748814, 21775393904) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 257 265748814 21775393904 = (274638230, 23967389219) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 231 274638230 23967389219 = (280759509, 25631981286) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 205 280759509 25631981286 = (284377058, 26707125307) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 179 284377058 26707125307 = (286000576, 27231681753) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 153 286000576 27231681753 = (286368255, 27360529614) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 127 286368255 27360529614 = (286372213, 27362033575) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 101 286372213 27362033575 = (286372213, 27362033575) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 75 286372213 27362033575 = (286372213, 27362033575) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 49 286372213 27362033575 = (286372213, 27362033575) := by decide +kernel
private theorem ug_r6_23 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 26 23 286372213 27362033575 = (286372213, 27362033575) := by decide +kernel
private theorem ug_r6_24 : pluckerChunk 393 127 127 61 520 7 64 cML_ug_r6 rIL_ug_r6 4154 23 0 286372213 27362033575 = (286372213, 27362033575) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 393 127 127 61 520 7 = (286372213, 27362033575) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 127 + 520 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_22]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_23]
  exact ug_r6_24
private theorem r6 : rowCheck 3101 3200 1 ⟨289,393,127,127,61,7,31365⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 410 134 134 64 = (1587560, 376851670, 137864220) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 302 134 134 64 70 341 0 = 1234229 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 302 134 134 64 70 271 1234229 = 9540425 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 302 134 134 64 70 201 9540425 = 32631741 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 302 134 134 64 70 131 32631741 = 76745930 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 302 134 134 64 70 61 76745930 = 128429058 := by decide +kernel
private theorem rank_r7_5 : triRankChunk 302 134 134 64 61 0 128429058 = 138634785 := by decide +kernel
private theorem rank_r7 : triRankFastB 302 410 134 134 64 = 138634785 := by
  apply triRankFastB_of_chunk
  rw [show 410 + 1 = 70 + 341 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 341 = 70 + 271 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 271 = 70 + 201 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 201 = 70 + 131 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  rw [show 131 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, rank_r7_4]
  exact rank_r7_5
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2599, 2662, 2724, 2785, 2845, 2904, 2962, 3019, 3075, 3130, 3184, 3237, 3289, 3340, 3390, 3439, 3487, 3534, 3580, 3625, 3669, 3712, 3754, 3795, 3835, 3874, 3912, 3949, 3985, 4020, 4054, 4087, 4119, 4150, 4180, 4209, 4237, 4264, 4290, 4315, 4339, 4362, 4384, 4405, 4425, 4444, 4462, 4479, 4495, 4510, 4524, 4537, 4549, 4560, 4570, 4579, 4587, 4594, 4600, 4605, 4609, 4612, 4614]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584]
private theorem cMF_ug_r7 : cFastB 134 134 64 544 134 134 = 4615 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 4615 = 67 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 134 134 64 544 (nmin (410 + 1) 134) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 8 4615 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 652 0 0 = (675815, 7312955) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 626 675815 7312955 = (4832955, 62823273) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 600 4832955 62823273 = (15364869, 233544735) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 574 15364869 233544735 = (34746111, 605286447) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 548 34746111 605286447 = (65032341, 1278581963) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 522 65032341 1278581963 = (102753677, 2358074066) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 496 102753677 2358074066 = (138820410, 3931638788) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 470 138820410 3931638788 = (172486305, 6061561494) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 444 172486305 6061561494 = (203318820, 8731622416) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 418 203318820 8731622416 = (231089502, 11841288056) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 392 231089502 11841288056 = (255741363, 15240607161) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 366 255741363 15240607161 = (277273484, 18767519238) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 340 277273484 18767519238 = (295685865, 22259797807) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 314 295685865 22259797807 = (310978506, 25555216388) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 288 310978506 25555216388 = (323151407, 28491548501) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 262 323151407 28491548501 = (332206934, 30907234052) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 236 332206934 30907234052 = (338257069, 32674372161) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 210 338257069 32674372161 = (341682465, 33762004150) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 184 341682465 33762004150 = (343098282, 34248974109) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 158 343098282 34248974109 = (343348168, 34341856449) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 132 343348168 34341856449 = (343348329, 34341921629) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 106 343348329 34341921629 = (343348329, 34341921629) := by decide +kernel
private theorem ug_r7_22 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 80 343348329 34341921629 = (343348329, 34341921629) := by decide +kernel
private theorem ug_r7_23 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 54 343348329 34341921629 = (343348329, 34341921629) := by decide +kernel
private theorem ug_r7_24 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 28 343348329 34341921629 = (343348329, 34341921629) := by decide +kernel
private theorem ug_r7_25 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 26 2 343348329 34341921629 = (343348329, 34341921629) := by decide +kernel
private theorem ug_r7_26 : pluckerChunk 410 134 134 64 544 8 67 cML_ug_r7 rIL_ug_r7 4615 2 0 343348329 34341921629 = (343348329, 34341921629) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 410 134 134 64 544 8 = (343348329, 34341921629) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 134 + 544 = 26 + 652 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 652 = 26 + 626 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 626 = 26 + 600 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 600 = 26 + 574 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 574 = 26 + 548 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 548 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_21]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_22]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_23]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_24]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_25]
  exact ug_r7_26
private theorem r7 : rowCheck 3101 3200 1 ⟨302,410,134,134,64,8,178547⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 448 144 144 67 = (1999608, 517532054, 186474054) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 329 144 144 67 70 379 0 = 1189949 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 329 144 144 67 70 309 1189949 = 9552993 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 329 144 144 67 70 239 9552993 = 33351035 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 329 144 144 67 70 169 33351035 = 80078174 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 329 144 144 67 70 99 80078174 = 149112329 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 329 144 144 67 70 29 149112329 = 188587732 := by decide +kernel
private theorem rank_r8_6 : triRankChunk 329 144 144 67 29 0 188587732 = 189972192 := by decide +kernel
private theorem rank_r8 : triRankFastB 329 448 144 144 67 = 189972192 := by
  apply triRankFastB_of_chunk
  rw [show 448 + 1 = 70 + 379 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 379 = 70 + 309 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 309 = 70 + 239 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 239 = 70 + 169 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 169 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_r8_5]
  exact rank_r8_6
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3026, 3093, 3159, 3224, 3288, 3351, 3413, 3474, 3534, 3593, 3651, 3708, 3764, 3819, 3873, 3926, 3978, 4029, 4079, 4128, 4176, 4223, 4269, 4314, 4358, 4401, 4443, 4484, 4524, 4563, 4601, 4638, 4674, 4709, 4743, 4776, 4808, 4839, 4869, 4898, 4926, 4953, 4979, 5004, 5028, 5051, 5073, 5094, 5114, 5133, 5151, 5168, 5184, 5199, 5213, 5226, 5238, 5249, 5259, 5268, 5276, 5283, 5289, 5294, 5298, 5301, 5303]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267]
private theorem cMF_ug_r8 : cFastB 144 144 67 592 144 144 = 5304 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 5304 = 72 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 144 144 67 592 (nmin (448 + 1) 144) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 9 5304 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 710 0 0 = (739788, 8744532) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 684 739788 8744532 = (5304816, 74247963) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 658 5304816 74247963 = (16913689, 273896111) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 632 16913689 273896111 = (38366117, 706269255) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 606 38366117 706269255 = (72042916, 1487071222) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 580 72042916 1487071222 = (118097772, 2742977154) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 554 118097772 2742977154 = (164688243, 4585804452) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 528 164688243 4585804452 = (208795178, 7109341897) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 502 208795178 7109341897 = (249872744, 10348654219) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 476 249872744 10348654219 = (287557147, 14239686983) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 450 287557147 14239686983 = (321679646, 18641321213) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 424 321679646 18641321213 = (352216646, 23372366597) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 398 352216646 23372366597 = (379168142, 28246377869) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 372 379168142 28246377869 = (402534134, 33076908821) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 346 402534134 33076908821 = (422314622, 37677513245) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 320 422314622 37677513245 = (438509606, 41861744933) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 294 438509606 41861744933 = (451119091, 45443159172) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 268 451119091 45443159172 = (460181282, 48247669177) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 242 460181282 48247669177 = (465975083, 50187742855) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 216 465975083 50187742855 = (469036492, 51292029857) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 190 469036492 51292029857 = (470130065, 51716434783) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 164 470130065 51716434783 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 138 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_23 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 112 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_24 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 86 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_25 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 60 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_26 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 34 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_27 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 8 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_28 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 8 0 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 448 144 144 67 592 9 = (470247732, 51765418861) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 144 + 592 = 26 + 710 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 710 = 26 + 684 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 684 = 26 + 658 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 658 = 26 + 632 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 632 = 26 + 606 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 606 = 26 + 580 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 580 = 26 + 554 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 554 = 26 + 528 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 528 = 26 + 502 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 502 = 26 + 476 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 476 = 26 + 450 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 450 = 26 + 424 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 424 = 26 + 398 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 398 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_22]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_23]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_24]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_25]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_26]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_27]
  exact ug_r8_28
private theorem r8 : rowCheck 3101 3200 1 ⟨329,448,144,144,67,9,23100⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 432 142 142 67 = (1870816, 468271188, 172055572) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 318 142 142 67 70 363 0 = 1339593 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 318 142 142 67 70 293 1339593 = 10160923 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 318 142 142 67 70 223 10160923 = 34635696 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 318 142 142 67 70 153 34635696 = 81922012 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 318 142 142 67 70 83 81922012 = 146519097 := by decide +kernel
private theorem rank_r9_5 : triRankChunk 318 142 142 67 70 13 146519097 = 171530197 := by decide +kernel
private theorem rank_r9_6 : triRankChunk 318 142 142 67 13 0 171530197 = 171670792 := by decide +kernel
private theorem rank_r9 : triRankFastB 318 432 142 142 67 = 171670792 := by
  apply triRankFastB_of_chunk
  rw [show 432 + 1 = 70 + 363 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 363 = 70 + 293 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 293 = 70 + 223 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 223 = 70 + 153 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  rw [show 153 = 70 + 83 by decide, triRankChunk_add, Nat.zero_add, rank_r9_4]
  rw [show 83 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, rank_r9_5]
  exact rank_r9_6
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2957, 3023, 3088, 3152, 3215, 3277, 3338, 3398, 3457, 3515, 3572, 3628, 3683, 3737, 3790, 3842, 3893, 3943, 3992, 4040, 4087, 4133, 4178, 4222, 4265, 4307, 4348, 4388, 4427, 4465, 4502, 4538, 4573, 4607, 4640, 4672, 4703, 4733, 4762, 4790, 4817, 4843, 4868, 4892, 4915, 4937, 4958, 4978, 4997, 5015, 5032, 5048, 5063, 5077, 5090, 5102, 5113, 5123, 5132, 5140, 5147, 5153, 5158, 5162, 5165, 5167]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812, 4882, 4952, 5023, 5094, 5166]
private theorem cMF_ug_r9 : cFastB 142 142 67 574 142 142 = 5168 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 5168 = 71 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 142 142 67 574 (nmin (432 + 1) 142) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 3 5168 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 690 0 0 = (722498, 4205284) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 664 722498 4205284 = (5177286, 41402697) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 638 5177286 41402697 = (16495089, 168172467) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 612 16495089 168172467 = (37387737, 464041023) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 586 37387737 464041023 = (70148166, 1027410086) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 560 70148166 1027410086 = (114378056, 1969818242) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 534 114378056 1969818242 = (158755828, 3397930351) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 508 158755828 3397930351 = (201013608, 5409524243) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 482 201013608 5409524243 = (240574017, 8070964871) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 456 240574017 8070964871 = (276963929, 11366878344) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 430 276963929 11366878344 = (309927249, 15187990568) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 404 309927249 15187990568 = (339398873, 19367430586) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 378 339398873 19367430586 = (365376929, 23723890668) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 352 365376929 23723890668 = (387861417, 28075705278) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 326 387861417 28075705278 = (406852337, 32241208880) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 300 406852337 32241208880 = (422349689, 36038735938) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 274 422349689 36038735938 = (434354928, 39287037046) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 248 434354928 39287037046 = (442942234, 41827614723) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 222 442942234 41827614723 = (448400336, 43580065594) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 196 448400336 43580065594 = (451247726, 44567574393) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 170 451247726 44567574393 = (452231384, 44935578817) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 144 452231384 44935578817 = (452324264, 44972932668) := by decide +kernel
private theorem ug_r9_22 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 118 452324264 44972932668 = (452324264, 44972932668) := by decide +kernel
private theorem ug_r9_23 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 92 452324264 44972932668 = (452324264, 44972932668) := by decide +kernel
private theorem ug_r9_24 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 66 452324264 44972932668 = (452324264, 44972932668) := by decide +kernel
private theorem ug_r9_25 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 40 452324264 44972932668 = (452324264, 44972932668) := by decide +kernel
private theorem ug_r9_26 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 26 14 452324264 44972932668 = (452324264, 44972932668) := by decide +kernel
private theorem ug_r9_27 : pluckerChunk 432 142 142 67 574 3 71 cML_ug_r9 rIL_ug_r9 5168 14 0 452324264 44972932668 = (452324264, 44972932668) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 432 142 142 67 574 3 = (452324264, 44972932668) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 142 + 574 = 26 + 690 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 690 = 26 + 664 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 664 = 26 + 638 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 638 = 26 + 612 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 612 = 26 + 586 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 586 = 26 + 560 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 560 = 26 + 534 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 534 = 26 + 508 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 508 = 26 + 482 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 482 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_21]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_22]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_23]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_24]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_25]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_26]
  exact ug_r9_27
private theorem r9 : rowCheck 3101 3200 1 ⟨318,432,142,142,67,3,1594⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 74 24 24 10 = (10395, 444620, 158125) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 54 24 24 10 70 5 0 = 161115 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 54 24 24 10 5 0 161115 = 162900 := by decide +kernel
private theorem rank_r10 : triRankFastB 54 74 24 24 10 = 162900 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_ug_r10 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem cMF_ug_r10 : cFastB 24 24 10 98 24 24 = 165 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 24 24 10 98 (nmin (74 + 1) 24) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 1 165 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 74 24 24 10 98 1 12 cML_ug_r10 rIL_ug_r10 165 26 96 0 0 = (105551, 412584) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 74 24 24 10 98 1 12 cML_ug_r10 rIL_ug_r10 165 26 70 105551 412584 = (310538, 3345816) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 74 24 24 10 98 1 12 cML_ug_r10 rIL_ug_r10 165 26 44 310538 3345816 = (407383, 7009561) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 74 24 24 10 98 1 12 cML_ug_r10 rIL_ug_r10 165 26 18 407383 7009561 = (417667, 7605369) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 74 24 24 10 98 1 12 cML_ug_r10 rIL_ug_r10 165 18 0 417667 7605369 = (417667, 7605369) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 74 24 24 10 98 1 = (417667, 7605369) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 24 + 98 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  exact ug_r10_4
private theorem r10 : rowCheck 3101 3200 2 ⟨54,74,24,24,10,1,63⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w14_stage0 : triStatsFast 202 65 65 30 = (190278, 22205238, 7982810) := by decide +kernel
private theorem rank_w14_stage0_0 : triRankChunk 149 65 65 30 70 133 0 = 583851 := by decide +kernel
private theorem rank_w14_stage0_1 : triRankChunk 149 65 65 30 70 63 583851 = 4695278 := by decide +kernel
private theorem rank_w14_stage0_2 : triRankChunk 149 65 65 30 63 0 4695278 = 8263845 := by decide +kernel
private theorem rank_w14_stage0 : triRankFastB 149 202 65 65 30 = 8263845 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 70 + 133 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage0_0]
  rw [show 133 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage0_1]
  exact rank_w14_stage0_2
private def cML_ug_w14_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_ug_w14_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w14_stage0 : cFastB 65 65 30 267 65 65 = 1116 := by decide +kernel
private theorem root_ug_w14_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_ug_w14_stage0 : buildCMid 65 65 30 267 (nmin (202 + 1) 65) 0 = cML_ug_w14_stage0 := by decide +kernel
private theorem rl_ug_w14_stage0 : buildRInf 60 1116 200 1 = rIL_ug_w14_stage0 := by decide +kernel
private theorem ug_w14_stage0_0 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 306 0 0 = (226275, 14218035) := by decide +kernel
private theorem ug_w14_stage0_1 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 280 226275 14218035 = (1517175, 98711853) := by decide +kernel
private theorem ug_w14_stage0_2 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 254 1517175 98711853 = (4164117, 287456065) := by decide +kernel
private theorem ug_w14_stage0_3 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 228 4164117 287456065 = (6390055, 496106611) := by decide +kernel
private theorem ug_w14_stage0_4 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 202 6390055 496106611 = (7861577, 672263189) := by decide +kernel
private theorem ug_w14_stage0_5 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 176 7861577 672263189 = (8581084, 777034605) := by decide +kernel
private theorem ug_w14_stage0_6 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 150 8581084 777034605 = (8701348, 797551030) := by decide +kernel
private theorem ug_w14_stage0_7 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 124 8701348 797551030 = (8701348, 797551030) := by decide +kernel
private theorem ug_w14_stage0_8 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 98 8701348 797551030 = (8701348, 797551030) := by decide +kernel
private theorem ug_w14_stage0_9 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 72 8701348 797551030 = (8701348, 797551030) := by decide +kernel
private theorem ug_w14_stage0_10 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 46 8701348 797551030 = (8701348, 797551030) := by decide +kernel
private theorem ug_w14_stage0_11 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 26 20 8701348 797551030 = (8701348, 797551030) := by decide +kernel
private theorem ug_w14_stage0_12 : pluckerChunk 202 65 65 30 267 60 33 cML_ug_w14_stage0 rIL_ug_w14_stage0 1116 20 0 8701348 797551030 = (8701348, 797551030) := by decide +kernel
private theorem ug_w14_stage0 : pluckerUGFast 202 65 65 30 267 60 = (8701348, 797551030) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage0 root_ug_w14_stage0 cm_ug_w14_stage0 rl_ug_w14_stage0
  rw [show 65 + 267 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_0]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_1]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_2]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_3]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_4]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_5]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_6]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_7]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_8]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_9]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_10]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage0_11]
  exact ug_w14_stage0_12
private def cML_other_w14_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_other_w14_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w14_stage0 : cFastB 65 65 30 267 65 65 = 1116 := by decide +kernel
private theorem root_other_w14_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_other_w14_stage0 : buildCMid 65 65 30 267 (nmin (202 + 1) 65) 0 = cML_other_w14_stage0 := by decide +kernel
private theorem rl_other_w14_stage0 : buildRInf 4 1116 200 1 = rIL_other_w14_stage0 := by decide +kernel
private theorem other_w14_stage0_0 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 306 0 0 = (323099, 2206371) := by decide +kernel
private theorem other_w14_stage0_1 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 280 323099 2206371 = (2231343, 20155893) := by decide +kernel
private theorem other_w14_stage0_2 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 254 2231343 20155893 = (6392863, 76716202) := by decide +kernel
private theorem other_w14_stage0_3 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 228 6392863 76716202 = (10509471, 193717660) := by decide +kernel
private theorem other_w14_stage0_4 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 202 10509471 193717660 = (13936098, 371228823) := by decide +kernel
private theorem other_w14_stage0_5 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 176 13936098 371228823 = (16610120, 578589795) := by decide +kernel
private theorem other_w14_stage0_6 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 150 16610120 578589795 = (18529726, 776757167) := by decide +kernel
private theorem other_w14_stage0_7 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 124 18529726 776757167 = (19695506, 926585621) := by decide +kernel
private theorem other_w14_stage0_8 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 98 19695506 926585621 = (20169746, 999136688) := by decide +kernel
private theorem other_w14_stage0_9 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 72 20169746 999136688 = (20230246, 1009786327) := by decide +kernel
private theorem other_w14_stage0_10 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 46 20230246 1009786327 = (20230246, 1009786327) := by decide +kernel
private theorem other_w14_stage0_11 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 26 20 20230246 1009786327 = (20230246, 1009786327) := by decide +kernel
private theorem other_w14_stage0_12 : pluckerChunk 202 65 65 30 267 4 33 cML_other_w14_stage0 rIL_other_w14_stage0 1116 20 0 20230246 1009786327 = (20230246, 1009786327) := by decide +kernel
private theorem other_w14_stage0 : pluckerUGFast 202 65 65 30 267 4 = (20230246, 1009786327) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage0 root_other_w14_stage0 cm_other_w14_stage0 rl_other_w14_stage0
  rw [show 65 + 267 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_0]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_1]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_2]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_3]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_4]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_5]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_6]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_7]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_8]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_9]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_10]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage0_11]
  exact other_w14_stage0_12
theorem w14_stage0 : skewCheck 3101 3200 25000 4 ⟨149,202,65,65,30,60,121⟩ = true :=
  skewCheck_of_vals stats_w14_stage0 rank_w14_stage0 other_w14_stage0 ug_w14_stage0 (by decide +kernel)

private theorem stats_w14_stage1 : triStatsFast 187 58 58 27 = (142464, 15318688, 5338886) := by decide +kernel
private theorem rank_w14_stage1_0 : triRankChunk 137 58 58 27 70 118 0 = 468630 := by decide +kernel
private theorem rank_w14_stage1_1 : triRankChunk 137 58 58 27 70 48 468630 = 3904758 := by decide +kernel
private theorem rank_w14_stage1_2 : triRankChunk 137 58 58 27 48 0 3904758 = 5676643 := by decide +kernel
private theorem rank_w14_stage1 : triRankFastB 137 187 58 58 27 = 5676643 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage1_0]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage1_1]
  exact rank_w14_stage1_2
private def cML_ug_w14_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w14_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w14_stage1 : cFastB 58 58 27 245 58 58 = 896 := by decide +kernel
private theorem root_ug_w14_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w14_stage1 : buildCMid 58 58 27 245 (nmin (187 + 1) 58) 0 = cML_ug_w14_stage1 := by decide +kernel
private theorem rl_ug_w14_stage1 : buildRInf 39 896 200 1 = rIL_ug_w14_stage1 := by decide +kernel
private theorem ug_w14_stage1_0 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 277 0 0 = (236649, 9900036) := by decide +kernel
private theorem ug_w14_stage1_1 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 251 236649 9900036 = (1593693, 70215648) := by decide +kernel
private theorem ug_w14_stage1_2 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 225 1593693 70215648 = (3990848, 199032282) := by decide +kernel
private theorem ug_w14_stage1_3 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 199 3990848 199032282 = (5855464, 345926432) := by decide +kernel
private theorem ug_w14_stage1_4 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 173 5855464 345926432 = (7114384, 477726854) := by decide +kernel
private theorem ug_w14_stage1_5 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 147 7114384 477726854 = (7767864, 562968032) := by decide +kernel
private theorem ug_w14_stage1_6 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 121 7767864 562968032 = (7898657, 583238756) := by decide +kernel
private theorem ug_w14_stage1_7 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 95 7898657 583238756 = (7898657, 583238756) := by decide +kernel
private theorem ug_w14_stage1_8 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 69 7898657 583238756 = (7898657, 583238756) := by decide +kernel
private theorem ug_w14_stage1_9 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 43 7898657 583238756 = (7898657, 583238756) := by decide +kernel
private theorem ug_w14_stage1_10 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 26 17 7898657 583238756 = (7898657, 583238756) := by decide +kernel
private theorem ug_w14_stage1_11 : pluckerChunk 187 58 58 27 245 39 29 cML_ug_w14_stage1 rIL_ug_w14_stage1 896 17 0 7898657 583238756 = (7898657, 583238756) := by decide +kernel
private theorem ug_w14_stage1 : pluckerUGFast 187 58 58 27 245 39 = (7898657, 583238756) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage1 root_ug_w14_stage1 cm_ug_w14_stage1 rl_ug_w14_stage1
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage1_10]
  exact ug_w14_stage1_11
private def cML_other_w14_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w14_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w14_stage1 : cFastB 58 58 27 245 58 58 = 896 := by decide +kernel
private theorem root_other_w14_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w14_stage1 : buildCMid 58 58 27 245 (nmin (187 + 1) 58) 0 = cML_other_w14_stage1 := by decide +kernel
private theorem rl_other_w14_stage1 : buildRInf 8 896 200 1 = rIL_other_w14_stage1 := by decide +kernel
private theorem other_w14_stage1_0 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 277 0 0 = (290248, 3143524) := by decide +kernel
private theorem other_w14_stage1_1 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 251 290248 3143524 = (1989036, 25938627) := by decide +kernel
private theorem other_w14_stage1_2 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 225 1989036 25938627 = (5141608, 90730194) := by decide +kernel
private theorem other_w14_stage1_3 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 199 5141608 90730194 = (7855479, 205000517) := by decide +kernel
private theorem other_w14_stage1_4 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 173 7855479 205000517 = (9967095, 348154697) := by decide +kernel
private theorem other_w14_stage1_5 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 147 9967095 348154697 = (11473015, 489059149) := by decide +kernel
private theorem other_w14_stage1_6 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 121 11473015 489059149 = (12373244, 596218340) := by decide +kernel
private theorem other_w14_stage1_7 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 95 12373244 596218340 = (12704657, 643798235) := by decide +kernel
private theorem other_w14_stage1_8 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 69 12704657 643798235 = (12730445, 648086943) := by decide +kernel
private theorem other_w14_stage1_9 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 43 12730445 648086943 = (12730445, 648086943) := by decide +kernel
private theorem other_w14_stage1_10 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 26 17 12730445 648086943 = (12730445, 648086943) := by decide +kernel
private theorem other_w14_stage1_11 : pluckerChunk 187 58 58 27 245 8 29 cML_other_w14_stage1 rIL_other_w14_stage1 896 17 0 12730445 648086943 = (12730445, 648086943) := by decide +kernel
private theorem other_w14_stage1 : pluckerUGFast 187 58 58 27 245 8 = (12730445, 648086943) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage1 root_other_w14_stage1 cm_other_w14_stage1 rl_other_w14_stage1
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage1_10]
  exact other_w14_stage1_11
theorem w14_stage1 : skewCheck 3101 3200 25000 8 ⟨137,187,58,58,27,39,119⟩ = true :=
  skewCheck_of_vals stats_w14_stage1 rank_w14_stage1 other_w14_stage1 ug_w14_stage1 (by decide +kernel)

private theorem stats_w14_stage2 : triStatsFast 181 57 57 26 = (132624, 13829328, 4874958) := by decide +kernel
private theorem rank_w14_stage2_0 : triRankChunk 133 57 57 26 70 112 0 = 484956 := by decide +kernel
private theorem rank_w14_stage2_1 : triRankChunk 133 57 57 26 70 42 484956 = 3869795 := by decide +kernel
private theorem rank_w14_stage2_2 : triRankChunk 133 57 57 26 42 0 3869795 = 5138319 := by decide +kernel
private theorem rank_w14_stage2 : triRankFastB 133 181 57 57 26 = 5138319 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage2_0]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage2_1]
  exact rank_w14_stage2_2
private def cML_ug_w14_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w14_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857]
private theorem cMF_ug_w14_stage2 : cFastB 57 57 26 238 57 57 = 864 := by decide +kernel
private theorem root_ug_w14_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w14_stage2 : buildCMid 57 57 26 238 (nmin (181 + 1) 57) 0 = cML_ug_w14_stage2 := by decide +kernel
private theorem rl_ug_w14_stage2 : buildRInf 29 864 200 1 = rIL_ug_w14_stage2 := by decide +kernel
private theorem ug_w14_stage2_0 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 269 0 0 = (243565, 7753570) := by decide +kernel
private theorem ug_w14_stage2_1 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 243 243565 7753570 = (1644705, 56011578) := by decide +kernel
private theorem ug_w14_stage2_2 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 217 1644705 56011578 = (4055760, 162988139) := by decide +kernel
private theorem ug_w14_stage2_3 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 191 4055760 162988139 = (5934624, 293896215) := by decide +kernel
private theorem ug_w14_stage2_4 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 165 5934624 293896215 = (7229424, 417665731) := by decide +kernel
private theorem ug_w14_stage2_5 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 139 7229424 417665731 = (7940176, 503926232) := by decide +kernel
private theorem ug_w14_stage2_6 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 113 7940176 503926232 = (8117457, 529842515) := by decide +kernel
private theorem ug_w14_stage2_7 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 87 8117457 529842515 = (8117986, 529934447) := by decide +kernel
private theorem ug_w14_stage2_8 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 61 8117986 529934447 = (8117986, 529934447) := by decide +kernel
private theorem ug_w14_stage2_9 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 35 8117986 529934447 = (8117986, 529934447) := by decide +kernel
private theorem ug_w14_stage2_10 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 26 9 8117986 529934447 = (8117986, 529934447) := by decide +kernel
private theorem ug_w14_stage2_11 : pluckerChunk 181 57 57 26 238 29 29 cML_ug_w14_stage2 rIL_ug_w14_stage2 864 9 0 8117986 529934447 = (8117986, 529934447) := by decide +kernel
private theorem ug_w14_stage2 : pluckerUGFast 181 57 57 26 238 29 = (8117986, 529934447) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage2 root_ug_w14_stage2 cm_ug_w14_stage2 rl_ug_w14_stage2
  rw [show 57 + 238 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage2_10]
  exact ug_w14_stage2_11
private def cML_other_w14_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w14_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem cMF_other_w14_stage2 : cFastB 57 57 26 238 57 57 = 864 := by decide +kernel
private theorem root_other_w14_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w14_stage2 : buildCMid 57 57 26 238 (nmin (181 + 1) 57) 0 = cML_other_w14_stage2 := by decide +kernel
private theorem rl_other_w14_stage2 : buildRInf 12 864 200 1 = rIL_other_w14_stage2 := by decide +kernel
private theorem other_w14_stage2_0 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 269 0 0 = (272958, 4048386) := by decide +kernel
private theorem other_w14_stage2_1 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 243 272958 4048386 = (1861506, 31730631) := by decide +kernel
private theorem other_w14_stage2_2 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 217 1861506 31730631 = (4680159, 104827420) := by decide +kernel
private theorem other_w14_stage2_3 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 191 4680159 104827420 = (7005349, 220259642) := by decide +kernel
private theorem other_w14_stage2_4 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 165 7005349 220259642 = (8746647, 351755734) := by decide +kernel
private theorem other_w14_stage2_5 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 139 8746647 351755734 = (9903881, 468959834) := by decide +kernel
private theorem other_w14_stage2_6 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 113 9903881 468959834 = (10478836, 541740671) := by decide +kernel
private theorem other_w14_stage2_7 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 87 10478836 541740671 = (10590272, 558507549) := by decide +kernel
private theorem other_w14_stage2_8 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 61 10590272 558507549 = (10590332, 558518202) := by decide +kernel
private theorem other_w14_stage2_9 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 35 10590332 558518202 = (10590332, 558518202) := by decide +kernel
private theorem other_w14_stage2_10 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 26 9 10590332 558518202 = (10590332, 558518202) := by decide +kernel
private theorem other_w14_stage2_11 : pluckerChunk 181 57 57 26 238 12 29 cML_other_w14_stage2 rIL_other_w14_stage2 864 9 0 10590332 558518202 = (10590332, 558518202) := by decide +kernel
private theorem other_w14_stage2 : pluckerUGFast 181 57 57 26 238 12 = (10590332, 558518202) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage2 root_other_w14_stage2 cm_other_w14_stage2 rl_other_w14_stage2
  rw [show 57 + 238 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage2_10]
  exact other_w14_stage2_11
theorem w14_stage2 : skewCheck 3101 3200 25000 12 ⟨133,181,57,57,26,29,119⟩ = true :=
  skewCheck_of_vals stats_w14_stage2 rank_w14_stage2 other_w14_stage2 ug_w14_stage2 (by decide +kernel)

private theorem stats_w14_stage3 : triStatsFast 168 53 53 25 = (107445, 10401430, 3678350) := by decide +kernel
private theorem rank_w14_stage3_0 : triRankChunk 123 53 53 25 70 99 0 = 451348 := by decide +kernel
private theorem rank_w14_stage3_1 : triRankChunk 123 53 53 25 70 29 451348 = 3374240 := by decide +kernel
private theorem rank_w14_stage3_2 : triRankChunk 123 53 53 25 29 0 3374240 = 3831775 := by decide +kernel
private theorem rank_w14_stage3 : triRankFastB 123 168 53 53 25 = 3831775 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage3_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage3_1]
  exact rank_w14_stage3_2
private def cML_ug_w14_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_ug_w14_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732]
private theorem cMF_ug_w14_stage3 : cFastB 53 53 25 221 53 53 = 754 := by decide +kernel
private theorem root_ug_w14_stage3 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem cm_ug_w14_stage3 : buildCMid 53 53 25 221 (nmin (168 + 1) 53) 0 = cML_ug_w14_stage3 := by decide +kernel
private theorem rl_ug_w14_stage3 : buildRInf 23 754 200 1 = rIL_ug_w14_stage3 := by decide +kernel
private theorem ug_w14_stage3_0 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 248 0 0 = (231462, 5979756) := by decide +kernel
private theorem ug_w14_stage3_1 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 222 231462 5979756 = (1555434, 43646469) := by decide +kernel
private theorem ug_w14_stage3_2 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 196 1555434 43646469 = (3537788, 125013179) := by decide +kernel
private theorem ug_w14_stage3_3 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 170 3537788 125013179 = (5013470, 223776064) := by decide +kernel
private theorem ug_w14_stage3_4 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 144 5013470 223776064 = (5979448, 313389289) := by decide +kernel
private theorem ug_w14_stage3_5 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 118 5979448 313389289 = (6436637, 367456355) := by decide +kernel
private theorem ug_w14_stage3_6 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 92 6436637 367456355 = (6497478, 376088373) := by decide +kernel
private theorem ug_w14_stage3_7 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 66 6497478 376088373 = (6497478, 376088373) := by decide +kernel
private theorem ug_w14_stage3_8 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 40 6497478 376088373 = (6497478, 376088373) := by decide +kernel
private theorem ug_w14_stage3_9 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 26 14 6497478 376088373 = (6497478, 376088373) := by decide +kernel
private theorem ug_w14_stage3_10 : pluckerChunk 168 53 53 25 221 23 27 cML_ug_w14_stage3 rIL_ug_w14_stage3 754 14 0 6497478 376088373 = (6497478, 376088373) := by decide +kernel
private theorem ug_w14_stage3 : pluckerUGFast 168 53 53 25 221 23 = (6497478, 376088373) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage3 root_ug_w14_stage3 cm_ug_w14_stage3 rl_ug_w14_stage3
  rw [show 53 + 221 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_0]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_1]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_2]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_3]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_4]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_5]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_6]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_7]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_8]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage3_9]
  exact ug_w14_stage3_10
private def cML_other_w14_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_other_w14_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741]
private theorem cMF_other_w14_stage3 : cFastB 53 53 25 221 53 53 = 754 := by decide +kernel
private theorem root_other_w14_stage3 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem cm_other_w14_stage3 : buildCMid 53 53 25 221 (nmin (168 + 1) 53) 0 = cML_other_w14_stage3 := by decide +kernel
private theorem rl_other_w14_stage3 : buildRInf 14 754 200 1 = rIL_other_w14_stage3 := by decide +kernel
private theorem other_w14_stage3_0 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 248 0 0 = (247023, 4158237) := by decide +kernel
private theorem other_w14_stage3_1 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 222 247023 4158237 = (1670211, 31824843) := by decide +kernel
private theorem other_w14_stage3_2 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 196 1670211 31824843 = (3849130, 99413159) := by decide +kernel
private theorem other_w14_stage3_3 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 170 3849130 99413159 = (5529640, 194186942) := by decide +kernel
private theorem other_w14_stage3_4 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 144 5529640 194186942 = (6700446, 290462121) := by decide +kernel
private theorem other_w14_stage3_5 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 118 6700446 290462121 = (7361549, 361734084) := by decide +kernel
private theorem other_w14_stage3_6 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 92 7361549 361734084 = (7549997, 386652280) := by decide +kernel
private theorem other_w14_stage3_7 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 66 7549997 386652280 = (7553107, 387138432) := by decide +kernel
private theorem other_w14_stage3_8 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 40 7553107 387138432 = (7553107, 387138432) := by decide +kernel
private theorem other_w14_stage3_9 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 26 14 7553107 387138432 = (7553107, 387138432) := by decide +kernel
private theorem other_w14_stage3_10 : pluckerChunk 168 53 53 25 221 14 27 cML_other_w14_stage3 rIL_other_w14_stage3 754 14 0 7553107 387138432 = (7553107, 387138432) := by decide +kernel
private theorem other_w14_stage3 : pluckerUGFast 168 53 53 25 221 14 = (7553107, 387138432) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage3 root_other_w14_stage3 cm_other_w14_stage3 rl_other_w14_stage3
  rw [show 53 + 221 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_0]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_1]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_2]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_3]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_4]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_5]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_6]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_7]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_8]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage3_9]
  exact other_w14_stage3_10
theorem w14_stage3 : skewCheck 3101 3200 25000 14 ⟨123,168,53,53,25,23,119⟩ = true :=
  skewCheck_of_vals stats_w14_stage3 rank_w14_stage3 other_w14_stage3 ug_w14_stage3 (by decide +kernel)

private theorem stats_w14_stage4 : triStatsFast 161 51 51 25 = (95823, 8894457, 3159936) := by decide +kernel
private theorem rank_w14_stage4_0 : triRankChunk 118 51 51 25 70 92 0 = 444612 := by decide +kernel
private theorem rank_w14_stage4_1 : triRankChunk 118 51 51 25 70 22 444612 = 3074791 := by decide +kernel
private theorem rank_w14_stage4_2 : triRankChunk 118 51 51 25 22 0 3074791 = 3281745 := by decide +kernel
private theorem rank_w14_stage4 : triRankFastB 118 161 51 51 25 = 3281745 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage4_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage4_1]
  exact rank_w14_stage4_2
private def cML_ug_w14_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 402, 426, 449, 471, 492, 512, 531, 549, 566, 582, 597, 611, 624, 636, 647, 657, 666, 674, 681, 687, 692, 696, 699, 701]
private def rIL_ug_w14_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem cMF_ug_w14_stage4 : cFastB 51 51 25 212 51 51 = 702 := by decide +kernel
private theorem root_ug_w14_stage4 : Nat.sqrt 702 = 26 := by decide +kernel
private theorem cm_ug_w14_stage4 : buildCMid 51 51 25 212 (nmin (161 + 1) 51) 0 = cML_ug_w14_stage4 := by decide +kernel
private theorem rl_ug_w14_stage4 : buildRInf 19 702 200 1 = rIL_ug_w14_stage4 := by decide +kernel
private theorem ug_w14_stage4_0 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 237 0 0 = (226275, 4940760) := by decide +kernel
private theorem ug_w14_stage4_1 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 211 226275 4940760 = (1517175, 36507678) := by decide +kernel
private theorem ug_w14_stage4_2 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 185 1517175 36507678 = (3301595, 105143829) := by decide +kernel
private theorem ug_w14_stage4_3 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 159 3301595 105143829 = (4611917, 189439274) := by decide +kernel
private theorem ug_w14_stage4_4 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 133 4611917 189439274 = (5447687, 264756763) := by decide +kernel
private theorem ug_w14_stage4_5 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 107 5447687 264756763 = (5811306, 306705100) := by decide +kernel
private theorem ug_w14_stage4_6 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 81 5811306 306705100 = (5845522, 311447820) := by decide +kernel
private theorem ug_w14_stage4_7 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 55 5845522 311447820 = (5845522, 311447820) := by decide +kernel
private theorem ug_w14_stage4_8 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 29 5845522 311447820 = (5845522, 311447820) := by decide +kernel
private theorem ug_w14_stage4_9 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 26 3 5845522 311447820 = (5845522, 311447820) := by decide +kernel
private theorem ug_w14_stage4_10 : pluckerChunk 161 51 51 25 212 19 26 cML_ug_w14_stage4 rIL_ug_w14_stage4 702 3 0 5845522 311447820 = (5845522, 311447820) := by decide +kernel
private theorem ug_w14_stage4 : pluckerUGFast 161 51 51 25 212 19 = (5845522, 311447820) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage4 root_ug_w14_stage4 cm_ug_w14_stage4 rl_ug_w14_stage4
  rw [show 51 + 212 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_0]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_1]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_2]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_3]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_4]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_5]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_6]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_7]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_8]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage4_9]
  exact ug_w14_stage4_10
private def cML_other_w14_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 402, 426, 449, 471, 492, 512, 531, 549, 566, 582, 597, 611, 624, 636, 647, 657, 666, 674, 681, 687, 692, 696, 699, 701]
private def rIL_other_w14_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem cMF_other_w14_stage4 : cFastB 51 51 25 212 51 51 = 702 := by decide +kernel
private theorem root_other_w14_stage4 : Nat.sqrt 702 = 26 := by decide +kernel
private theorem cm_other_w14_stage4 : buildCMid 51 51 25 212 (nmin (161 + 1) 51) 0 = cML_other_w14_stage4 := by decide +kernel
private theorem rl_other_w14_stage4 : buildRInf 16 702 200 1 = rIL_other_w14_stage4 := by decide +kernel
private theorem other_w14_stage4_0 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 237 0 0 = (231462, 4359522) := by decide +kernel
private theorem other_w14_stage4_1 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 211 231462 4359522 = (1555434, 32758431) := by decide +kernel
private theorem other_w14_stage4_2 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 185 1555434 32758431 = (3401795, 97508696) := by decide +kernel
private theorem other_w14_stage4_3 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 159 3401795 97508696 = (4775635, 181072215) := by decide +kernel
private theorem other_w14_stage4_4 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 133 4775635 181072215 = (5674923, 258960714) := by decide +kernel
private theorem other_w14_stage4_5 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 107 5674923 258960714 = (6100574, 306603650) := by decide +kernel
private theorem other_w14_stage4_6 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 81 6100574 306603650 = (6159455, 314564640) := by decide +kernel
private theorem other_w14_stage4_7 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 55 6159455 314564640 = (6159455, 314564640) := by decide +kernel
private theorem other_w14_stage4_8 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 29 6159455 314564640 = (6159455, 314564640) := by decide +kernel
private theorem other_w14_stage4_9 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 26 3 6159455 314564640 = (6159455, 314564640) := by decide +kernel
private theorem other_w14_stage4_10 : pluckerChunk 161 51 51 25 212 16 26 cML_other_w14_stage4 rIL_other_w14_stage4 702 3 0 6159455 314564640 = (6159455, 314564640) := by decide +kernel
private theorem other_w14_stage4 : pluckerUGFast 161 51 51 25 212 16 = (6159455, 314564640) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage4 root_other_w14_stage4 cm_other_w14_stage4 rl_other_w14_stage4
  rw [show 51 + 212 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_0]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_1]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_2]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_3]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_4]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_5]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_6]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_7]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_8]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage4_9]
  exact other_w14_stage4_10
theorem w14_stage4 : skewCheck 3101 3200 25000 16 ⟨118,161,51,51,25,19,119⟩ = true :=
  skewCheck_of_vals stats_w14_stage4 rank_w14_stage4 other_w14_stage4 ug_w14_stage4 (by decide +kernel)

private theorem stats_w14_stage5 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem rank_w14_stage5_0 : triRankChunk 105 45 45 20 70 74 0 = 395305 := by decide +kernel
private theorem rank_w14_stage5_1 : triRankChunk 105 45 45 20 70 4 395305 = 2029209 := by decide +kernel
private theorem rank_w14_stage5_2 : triRankChunk 105 45 45 20 4 0 2029209 = 2031264 := by decide +kernel
private theorem rank_w14_stage5 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 70 + 74 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage5_0]
  rw [show 74 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage5_1]
  exact rank_w14_stage5_2
private def cML_ug_w14_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_ug_w14_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem cMF_ug_w14_stage5 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem root_ug_w14_stage5 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem cm_ug_w14_stage5 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_ug_w14_stage5 := by decide +kernel
private theorem rl_ug_w14_stage5 : buildRInf 16 546 200 1 = rIL_ug_w14_stage5 := by decide +kernel
private theorem ug_w14_stage5_0 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 207 0 0 = (200340, 3774000) := by decide +kernel
private theorem ug_w14_stage5_1 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 181 200340 3774000 = (1266306, 27579840) := by decide +kernel
private theorem ug_w14_stage5_2 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 155 1266306 27579840 = (2407935, 74008570) := by decide +kernel
private theorem ug_w14_stage5_3 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 129 2407935 74008570 = (3180499, 125359727) := by decide +kernel
private theorem ug_w14_stage5_4 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 103 3180499 125359727 = (3583972, 162442830) := by decide +kernel
private theorem ug_w14_stage5_5 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 77 3583972 162442830 = (3661543, 171376184) := by decide +kernel
private theorem ug_w14_stage5_6 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 51 3661543 171376184 = (3661543, 171376184) := by decide +kernel
private theorem ug_w14_stage5_7 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 26 25 3661543 171376184 = (3661543, 171376184) := by decide +kernel
private theorem ug_w14_stage5_8 : pluckerChunk 143 45 45 20 188 16 23 cML_ug_w14_stage5 rIL_ug_w14_stage5 546 25 0 3661543 171376184 = (3661543, 171376184) := by decide +kernel
private theorem ug_w14_stage5 : pluckerUGFast 143 45 45 20 188 16 = (3661543, 171376184) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage5 root_ug_w14_stage5 cm_ug_w14_stage5 rl_ug_w14_stage5
  rw [show 45 + 188 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_0]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_1]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_2]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_3]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_4]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_5]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_6]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage5_7]
  exact ug_w14_stage5_8
private def cML_other_w14_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_other_w14_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem cMF_other_w14_stage5 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem root_other_w14_stage5 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem cm_other_w14_stage5 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_other_w14_stage5 := by decide +kernel
private theorem rl_other_w14_stage5 : buildRInf 15 546 200 1 = rIL_other_w14_stage5 := by decide +kernel
private theorem other_w14_stage5_0 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 207 0 0 = (202069, 3604460) := by decide +kernel
private theorem other_w14_stage5_1 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 181 202069 3604460 = (1278712, 26549658) := by decide +kernel
private theorem other_w14_stage5_2 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 155 1278712 26549658 = (2436659, 72306178) := by decide +kernel
private theorem other_w14_stage5_3 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 129 2436659 72306178 = (3225603, 123832289) := by decide +kernel
private theorem other_w14_stage5_4 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 103 3225603 123832289 = (3645452, 161941807) := by decide +kernel
private theorem other_w14_stage5_5 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 77 3645452 161941807 = (3733618, 172008266) := by decide +kernel
private theorem other_w14_stage5_6 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 51 3733618 172008266 = (3733624, 172009117) := by decide +kernel
private theorem other_w14_stage5_7 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 26 25 3733624 172009117 = (3733624, 172009117) := by decide +kernel
private theorem other_w14_stage5_8 : pluckerChunk 143 45 45 20 188 15 23 cML_other_w14_stage5 rIL_other_w14_stage5 546 25 0 3733624 172009117 = (3733624, 172009117) := by decide +kernel
private theorem other_w14_stage5 : pluckerUGFast 143 45 45 20 188 15 = (3733624, 172009117) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage5 root_other_w14_stage5 cm_other_w14_stage5 rl_other_w14_stage5
  rw [show 45 + 188 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_0]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_1]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_2]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_3]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_4]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_5]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_6]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage5_7]
  exact other_w14_stage5_8
theorem w14_stage5 : skewCheck 3101 3200 25000 15 ⟨105,143,45,45,20,16,118⟩ = true :=
  skewCheck_of_vals stats_w14_stage5 rank_w14_stage5 other_w14_stage5 ug_w14_stage5 (by decide +kernel)

private theorem stats_w14_stage6 : triStatsFast 156 47 47 17 = (74493, 6655917, 2194755) := by decide +kernel
private theorem rank_w14_stage6_0 : triRankChunk 114 47 47 17 70 87 0 = 348615 := by decide +kernel
private theorem rank_w14_stage6_1 : triRankChunk 114 47 47 17 70 17 348615 = 2381937 := by decide +kernel
private theorem rank_w14_stage6_2 : triRankChunk 114 47 47 17 17 0 2381937 = 2480775 := by decide +kernel
private theorem rank_w14_stage6 : triRankFastB 114 156 47 47 17 = 2480775 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage6_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage6_1]
  exact rank_w14_stage6_2
private def cML_ug_w14_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_ug_w14_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem cMF_ug_w14_stage6 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem root_ug_w14_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_ug_w14_stage6 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_ug_w14_stage6 := by decide +kernel
private theorem rl_ug_w14_stage6 : buildRInf 14 558 200 1 = rIL_ug_w14_stage6 := by decide +kernel
private theorem ug_w14_stage6_0 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 224 0 0 = (226275, 3809385) := by decide +kernel
private theorem ug_w14_stage6_1 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 198 226275 3809385 = (1441191, 28325498) := by decide +kernel
private theorem ug_w14_stage6_2 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 172 1441191 28325498 = (2833516, 80175217) := by decide +kernel
private theorem ug_w14_stage6_3 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 146 2833516 80175217 = (3849128, 144243390) := by decide +kernel
private theorem ug_w14_stage6_4 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 120 3849128 144243390 = (4487532, 200958711) := by decide +kernel
private theorem ug_w14_stage6_5 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 94 4487532 200958711 = (4751129, 230989522) := by decide +kernel
private theorem ug_w14_stage6_6 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 68 4751129 230989522 = (4770221, 233603350) := by decide +kernel
private theorem ug_w14_stage6_7 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 42 4770221 233603350 = (4770221, 233603350) := by decide +kernel
private theorem ug_w14_stage6_8 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 26 16 4770221 233603350 = (4770221, 233603350) := by decide +kernel
private theorem ug_w14_stage6_9 : pluckerChunk 156 47 47 17 203 14 23 cML_ug_w14_stage6 rIL_ug_w14_stage6 558 16 0 4770221 233603350 = (4770221, 233603350) := by decide +kernel
private theorem ug_w14_stage6 : pluckerUGFast 156 47 47 17 203 14 = (4770221, 233603350) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage6 root_ug_w14_stage6 cm_ug_w14_stage6 rl_ug_w14_stage6
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage6_8]
  exact ug_w14_stage6_9
private def cML_other_w14_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_other_w14_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_other_w14_stage6 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem root_other_w14_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_other_w14_stage6 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_other_w14_stage6 := by decide +kernel
private theorem rl_other_w14_stage6 : buildRInf 17 558 200 1 = rIL_other_w14_stage6 := by decide +kernel
private theorem other_w14_stage6_0 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 224 0 0 = (221088, 4385436) := by decide +kernel
private theorem other_w14_stage6_1 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 198 221088 4385436 = (1404474, 31854895) := by decide +kernel
private theorem other_w14_stage6_2 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 172 1404474 31854895 = (2746684, 86489148) := by decide +kernel
private theorem other_w14_stage6_3 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 146 2746684 86489148 = (3711752, 150751567) := by decide +kernel
private theorem other_w14_stage6_4 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 120 3711752 150751567 = (4299612, 205032846) := by decide +kernel
private theorem other_w14_stage6_5 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 94 4299612 205032846 = (4515484, 230350062) := by decide +kernel
private theorem other_w14_stage6_6 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 68 4515484 230350062 = (4523754, 231513943) := by decide +kernel
private theorem other_w14_stage6_7 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 42 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem other_w14_stage6_8 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 26 16 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem other_w14_stage6_9 : pluckerChunk 156 47 47 17 203 17 23 cML_other_w14_stage6 rIL_other_w14_stage6 558 16 0 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem other_w14_stage6 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage6 root_other_w14_stage6 cm_other_w14_stage6 rl_other_w14_stage6
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage6_8]
  exact other_w14_stage6_9
theorem w14_stage6 : skewCheck 3101 3200 25000 17 ⟨114,156,47,47,17,14,121⟩ = true :=
  skewCheck_of_vals stats_w14_stage6 rank_w14_stage6 other_w14_stage6 ug_w14_stage6 (by decide +kernel)

private theorem stats_w14_stage7 : triStatsFast 141 42 42 15 = (54208, 4371472, 1423896) := by decide +kernel
private theorem rank_w14_stage7_0 : triRankChunk 103 42 42 15 70 72 0 = 312977 := by decide +kernel
private theorem rank_w14_stage7_1 : triRankChunk 103 42 42 15 70 2 312977 = 1634605 := by decide +kernel
private theorem rank_w14_stage7_2 : triRankChunk 103 42 42 15 2 0 1634605 = 1635014 := by decide +kernel
private theorem rank_w14_stage7 : triRankFastB 103 141 42 42 15 = 1635014 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage7_0]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage7_1]
  exact rank_w14_stage7_2
private def cML_ug_w14_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_ug_w14_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem cMF_ug_w14_stage7 : cFastB 42 42 15 183 42 42 = 448 := by decide +kernel
private theorem root_ug_w14_stage7 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_ug_w14_stage7 : buildCMid 42 42 15 183 (nmin (141 + 1) 42) 0 = cML_ug_w14_stage7 := by decide +kernel
private theorem rl_ug_w14_stage7 : buildRInf 12 448 200 1 = rIL_ug_w14_stage7 := by decide +kernel
private theorem ug_w14_stage7_0 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 199 0 0 = (203798, 3023866) := by decide +kernel
private theorem ug_w14_stage7_1 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 173 203798 3023866 = (1185763, 22066773) := by decide +kernel
private theorem ug_w14_stage7_2 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 147 1185763 22066773 = (2130858, 59336842) := by decide +kernel
private theorem ug_w14_stage7_3 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 121 2130858 59336842 = (2773136, 101232514) := by decide +kernel
private theorem ug_w14_stage7_4 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 95 2773136 101232514 = (3112566, 132007930) := by decide +kernel
private theorem ug_w14_stage7_5 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 69 3112566 132007930 = (3180543, 139747967) := by decide +kernel
private theorem ug_w14_stage7_6 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 43 3180543 139747967 = (3180543, 139747967) := by decide +kernel
private theorem ug_w14_stage7_7 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 26 17 3180543 139747967 = (3180543, 139747967) := by decide +kernel
private theorem ug_w14_stage7_8 : pluckerChunk 141 42 42 15 183 12 21 cML_ug_w14_stage7 rIL_ug_w14_stage7 448 17 0 3180543 139747967 = (3180543, 139747967) := by decide +kernel
private theorem ug_w14_stage7 : pluckerUGFast 141 42 42 15 183 12 = (3180543, 139747967) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage7 root_ug_w14_stage7 cm_ug_w14_stage7 rl_ug_w14_stage7
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage7_7]
  exact ug_w14_stage7_8
private def cML_other_w14_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_other_w14_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem cMF_other_w14_stage7 : cFastB 42 42 15 183 42 42 = 448 := by decide +kernel
private theorem root_other_w14_stage7 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_other_w14_stage7 : buildCMid 42 42 15 183 (nmin (141 + 1) 42) 0 = cML_other_w14_stage7 := by decide +kernel
private theorem rl_other_w14_stage7 : buildRInf 15 448 200 1 = rIL_other_w14_stage7 := by decide +kernel
private theorem other_w14_stage7_0 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 199 0 0 = (198611, 3542860) := by decide +kernel
private theorem other_w14_stage7_1 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 173 198611 3542860 = (1150953, 24981056) := by decide +kernel
private theorem other_w14_stage7_2 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 147 1150953 24981056 = (2054973, 63835196) := by decide +kernel
private theorem other_w14_stage7_3 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 121 2054973 63835196 = (2656145, 105179720) := by decide +kernel
private theorem other_w14_stage7_4 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 95 2656145 105179720 = (2954485, 133267704) := by decide +kernel
private theorem other_w14_stage7_5 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 69 2954485 133267704 = (2998419, 138405758) := by decide +kernel
private theorem other_w14_stage7_6 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 43 2998419 138405758 = (2998419, 138405758) := by decide +kernel
private theorem other_w14_stage7_7 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 26 17 2998419 138405758 = (2998419, 138405758) := by decide +kernel
private theorem other_w14_stage7_8 : pluckerChunk 141 42 42 15 183 15 21 cML_other_w14_stage7 rIL_other_w14_stage7 448 17 0 2998419 138405758 = (2998419, 138405758) := by decide +kernel
private theorem other_w14_stage7 : pluckerUGFast 141 42 42 15 183 15 = (2998419, 138405758) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage7 root_other_w14_stage7 cm_other_w14_stage7 rl_other_w14_stage7
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage7_7]
  exact other_w14_stage7_8
theorem w14_stage7 : skewCheck 3101 3200 25000 15 ⟨103,141,42,42,15,12,116⟩ = true :=
  skewCheck_of_vals stats_w14_stage7 rank_w14_stage7 other_w14_stage7 ug_w14_stage7 (by decide +kernel)

private theorem stats_w14_stage8 : triStatsFast 127 37 37 13 = (38325, 2776200, 884415) := by decide +kernel
private theorem rank_w14_stage8_0 : triRankChunk 93 37 37 13 70 58 0 = 276460 := by decide +kernel
private theorem rank_w14_stage8_1 : triRankChunk 93 37 37 13 58 0 276460 = 1052236 := by decide +kernel
private theorem rank_w14_stage8 : triRankFastB 93 127 37 37 13 = 1052236 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage8_0]
  exact rank_w14_stage8_1
private def cML_ug_w14_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_ug_w14_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331]
private theorem cMF_ug_w14_stage8 : cFastB 37 37 13 164 37 37 = 350 := by decide +kernel
private theorem root_ug_w14_stage8 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_ug_w14_stage8 : buildCMid 37 37 13 164 (nmin (127 + 1) 37) 0 = cML_ug_w14_stage8 := by decide +kernel
private theorem rl_ug_w14_stage8 : buildRInf 11 350 200 1 = rIL_ug_w14_stage8 := by decide +kernel
private theorem ug_w14_stage8_0 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 26 175 0 0 = (181321, 2509576) := by decide +kernel
private theorem ug_w14_stage8_1 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 26 149 181321 2509576 = (917904, 17423070) := by decide +kernel
private theorem ug_w14_stage8_2 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 26 123 917904 17423070 = (1518894, 43189655) := by decide +kernel
private theorem ug_w14_stage8_3 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 26 97 1518894 43189655 = (1883284, 68148420) := by decide +kernel
private theorem ug_w14_stage8_4 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 26 71 1883284 68148420 = (2013474, 80237327) := by decide +kernel
private theorem ug_w14_stage8_5 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 26 45 2013474 80237327 = (2016959, 80638518) := by decide +kernel
private theorem ug_w14_stage8_6 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 26 19 2016959 80638518 = (2016959, 80638518) := by decide +kernel
private theorem ug_w14_stage8_7 : pluckerChunk 127 37 37 13 164 11 18 cML_ug_w14_stage8 rIL_ug_w14_stage8 350 19 0 2016959 80638518 = (2016959, 80638518) := by decide +kernel
private theorem ug_w14_stage8 : pluckerUGFast 127 37 37 13 164 11 = (2016959, 80638518) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage8 root_ug_w14_stage8 cm_ug_w14_stage8 rl_ug_w14_stage8
  rw [show 37 + 164 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage8_0]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage8_1]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage8_2]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage8_3]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage8_4]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage8_5]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage8_6]
  exact ug_w14_stage8_7
private def cML_other_w14_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_other_w14_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_other_w14_stage8 : cFastB 37 37 13 164 37 37 = 350 := by decide +kernel
private theorem root_other_w14_stage8 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_other_w14_stage8 : buildCMid 37 37 13 164 (nmin (127 + 1) 37) 0 = cML_other_w14_stage8 := by decide +kernel
private theorem rl_other_w14_stage8 : buildRInf 13 350 200 1 = rIL_other_w14_stage8 := by decide +kernel
private theorem other_w14_stage8_0 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 26 175 0 0 = (177863, 2817534) := by decide +kernel
private theorem other_w14_stage8_1 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 26 149 177863 2817534 = (896841, 18912812) := by decide +kernel
private theorem other_w14_stage8_2 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 26 123 896841 18912812 = (1476537, 45124881) := by decide +kernel
private theorem other_w14_stage8_3 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 26 97 1476537 45124881 = (1819633, 69421842) := by decide +kernel
private theorem other_w14_stage8_4 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 26 71 1819633 69421842 = (1930224, 79919518) := by decide +kernel
private theorem other_w14_stage8_5 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 26 45 1930224 79919518 = (1931536, 80074284) := by decide +kernel
private theorem other_w14_stage8_6 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 26 19 1931536 80074284 = (1931536, 80074284) := by decide +kernel
private theorem other_w14_stage8_7 : pluckerChunk 127 37 37 13 164 13 18 cML_other_w14_stage8 rIL_other_w14_stage8 350 19 0 1931536 80074284 = (1931536, 80074284) := by decide +kernel
private theorem other_w14_stage8 : pluckerUGFast 127 37 37 13 164 13 = (1931536, 80074284) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage8 root_other_w14_stage8 cm_other_w14_stage8 rl_other_w14_stage8
  rw [show 37 + 164 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage8_0]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage8_1]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage8_2]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage8_3]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage8_4]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage8_5]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage8_6]
  exact other_w14_stage8_7
theorem w14_stage8 : skewCheck 3101 3200 25000 13 ⟨93,127,37,37,13,11,119⟩ = true :=
  skewCheck_of_vals stats_w14_stage8 rank_w14_stage8 other_w14_stage8 ug_w14_stage8 (by decide +kernel)

private theorem stats_w14_stage9 : triStatsFast 117 35 35 14 = (33165, 2220625, 736820) := by decide +kernel
private theorem rank_w14_stage9_0 : triRankChunk 86 35 35 14 70 48 0 = 291525 := by decide +kernel
private theorem rank_w14_stage9_1 : triRankChunk 86 35 35 14 48 0 291525 = 842240 := by decide +kernel
private theorem rank_w14_stage9 : triRankFastB 86 117 35 35 14 = 842240 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage9_0]
  exact rank_w14_stage9_1
private def cML_ug_w14_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_ug_w14_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem cMF_ug_w14_stage9 : cFastB 35 35 14 152 35 35 = 330 := by decide +kernel
private theorem root_ug_w14_stage9 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_ug_w14_stage9 : buildCMid 35 35 14 152 (nmin (117 + 1) 35) 0 = cML_ug_w14_stage9 := by decide +kernel
private theorem rl_ug_w14_stage9 : buildRInf 10 330 200 1 = rIL_ug_w14_stage9 := by decide +kernel
private theorem ug_w14_stage9_0 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 26 161 0 0 = (165760, 2128860) := by decide +kernel
private theorem ug_w14_stage9_1 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 26 135 165760 2128860 = (807340, 14811810) := by decide +kernel
private theorem ug_w14_stage9_2 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 26 109 807340 14811810 = (1294398, 35742863) := by decide +kernel
private theorem ug_w14_stage9_3 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 26 83 1294398 35742863 = (1558376, 53781312) := by decide +kernel
private theorem ug_w14_stage9_4 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 26 57 1558376 53781312 = (1615763, 59004705) := by decide +kernel
private theorem ug_w14_stage9_5 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 26 31 1615763 59004705 = (1615763, 59004705) := by decide +kernel
private theorem ug_w14_stage9_6 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 26 5 1615763 59004705 = (1615763, 59004705) := by decide +kernel
private theorem ug_w14_stage9_7 : pluckerChunk 117 35 35 14 152 10 18 cML_ug_w14_stage9 rIL_ug_w14_stage9 330 5 0 1615763 59004705 = (1615763, 59004705) := by decide +kernel
private theorem ug_w14_stage9 : pluckerUGFast 117 35 35 14 152 10 = (1615763, 59004705) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage9 root_ug_w14_stage9 cm_ug_w14_stage9 rl_ug_w14_stage9
  rw [show 35 + 152 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage9_0]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage9_1]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage9_2]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage9_3]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage9_4]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage9_5]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage9_6]
  exact ug_w14_stage9_7
private def cML_other_w14_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_other_w14_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310]
private theorem cMF_other_w14_stage9 : cFastB 35 35 14 152 35 35 = 330 := by decide +kernel
private theorem root_other_w14_stage9 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_other_w14_stage9 : buildCMid 35 35 14 152 (nmin (117 + 1) 35) 0 = cML_other_w14_stage9 := by decide +kernel
private theorem rl_other_w14_stage9 : buildRInf 14 330 200 1 = rIL_other_w14_stage9 := by decide +kernel
private theorem other_w14_stage9_0 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 26 161 0 0 = (158844, 2675616) := by decide +kernel
private theorem other_w14_stage9_1 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 26 135 158844 2675616 = (766145, 17293480) := by decide +kernel
private theorem other_w14_stage9_2 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 26 109 766145 17293480 = (1213475, 38584425) := by decide +kernel
private theorem other_w14_stage9_3 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 26 83 1213475 38584425 = (1437725, 54916889) := by decide +kernel
private theorem other_w14_stage9_4 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 26 57 1437725 54916889 = (1470510, 58025795) := by decide +kernel
private theorem other_w14_stage9_5 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 26 31 1470510 58025795 = (1470510, 58025795) := by decide +kernel
private theorem other_w14_stage9_6 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 26 5 1470510 58025795 = (1470510, 58025795) := by decide +kernel
private theorem other_w14_stage9_7 : pluckerChunk 117 35 35 14 152 14 18 cML_other_w14_stage9 rIL_other_w14_stage9 330 5 0 1470510 58025795 = (1470510, 58025795) := by decide +kernel
private theorem other_w14_stage9 : pluckerUGFast 117 35 35 14 152 14 = (1470510, 58025795) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage9 root_other_w14_stage9 cm_other_w14_stage9 rl_other_w14_stage9
  rw [show 35 + 152 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage9_0]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage9_1]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage9_2]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage9_3]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage9_4]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage9_5]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage9_6]
  exact other_w14_stage9_7
theorem w14_stage9 : skewCheck 3101 3200 25000 14 ⟨86,117,35,35,14,10,120⟩ = true :=
  skewCheck_of_vals stats_w14_stage9 rank_w14_stage9 other_w14_stage9 ug_w14_stage9 (by decide +kernel)

private theorem stats_w14_stage10 : triStatsFast 90 27 27 12 = (16120, 830544, 278798) := by decide +kernel
private theorem rank_w14_stage10_0 : triRankChunk 66 27 27 12 70 21 0 = 230948 := by decide +kernel
private theorem rank_w14_stage10_1 : triRankChunk 66 27 27 12 21 0 230948 = 313894 := by decide +kernel
private theorem rank_w14_stage10 : triRankFastB 66 90 27 27 12 = 313894 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage10_0]
  exact rank_w14_stage10_1
private def cML_ug_w14_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_ug_w14_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem cMF_ug_w14_stage10 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_ug_w14_stage10 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_ug_w14_stage10 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_ug_w14_stage10 := by decide +kernel
private theorem rl_ug_w14_stage10 : buildRInf 5 208 200 1 = rIL_ug_w14_stage10 := by decide +kernel
private theorem ug_w14_stage10_0 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w14_stage10 rIL_ug_w14_stage10 208 26 118 0 0 = (127722, 1002840) := by decide +kernel
private theorem ug_w14_stage10_1 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w14_stage10 rIL_ug_w14_stage10 208 26 92 127722 1002840 = (442980, 6781279) := by decide +kernel
private theorem ug_w14_stage10_2 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w14_stage10 rIL_ug_w14_stage10 208 26 66 442980 6781279 = (620534, 14428633) := by decide +kernel
private theorem ug_w14_stage10_3 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w14_stage10 rIL_ug_w14_stage10 208 26 40 620534 14428633 = (664260, 17291885) := by decide +kernel
private theorem ug_w14_stage10_4 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w14_stage10 rIL_ug_w14_stage10 208 26 14 664260 17291885 = (664273, 17293031) := by decide +kernel
private theorem ug_w14_stage10_5 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w14_stage10 rIL_ug_w14_stage10 208 14 0 664273 17293031 = (664273, 17293031) := by decide +kernel
private theorem ug_w14_stage10 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage10 root_ug_w14_stage10 cm_ug_w14_stage10 rl_ug_w14_stage10
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage10_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage10_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage10_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage10_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage10_4]
  exact ug_w14_stage10_5
private def cML_other_w14_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_other_w14_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w14_stage10 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_other_w14_stage10 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_other_w14_stage10 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_other_w14_stage10 := by decide +kernel
private theorem rl_other_w14_stage10 : buildRInf 12 208 200 1 = rIL_other_w14_stage10 := by decide +kernel
private theorem other_w14_stage10_0 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w14_stage10 rIL_other_w14_stage10 208 26 118 0 0 = (115619, 1717603) := by decide +kernel
private theorem other_w14_stage10_1 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w14_stage10 rIL_other_w14_stage10 208 26 92 115619 1717603 = (385971, 8878142) := by decide +kernel
private theorem other_w14_stage10_2 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w14_stage10 rIL_other_w14_stage10 208 26 66 385971 8878142 = (516569, 15593005) := by decide +kernel
private theorem other_w14_stage10_3 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w14_stage10 rIL_other_w14_stage10 208 26 40 516569 15593005 = (531141, 16646422) := by decide +kernel
private theorem other_w14_stage10_4 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w14_stage10 rIL_other_w14_stage10 208 26 14 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w14_stage10_5 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w14_stage10 rIL_other_w14_stage10 208 14 0 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w14_stage10 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage10 root_other_w14_stage10 cm_other_w14_stage10 rl_other_w14_stage10
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage10_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage10_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage10_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage10_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage10_4]
  exact other_w14_stage10_5
theorem w14_stage10 : skewCheck 3101 3200 25000 12 ⟨66,90,27,27,12,5,111⟩ = true :=
  skewCheck_of_vals stats_w14_stage10 rank_w14_stage10 other_w14_stage10 ug_w14_stage10 (by decide +kernel)

private theorem stats_w14_stage11 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w14_stage11_0 : triRankChunk 61 24 24 10 70 14 0 = 187824 := by decide +kernel
private theorem rank_w14_stage11_1 : triRankChunk 61 24 24 10 14 0 187824 = 216039 := by decide +kernel
private theorem rank_w14_stage11 : triRankFastB 61 83 24 24 10 = 216039 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w14_stage11_0]
  exact rank_w14_stage11_1
private def cML_ug_w14_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_ug_w14_stage11 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_ug_w14_stage11 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_ug_w14_stage11 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_ug_w14_stage11 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_ug_w14_stage11 := by decide +kernel
private theorem rl_ug_w14_stage11 : buildRInf 4 165 200 1 = rIL_ug_w14_stage11 := by decide +kernel
private theorem ug_w14_stage11_0 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w14_stage11 rIL_ug_w14_stage11 165 26 105 0 0 = (115723, 802822) := by decide +kernel
private theorem ug_w14_stage11_1 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w14_stage11 rIL_ug_w14_stage11 165 26 79 115723 802822 = (336608, 5121620) := by decide +kernel
private theorem ug_w14_stage11_2 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w14_stage11 rIL_ug_w14_stage11 165 26 53 336608 5121620 = (446679, 9993123) := by decide +kernel
private theorem ug_w14_stage11_3 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w14_stage11 rIL_ug_w14_stage11 165 26 27 446679 9993123 = (461774, 10974124) := by decide +kernel
private theorem ug_w14_stage11_4 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w14_stage11 rIL_ug_w14_stage11 165 26 1 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem ug_w14_stage11_5 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w14_stage11 rIL_ug_w14_stage11 165 1 0 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem ug_w14_stage11 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := by
  apply pluckerUGFast_of_chunk cMF_ug_w14_stage11 root_ug_w14_stage11 cm_ug_w14_stage11 rl_ug_w14_stage11
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage11_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage11_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage11_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage11_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w14_stage11_4]
  exact ug_w14_stage11_5
private def cML_other_w14_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_other_w14_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_other_w14_stage11 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_other_w14_stage11 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_other_w14_stage11 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_other_w14_stage11 := by decide +kernel
private theorem rl_other_w14_stage11 : buildRInf 11 165 200 1 = rIL_other_w14_stage11 := by decide +kernel
private theorem other_w14_stage11_0 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w14_stage11 rIL_other_w14_stage11 165 26 105 0 0 = (103736, 1449203) := by decide +kernel
private theorem other_w14_stage11_1 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w14_stage11 rIL_other_w14_stage11 165 26 79 103736 1449203 = (287832, 6596462) := by decide +kernel
private theorem other_w14_stage11_2 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w14_stage11 rIL_other_w14_stage11 165 26 53 287832 6596462 = (360466, 10390803) := by decide +kernel
private theorem other_w14_stage11_3 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w14_stage11 rIL_other_w14_stage11 165 26 27 360466 10390803 = (362671, 10550991) := by decide +kernel
private theorem other_w14_stage11_4 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w14_stage11 rIL_other_w14_stage11 165 26 1 362671 10550991 = (362671, 10550991) := by decide +kernel
private theorem other_w14_stage11_5 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w14_stage11 rIL_other_w14_stage11 165 1 0 362671 10550991 = (362671, 10550991) := by decide +kernel
private theorem other_w14_stage11 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := by
  apply pluckerUGFast_of_chunk cMF_other_w14_stage11 root_other_w14_stage11 cm_other_w14_stage11 rl_other_w14_stage11
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage11_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage11_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage11_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage11_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w14_stage11_4]
  exact other_w14_stage11_5
theorem w14_stage11 : skewCheck 3101 3200 25000 11 ⟨61,83,24,24,10,4,121⟩ = true :=
  skewCheck_of_vals stats_w14_stage11 rank_w14_stage11 other_w14_stage11 ug_w14_stage11 (by decide +kernel)

theorem w14_window_dimensions : windowCheck win704014 = true :=
  windowCheck_of_rows (W := win704014) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w14_window_dimensions

end Koala7000.MiddleBanks
