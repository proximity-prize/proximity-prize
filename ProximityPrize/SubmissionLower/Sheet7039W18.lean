import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell18 : WindowCert :=
  { lo := 3201, hi := 3265
    ones := ![
    ⟨213, 290, 94, 94, 44, 3, 174017⟩,
    ⟨213, 290, 94, 94, 44, 3, 174017⟩,
    ⟨213, 290, 94, 94, 44, 3, 174017⟩,
    ⟨213, 290, 94, 94, 44, 3, 174017⟩,
    ⟨213, 290, 94, 94, 44, 3, 174017⟩,
    ⟨213, 290, 94, 94, 44, 3, 174017⟩,
    ⟨288, 391, 127, 127, 59, 7, 209594⟩,
    ⟨306, 416, 135, 135, 62, 8, 226695⟩,
    ⟨325, 442, 143, 143, 66, 9, 117583⟩,
    ⟨340, 463, 150, 150, 70, 3, 1581⟩]
    h0 := ⟨62, 84, 29, 28, 13, 1, 62⟩
    h1 := ⟨62, 84, 29, 28, 13, 1, 62⟩
    mI := 0
    skI := ⟨62, 203, 66, 66, 31, 168, 1⟩
    mT := 0
    skT := ⟨62, 203, 66, 66, 31, 168, 1⟩
    mU := 0
    skU := ⟨62, 203, 66, 66, 31, 168, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286]
private theorem hMF_o4 : cFastB 94 94 44 384 94 94 = 2295 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o4 : buildCMid 94 94 44 384 (nmin (290 + 1) 94) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 2295 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 290 94 94 44 = (559980, 93914460, 34050360) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 213 94 94 44 80 211 0 = 1209523 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 213 94 94 44 80 131 1209523 = 10009154 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 213 94 94 44 80 51 10009154 = 30350814 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 213 94 94 44 51 0 30350814 = 34452879 := by decide +kernel
private theorem hTR_o4 : triRankFastB 213 290 94 94 44 = 34452879 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 80 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 211 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 438 0 0 = (1603301, 11219080) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 398 1603301 11219080 = (11326291, 117821750) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 358 11326291 117821750 = (31110240, 479746234) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 318 31110240 479746234 = (49613436, 1256437055) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 278 49613436 1256437055 = (64718139, 2439833174) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 238 64718139 2439833174 = (76155239, 3788482074) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 198 76155239 3788482074 = (83920339, 5009250974) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 158 83920339 5009250974 = (88056094, 5817666225) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 118 88056094 5817666225 = (89237794, 6091839383) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 78 89237794 6091839383 = (89270314, 6100543461) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 38 89270314 6100543461 = (89270314, 6100543461) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 38 0 89270314 6100543461 = (89270314, 6100543461) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 290 94 94 44 384 3 = (89270314, 6100543461) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 94 + 384 = 40 + 438 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 438 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 398 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell18.lo cell18.hi 1 (cell18.ones 4) = true := by
  change rowCheck 3201 3265 1 ⟨213, 290, 94, 94, 44, 3, 174017⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076]
private theorem hMF_o6 : cFastB 127 127 59 518 127 127 = 4140 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem hML_o6 : buildCMid 127 127 59 518 (nmin (391 + 1) 127) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 4140 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 391 127 127 59 = (1359990, 307615800, 111772500) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 288 127 127 59 50 342 0 = 444373 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 288 127 127 59 50 292 444373 = 3229098 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 288 127 127 59 50 242 3229098 = 11000698 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 288 127 127 59 50 192 11000698 = 26425946 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 288 127 127 59 50 142 26425946 = 51591846 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 288 127 127 59 50 92 51591846 = 85635471 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 288 127 127 59 50 42 85635471 = 109993647 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 288 127 127 59 42 0 109993647 = 113400666 := by decide +kernel
private theorem hTR_o6 : triRankFastB 288 391 127 127 59 = 113400666 := by
  apply triRankFastB_of_chunk
  rw [show 391 + 1 = 50 + 342 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 342 = 50 + 292 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 292 = 50 + 242 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 242 = 50 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 192 = 50 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 142 = 50 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 92 = 50 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 617 0 0 = (794125, 7931451) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 589 794125 7931451 = (5686523, 70160047) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 561 5686523 70160047 = (18033106, 265351025) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 533 18033106 265351025 = (40626351, 695327417) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 505 40626351 695327417 = (74070811, 1477552081) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 477 74070811 1477552081 = (107929275, 2719898576) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 449 107929275 2719898576 = (139424952, 4504468543) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 421 139424952 4504468543 = (168015671, 6831391527) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 393 168015671 6831391527 = (193420644, 9593142619) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 365 193420644 9593142619 = (215580348, 12620401231) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 337 215580348 12620401231 = (234494292, 15731489827) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 309 234494292 15731489827 = (250162476, 18744645847) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 281 250162476 18744645847 = (262584900, 21478106731) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 253 262584900 21478106731 = (271761820, 23750177247) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 225 271761820 23750177247 = (277770039, 25401343617) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 197 277770039 25401343617 = (281001918, 26377528729) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 169 281001918 26377528729 = (282170897, 26763557498) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 141 282170897 26763557498 = (282296418, 26808611995) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 113 282296418 26808611995 = (282296418, 26808611995) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 85 282296418 26808611995 = (282296418, 26808611995) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 57 282296418 26808611995 = (282296418, 26808611995) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 29 282296418 26808611995 = (282296418, 26808611995) := by decide +kernel
private theorem hPK_o6_22 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 28 1 282296418 26808611995 = (282296418, 26808611995) := by decide +kernel
private theorem hPK_o6_23 : pluckerChunk 391 127 127 59 518 7 64 cML_o6 rIL_o6 4140 1 0 282296418 26808611995 = (282296418, 26808611995) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 391 127 127 59 518 7 = (282296418, 26808611995) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 127 + 518 = 28 + 617 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 617 = 28 + 589 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 589 = 28 + 561 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 561 = 28 + 533 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 533 = 28 + 505 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 505 = 28 + 477 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 477 = 28 + 449 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 449 = 28 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 421 = 28 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 393 = 28 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 365 = 28 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 337 = 28 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 309 = 28 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 281 = 28 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 253 = 28 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 225 = 28 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 197 = 28 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 169 = 28 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 141 = 28 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 113 = 28 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 85 = 28 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  rw [show 57 = 28 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_21]
  rw [show 29 = 28 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_22]
  exact hPK_o6_23
private theorem row_o6_ok : rowCheck cell18.lo cell18.hi 1 (cell18.ones 6) = true := by
  change rowCheck 3201 3265 1 ⟨288, 391, 127, 127, 59, 7, 209594⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2583, 2646, 2709, 2771, 2832, 2892, 2951, 3009, 3066, 3122, 3177, 3231, 3284, 3336, 3387, 3437, 3486, 3534, 3581, 3627, 3672, 3716, 3759, 3801, 3842, 3882, 3921, 3959, 3996, 4032, 4067, 4101, 4134, 4166, 4197, 4227, 4256, 4284, 4311, 4337, 4362, 4386, 4409, 4431, 4452, 4472, 4491, 4509, 4526, 4542, 4557, 4571, 4584, 4596, 4607, 4617, 4626, 4634, 4641, 4647, 4652, 4656, 4659, 4661]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653]
private theorem hMF_o7 : cFastB 135 135 62 551 135 135 = 4662 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4662 = 68 := by decide +kernel
private theorem hML_o7 : buildCMid 135 135 62 551 (nmin (416 + 1) 135) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4662 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 416 135 135 62 = (1629369, 392065653, 142262673) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 306 135 135 62 50 367 0 = 468028 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 306 135 135 62 50 317 468028 = 3368948 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 306 135 135 62 50 267 3368948 = 11498009 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 306 135 135 62 50 217 11498009 = 27701955 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 306 135 135 62 50 167 27701955 = 54462405 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 306 135 135 62 50 117 54462405 = 92596740 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 306 135 135 62 50 67 92596740 = 130649670 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 306 135 135 62 50 17 130649670 = 143799030 := by decide +kernel
private theorem hTR_o7_8 : triRankChunk 306 135 135 62 17 0 143799030 = 144083916 := by decide +kernel
private theorem hTR_o7 : triRankFastB 306 416 135 135 62 = 144083916 := by
  apply triRankFastB_of_chunk
  rw [show 416 + 1 = 50 + 367 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 367 = 50 + 317 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 317 = 50 + 267 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 267 = 50 + 217 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 217 = 50 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 167 = 50 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 117 = 50 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  rw [show 67 = 50 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_7]
  exact hTR_o7_8
private theorem hPK_o7_0 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 658 0 0 = (845365, 9288136) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 630 845365 9288136 = (6066539, 80901618) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 602 6066539 80901618 = (19282858, 302920347) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 574 19282858 302920347 = (43550223, 788477216) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 546 43550223 788477216 = (81057623, 1669579356) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 518 81057623 1669579356 = (122288879, 3073951332) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 490 122288879 3073951332 = (161078152, 5105992773) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 462 161078152 5105992773 = (196787282, 7806008687) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 434 196787282 7806008687 = (229005108, 11096502765) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 406 229005108 11096502765 = (257578828, 14809858047) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 378 257578828 14809858047 = (282497540, 18743576129) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 350 282497540 18743576129 = (303761244, 22692976563) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 322 303761244 22692976563 = (321369940, 26453378901) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 294 321369940 26453378901 = (335323628, 29820102695) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 266 335323628 29820102695 = (345623599, 32588835426) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 238 345623599 32588835426 = (352385060, 34590721644) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 210 352385060 34590721644 = (356069125, 35782282069) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 182 356069125 35782282069 = (357455090, 36269959117) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 154 357455090 36269959117 = (357629329, 36336355457) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 126 357629329 36336355457 = (357629329, 36336355457) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 98 357629329 36336355457 = (357629329, 36336355457) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 70 357629329 36336355457 = (357629329, 36336355457) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 42 357629329 36336355457 = (357629329, 36336355457) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 28 14 357629329 36336355457 = (357629329, 36336355457) := by decide +kernel
private theorem hPK_o7_24 : pluckerChunk 416 135 135 62 551 8 68 cML_o7 rIL_o7 4662 14 0 357629329 36336355457 = (357629329, 36336355457) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 416 135 135 62 551 8 = (357629329, 36336355457) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 135 + 551 = 28 + 658 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 658 = 28 + 630 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 630 = 28 + 602 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 602 = 28 + 574 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 574 = 28 + 546 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 546 = 28 + 518 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 518 = 28 + 490 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 490 = 28 + 462 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 462 = 28 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 434 = 28 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 406 = 28 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 378 = 28 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 350 = 28 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 322 = 28 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 294 = 28 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 266 = 28 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 238 = 28 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 210 = 28 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 182 = 28 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 154 = 28 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 126 = 28 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 98 = 28 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 70 = 28 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  rw [show 42 = 28 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_23]
  exact hPK_o7_24
private theorem row_o7_ok : rowCheck cell18.lo cell18.hi 1 (cell18.ones 7) = true := by
  change rowCheck 3201 3265 1 ⟨306, 416, 135, 135, 62, 8, 226695⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2345, 2412, 2479, 2546, 2613, 2680, 2747, 2814, 2881, 2948, 3015, 3081, 3146, 3210, 3273, 3335, 3396, 3456, 3515, 3573, 3630, 3686, 3741, 3795, 3848, 3900, 3951, 4001, 4050, 4098, 4145, 4191, 4236, 4280, 4323, 4365, 4406, 4446, 4485, 4523, 4560, 4596, 4631, 4665, 4698, 4730, 4761, 4791, 4820, 4848, 4875, 4901, 4926, 4950, 4973, 4995, 5016, 5036, 5055, 5073, 5090, 5106, 5121, 5135, 5148, 5160, 5171, 5181, 5190, 5198, 5205, 5211, 5216, 5220, 5223, 5225]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194]
private theorem hMF_o8 : cFastB 143 143 66 585 143 143 = 5226 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 5226 = 72 := by decide +kernel
private theorem hML_o8 : buildCMid 143 143 66 585 (nmin (442 + 1) 143) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 5226 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 442 143 143 66 = (1941459, 496167763, 179660701) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 325 143 143 66 50 393 0 = 492505 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 325 143 143 66 50 343 492505 = 3514088 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 325 143 143 66 50 293 3514088 = 12010935 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 325 143 143 66 50 243 12010935 = 29002131 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 325 143 143 66 50 193 29002131 = 57303131 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 325 143 143 66 50 143 57303131 = 98458206 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 325 143 143 66 50 93 98458206 = 147821481 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 325 143 143 66 50 43 147821481 = 178146353 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 325 143 143 66 43 0 178146353 = 182311118 := by decide +kernel
private theorem hTR_o8 : triRankFastB 325 442 143 143 66 = 182311118 := by
  apply triRankFastB_of_chunk
  rw [show 442 + 1 = 50 + 393 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 393 = 50 + 343 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 343 = 50 + 293 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 293 = 50 + 243 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 243 = 50 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 193 = 50 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 143 = 50 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 93 = 50 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 700 0 0 = (898740, 10772876) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 672 898740 10772876 = (6462389, 92629682) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 644 6462389 92629682 = (20584683, 343855255) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 616 20584683 343855255 = (46595923, 889785064) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 588 46595923 889785064 = (87250254, 1876897819) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 560 87250254 1876897819 = (136916175, 3455780037) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 532 136916175 3455780037 = (184201553, 5751833126) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 504 184201553 5751833126 = (228260941, 8845571021) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 476 228260941 8845571021 = (268553455, 12700687687) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 448 268553455 12700687687 = (304804729, 17165689113) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 420 304804729 17165689113 = (336959145, 22023892295) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 392 336959145 22023892295 = (365016377, 27045917765) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 364 365016377 27045917765 = (388976425, 32002323219) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 336 388976425 32002323219 = (408839289, 36663666353) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 308 408839289 36663666353 = (424604969, 40800504863) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 280 424604969 40800504863 = (436276594, 44184353793) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 252 436276594 44184353793 = (444006092, 46636278217) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 224 444006092 46636278217 = (448311470, 48120217226) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 196 448311470 48120217226 = (450026904, 48760499335) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 168 450026904 48760499335 = (450293898, 48868093972) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 140 450293898 48868093972 = (450293898, 48868093972) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 112 450293898 48868093972 = (450293898, 48868093972) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 84 450293898 48868093972 = (450293898, 48868093972) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 56 450293898 48868093972 = (450293898, 48868093972) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 28 450293898 48868093972 = (450293898, 48868093972) := by decide +kernel
private theorem hPK_o8_25 : pluckerChunk 442 143 143 66 585 9 72 cML_o8 rIL_o8 5226 28 0 450293898 48868093972 = (450293898, 48868093972) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 442 143 143 66 585 9 = (450293898, 48868093972) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 143 + 585 = 28 + 700 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 700 = 28 + 672 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 672 = 28 + 644 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 644 = 28 + 616 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 616 = 28 + 588 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 588 = 28 + 560 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 560 = 28 + 532 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 532 = 28 + 504 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 504 = 28 + 476 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 476 = 28 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 448 = 28 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 420 = 28 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 392 = 28 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 364 = 28 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 336 = 28 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 308 = 28 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 280 = 28 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 252 = 28 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 224 = 28 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 196 = 28 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 168 = 28 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 140 = 28 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 112 = 28 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 84 = 28 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  rw [show 56 = 28 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_24]
  exact hPK_o8_25
private theorem row_o8_ok : rowCheck cell18.lo cell18.hi 1 (cell18.ones 8) = true := by
  change rowCheck 3201 3265 1 ⟨325, 442, 143, 143, 66, 9, 117583⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2627, 2698, 2769, 2840, 2911, 2982, 3053, 3124, 3195, 3266, 3336, 3405, 3473, 3540, 3606, 3671, 3735, 3798, 3860, 3921, 3981, 4040, 4098, 4155, 4211, 4266, 4320, 4373, 4425, 4476, 4526, 4575, 4623, 4670, 4716, 4761, 4805, 4848, 4890, 4931, 4971, 5010, 5048, 5085, 5121, 5156, 5190, 5223, 5255, 5286, 5316, 5345, 5373, 5400, 5426, 5451, 5475, 5498, 5520, 5541, 5561, 5580, 5598, 5615, 5631, 5646, 5660, 5673, 5685, 5696, 5706, 5715, 5723, 5730, 5736, 5741, 5745, 5748, 5750]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812, 4882, 4952, 5023, 5094, 5166, 5238, 5311, 5384, 5458, 5532, 5607, 5682]
private theorem hMF_o9 : cFastB 150 150 70 613 150 150 = 5751 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 5751 = 75 := by decide +kernel
private theorem hML_o9 : buildCMid 150 150 70 613 (nmin (463 + 1) 150) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 5751 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 463 150 150 70 = (2237139, 599010741, 217326030) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 340 150 150 70 50 414 0 = 517731 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 340 150 150 70 50 364 517731 = 3655787 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 340 150 150 70 50 314 3655787 = 12494340 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 340 150 150 70 50 264 12494340 = 30199784 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 340 150 150 70 50 214 30199784 = 59831067 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 340 150 150 70 50 164 59831067 = 103400706 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 340 150 150 70 50 114 103400706 = 159509310 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 340 150 150 70 50 64 159509310 = 205900535 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 340 150 150 70 50 14 205900535 = 219111835 := by decide +kernel
private theorem hTR_o9_9 : triRankChunk 340 150 150 70 14 0 219111835 = 219296775 := by decide +kernel
private theorem hTR_o9 : triRankFastB 340 463 150 150 70 = 219296775 := by
  apply triRankFastB_of_chunk
  rw [show 463 + 1 = 50 + 414 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 414 = 50 + 364 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 364 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_8]
  exact hTR_o9_9
private theorem hPK_o9_0 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 735 0 0 = (956385, 5725091) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 707 956385 5725091 = (6889907, 57404687) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 679 6889907 57404687 = (21990654, 235295545) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 651 21990654 235295545 = (49885279, 652851625) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 623 49885279 652851625 = (93637001, 1450827391) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 595 93637001 1450827391 = (151359826, 2787933138) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 567 151359826 2787933138 = (208339017, 4815624483) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 539 208339017 4815624483 = (262491797, 7672061304) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 511 262491797 7672061304 = (313065059, 11442765514) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 483 313065059 11442765514 = (359475549, 16089327915) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 455 359475549 16089327915 = (401434540, 21444275264) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 427 401434540 21444275264 = (438885366, 27268672108) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 399 438885366 27268672108 = (471827408, 33310152280) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 371 471827408 33310152280 = (500260666, 39316223876) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 343 500260666 39316223876 = (524185140, 45034394992) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 315 524185140 45034394992 = (543600830, 50212173724) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 287 543600830 50212173724 = (558510831, 54598027618) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 259 558510831 54598027618 = (569028184, 57977842674) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 231 569028184 57977842674 = (575557917, 60253648274) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 203 575557917 60253648274 = (578813470, 61478902001) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 175 578813470 61478902001 = (579815611, 61885732790) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 147 579815611 61885732790 = (579874959, 61911627819) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 119 579874959 61911627819 = (579874959, 61911627819) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 91 579874959 61911627819 = (579874959, 61911627819) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 63 579874959 61911627819 = (579874959, 61911627819) := by decide +kernel
private theorem hPK_o9_25 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 35 579874959 61911627819 = (579874959, 61911627819) := by decide +kernel
private theorem hPK_o9_26 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 28 7 579874959 61911627819 = (579874959, 61911627819) := by decide +kernel
private theorem hPK_o9_27 : pluckerChunk 463 150 150 70 613 3 75 cML_o9 rIL_o9 5751 7 0 579874959 61911627819 = (579874959, 61911627819) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 463 150 150 70 613 3 = (579874959, 61911627819) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 150 + 613 = 28 + 735 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 735 = 28 + 707 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 707 = 28 + 679 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 679 = 28 + 651 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 651 = 28 + 623 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 623 = 28 + 595 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 595 = 28 + 567 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 567 = 28 + 539 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 539 = 28 + 511 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 511 = 28 + 483 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 483 = 28 + 455 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 455 = 28 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 427 = 28 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 399 = 28 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 371 = 28 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 343 = 28 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 315 = 28 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 287 = 28 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 259 = 28 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 231 = 28 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 203 = 28 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 175 = 28 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 147 = 28 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  rw [show 119 = 28 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_23]
  rw [show 91 = 28 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_24]
  rw [show 63 = 28 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_25]
  rw [show 35 = 28 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_26]
  exact hPK_o9_27
private theorem row_o9_ok : rowCheck cell18.lo cell18.hi 1 (cell18.ones 9) = true := by
  change rowCheck 3201 3265 1 ⟨340, 463, 150, 150, 70, 3, 1581⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222]
private theorem hMF_h0 : cFastB 29 28 13 113 28 29 = 237 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 237 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 29 28 13 113 (nmin (84 + 1) 28) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 237 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 29 28 13 = (16723, 818412, 309078) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 29 28 13 80 5 0 = 299735 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 29 28 13 5 0 299735 = 301800 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 29 28 13 = 301800 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 102 0 0 = (330254, 1951238) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 62 330254 1951238 = (716589, 12208895) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 22 716589 12208895 = (774179, 15526518) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 22 0 774179 15526518 = (774179, 15526518) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 29 28 13 113 1 = (774179, 15526518) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 29 + 113 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell18.lo cell18.hi 2 (cell18.h0) = true := by
  change rowCheck 3201 3265 2 ⟨62, 84, 29, 28, 13, 1, 62⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window18_ok : windowCheck cell18 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_z0 : cFastB 66 66 31 269 66 66 = 1152 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 66 66 31 269 (nmin (203 + 1) 66) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1152 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 295 0 0 = (1079701, 8647749) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 255 1079701 8647749 = (6851163, 83933523) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 215 6851163 83933523 = (13088813, 301412801) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 175 13088813 301412801 = (17551493, 625344281) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 135 17551493 625344281 = (20170973, 917374961) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 95 20170973 917374961 = (21050048, 1047351493) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 55 21050048 1047351493 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 15 21085280 1053709567 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 15 0 21085280 1053709567 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 203 66 66 31 269 4 = (21085280, 1053709567) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 66 + 269 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_v0 : cFastB 66 66 31 269 66 66 = 1152 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 66 66 31 269 (nmin (203 + 1) 66) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 59 1152 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 203 66 66 31 = (196992, 23133792, 8398608) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 149 66 66 31 80 124 0 = 883101 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 149 66 66 31 80 44 883101 = 6762717 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 149 66 66 31 44 0 6762717 = 8482467 := by decide +kernel
private theorem hTR_v0 : triRankFastB 149 203 66 66 31 = 8482467 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 295 0 0 = (752451, 47423409) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 255 752451 47423409 = (4501516, 307876006) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 215 4501516 307876006 = (7732796, 630172886) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 175 7732796 630172886 = (9124972, 822648280) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 135 9124972 822648280 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 95 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 55 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 15 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 15 0 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 203 66 66 31 269 59 = (9228988, 840615098) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 66 + 269 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof18stage0 :
    skewCheck cell18.lo cell18.hi 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true := by
  change skewCheck 3201 3265 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem hMF_z1 : cFastB 63 63 29 258 63 63 = 1050 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_z1 : buildCMid 63 63 29 258 (nmin (195 + 1) 63) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 9 1050 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 281 0 0 = (1002351, 13042797) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 241 1002351 13042797 = (6063900, 110286181) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 201 6063900 110286181 = (10959076, 340120493) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 161 10959076 340120493 = (14183476, 617718993) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 121 14183476 617718993 = (15730262, 810054053) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 81 15730262 810054053 = (15960131, 846384373) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 41 15960131 846384373 = (15960131, 846384373) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 40 1 15960131 846384373 = (15960131, 846384373) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 195 63 63 29 258 9 32 cML_z1 rIL_z1 1050 1 0 15960131 846384373 = (15960131, 846384373) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 195 63 63 29 258 9 = (15960131, 846384373) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 63 + 258 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  exact hPK_z1_8
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v1 : cFastB 63 63 29 258 63 63 = 1050 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_v1 : buildCMid 63 63 29 258 (nmin (195 + 1) 63) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 1050 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 195 63 63 29 = (172725, 19468225, 7020160) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 143 63 63 29 80 116 0 = 830691 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 143 63 63 29 80 36 830691 = 6160773 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 143 63 63 29 36 0 6160773 = 7139450 := by decide +kernel
private theorem hTR_v1 : triRankFastB 143 195 63 63 29 = 7139450 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 281 0 0 = (823851, 35442657) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 241 823851 35442657 = (4812606, 236640292) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 201 4812606 236640292 = (8212166, 517181352) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 161 8212166 517181352 = (9931742, 726127514) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 121 9931742 726127514 = (10202773, 768459828) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 81 10202773 768459828 = (10202773, 768459828) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 41 10202773 768459828 = (10202773, 768459828) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 40 1 10202773 768459828 = (10202773, 768459828) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 195 63 63 29 258 39 32 cML_v1 rIL_v1 1050 1 0 10202773 768459828 = (10202773, 768459828) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 195 63 63 29 258 39 = (10202773, 768459828) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 63 + 258 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  exact hPK_v1_8

theorem proof18stage1 :
    skewCheck cell18.lo cell18.hi 25000 9 ⟨143, 195, 63, 63, 29, 39, 119⟩ = true := by
  change skewCheck 3201 3265 25000 9 ⟨143, 195, 63, 63, 29, 39, 119⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489]
private theorem hMF_z2 : cFastB 43 43 20 176 43 43 = 504 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_z2 : buildCMid 43 43 20 176 (nmin (133 + 1) 43) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 6 504 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 133 43 43 20 176 6 22 cML_z2 rIL_z2 504 40 179 0 0 = (651301, 6534743) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 133 43 43 20 176 6 22 cML_z2 rIL_z2 504 40 139 651301 6534743 = (2396891, 49057577) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 133 43 43 20 176 6 22 cML_z2 rIL_z2 504 40 99 2396891 49057577 = (3372171, 108972217) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 133 43 43 20 176 6 22 cML_z2 rIL_z2 504 40 59 3372171 108972217 = (3594696, 130210448) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 133 43 43 20 176 6 22 cML_z2 rIL_z2 504 40 19 3594696 130210448 = (3594711, 130212413) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 133 43 43 20 176 6 22 cML_z2 rIL_z2 504 19 0 3594711 130212413 = (3594711, 130212413) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 133 43 43 20 176 6 = (3594711, 130212413) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 43 + 176 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  exact hPK_z2_5
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem hMF_v2 : cFastB 43 43 20 176 43 43 = 504 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_v2 : buildCMid 43 43 20 176 (nmin (133 + 1) 43) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 29 504 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 133 43 43 20 = (56700, 4358760, 1570170) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 98 43 43 20 80 54 0 = 604905 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 98 43 43 20 54 0 604905 = 1621305 := by decide +kernel
private theorem hTR_v2 : triRankFastB 98 133 43 43 20 = 1621305 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  exact hTR_v2_1
private theorem hPK_v2_0 : pluckerChunk 133 43 43 20 176 29 22 cML_v2 rIL_v2 504 40 179 0 0 = (514451, 17002319) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 133 43 43 20 176 29 22 cML_v2 rIL_v2 504 40 139 514451 17002319 = (1739000, 77869781) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 133 43 43 20 176 29 22 cML_v2 rIL_v2 504 40 99 1739000 77869781 = (2171936, 115197090) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 133 43 43 20 176 29 22 cML_v2 rIL_v2 504 40 59 2171936 115197090 = (2177611, 115873291) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 133 43 43 20 176 29 22 cML_v2 rIL_v2 504 40 19 2177611 115873291 = (2177611, 115873291) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 133 43 43 20 176 29 22 cML_v2 rIL_v2 504 19 0 2177611 115873291 = (2177611, 115873291) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 133 43 43 20 176 29 = (2177611, 115873291) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 43 + 176 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  exact hPK_v2_5

theorem proof18stage2 :
    skewCheck cell18.lo cell18.hi 25000 6 ⟨98, 133, 43, 43, 20, 29, 119⟩ = true := by
  change skewCheck 3201 3265 25000 6 ⟨98, 133, 43, 43, 20, 29, 119⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem hMF_z3 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z3 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 16 924 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 40 264 0 0 = (907151, 18157830) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 40 224 907151 18157830 = (5077107, 136191260) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 40 184 5077107 136191260 = (8588786, 351834106) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 40 144 8588786 351834106 = (10622066, 556427266) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 40 104 10622066 556427266 = (11226206, 639220840) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 40 64 11226206 639220840 = (11232016, 640220377) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 40 24 11232016 640220377 = (11232016, 640220377) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 186 59 59 27 245 16 30 cML_z3 rIL_z3 924 24 0 11232016 640220377 = (11232016, 640220377) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 186 59 59 27 245 16 = (11232016, 640220377) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906]
private theorem hMF_v3 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v3 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 24 924 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 186 59 59 27 = (145530, 15608824, 5538218) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 137 59 59 27 80 107 0 = 775054 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 137 59 59 27 80 27 775054 = 5388670 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 137 59 59 27 27 0 5388670 = 5818015 := by decide +kernel
private theorem hTR_v3 : triRankFastB 137 186 59 59 27 = 5818015 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 40 264 0 0 = (859551, 24083526) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 40 224 859551 24083526 = (4756686, 167542347) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 40 184 4756686 167542347 = (7922326, 391587787) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 40 144 7922326 391587787 = (9609566, 576900406) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 40 104 9609566 576900406 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 40 64 9947337 625797488 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 40 24 9947337 625797488 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 186 59 59 27 245 24 30 cML_v3 rIL_v3 924 24 0 9947337 625797488 = (9947337, 625797488) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 186 59 59 27 245 24 = (9947337, 625797488) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof18stage3 :
    skewCheck cell18.lo cell18.hi 25000 16 ⟨137, 186, 59, 59, 27, 24, 121⟩ = true := by
  change skewCheck 3201 3265 25000 16 ⟨137, 186, 59, 59, 27, 24, 121⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663]
private theorem hMF_z4 : cFastB 50 50 23 206 50 50 = 672 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 50 50 23 206 (nmin (156 + 1) 50) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 17 672 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 156 50 50 23 206 17 25 cML_z4 rIL_z4 672 40 216 0 0 = (722701, 15196522) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 156 50 50 23 206 17 25 cML_z4 rIL_z4 672 40 176 722701 15196522 = (3234138, 99628306) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 156 50 50 23 206 17 25 cML_z4 rIL_z4 672 40 136 3234138 99628306 = (4835098, 212748146) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 156 50 50 23 206 17 25 cML_z4 rIL_z4 672 40 96 4835098 212748146 = (5373008, 270506609) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 156 50 50 23 206 17 25 cML_z4 rIL_z4 672 40 56 5373008 270506609 = (5380662, 271585997) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 156 50 50 23 206 17 25 cML_z4 rIL_z4 672 40 16 5380662 271585997 = (5380662, 271585997) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 156 50 50 23 206 17 25 cML_z4 rIL_z4 672 16 0 5380662 271585997 = (5380662, 271585997) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 156 50 50 23 206 17 = (5380662, 271585997) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663]
private theorem hMF_v4 : cFastB 50 50 23 206 50 50 = 672 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 50 50 23 206 (nmin (156 + 1) 50) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 17 672 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 156 50 50 23 = (88704, 7989688, 2858048) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 115 50 50 23 80 77 0 = 686244 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 115 50 50 23 77 0 686244 = 2978601 := by decide +kernel
private theorem hTR_v4 : triRankFastB 115 156 50 50 23 = 2978601 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 156 50 50 23 206 17 25 cML_v4 rIL_v4 672 40 216 0 0 = (722701, 15196522) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 156 50 50 23 206 17 25 cML_v4 rIL_v4 672 40 176 722701 15196522 = (3234138, 99628306) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 156 50 50 23 206 17 25 cML_v4 rIL_v4 672 40 136 3234138 99628306 = (4835098, 212748146) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 156 50 50 23 206 17 25 cML_v4 rIL_v4 672 40 96 4835098 212748146 = (5373008, 270506609) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 156 50 50 23 206 17 25 cML_v4 rIL_v4 672 40 56 5373008 270506609 = (5380662, 271585997) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 156 50 50 23 206 17 25 cML_v4 rIL_v4 672 40 16 5380662 271585997 = (5380662, 271585997) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 156 50 50 23 206 17 25 cML_v4 rIL_v4 672 16 0 5380662 271585997 = (5380662, 271585997) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 156 50 50 23 206 17 = (5380662, 271585997) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof18stage4 :
    skewCheck cell18.lo cell18.hi 25000 17 ⟨115, 156, 50, 50, 23, 17, 119⟩ = true := by
  change skewCheck 3201 3265 25000 17 ⟨115, 156, 50, 50, 23, 17, 119⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 423, 440, 456, 471, 485, 498, 510, 521, 531, 540, 548, 555, 561, 566, 570, 573, 575]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565]
private theorem hMF_z5 : cFastB 48 48 17 206 48 48 = 576 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 576 = 24 := by decide +kernel
private theorem hML_z5 : buildCMid 48 48 17 206 (nmin (158 + 1) 48) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 17 576 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 158 48 48 17 206 17 24 cML_z5 rIL_z5 576 40 214 0 0 = (732935, 15425793) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 158 48 48 17 206 17 24 cML_z5 rIL_z5 576 40 174 732935 15425793 = (2950622, 94204341) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 158 48 48 17 206 17 24 cML_z5 rIL_z5 576 40 134 2950622 94204341 = (4329582, 195495861) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 158 48 48 17 206 17 24 cML_z5 rIL_z5 576 40 94 4329582 195495861 = (4795087, 246834962) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 158 48 48 17 206 17 24 cML_z5 rIL_z5 576 40 54 4795087 246834962 = (4800772, 247654818) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 158 48 48 17 206 17 24 cML_z5 rIL_z5 576 40 14 4800772 247654818 = (4800772, 247654818) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 158 48 48 17 206 17 24 cML_z5 rIL_z5 576 14 0 4800772 247654818 = (4800772, 247654818) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 158 48 48 17 206 17 = (4800772, 247654818) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 423, 440, 456, 471, 485, 498, 510, 521, 531, 540, 548, 555, 561, 566, 570, 573, 575]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem hMF_v5 : cFastB 48 48 17 206 48 48 = 576 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 576 = 24 := by decide +kernel
private theorem hML_v5 : buildCMid 48 48 17 206 (nmin (158 + 1) 48) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 14 576 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 158 48 48 17 = (77760, 7043856, 2331777) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 116 48 48 17 80 79 0 = 556067 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 116 48 48 17 79 0 556067 = 2647896 := by decide +kernel
private theorem hTR_v5 : triRankFastB 116 158 48 48 17 = 2647896 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 158 48 48 17 206 14 24 cML_v5 rIL_v5 576 40 214 0 0 = (750746, 13547463) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 158 48 48 17 206 14 24 cML_v5 rIL_v5 576 40 174 750746 13547463 = (3043402, 87414469) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 158 48 48 17 206 14 24 cML_v5 rIL_v5 576 40 134 3043402 87414469 = (4503282, 189587629) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 158 48 48 17 206 14 24 cML_v5 rIL_v5 576 40 94 4503282 189587629 = (5045658, 247768265) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 158 48 48 17 206 14 24 cML_v5 rIL_v5 576 40 54 5045658 247768265 = (5060477, 249845417) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 158 48 48 17 206 14 24 cML_v5 rIL_v5 576 40 14 5060477 249845417 = (5060477, 249845417) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 158 48 48 17 206 14 24 cML_v5 rIL_v5 576 14 0 5060477 249845417 = (5060477, 249845417) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 158 48 48 17 206 14 = (5060477, 249845417) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof18stage5 :
    skewCheck cell18.lo cell18.hi 25000 17 ⟨116, 158, 48, 48, 17, 14, 119⟩ = true := by
  change skewCheck 3201 3265 25000 17 ⟨116, 158, 48, 48, 17, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem hMF_z6 : cFastB 43 43 15 185 43 43 = 464 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem hML_z6 : buildCMid 43 43 15 185 (nmin (142 + 1) 43) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 15 464 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 188 0 0 = (643331, 12308990) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 148 643331 12308990 = (2189781, 68910536) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 108 2189781 68910536 = (3005381, 130174536) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 68 3005381 130174536 = (3147429, 145579311) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 28 3147429 145579311 = (3147429, 145579311) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 28 0 3147429 145579311 = (3147429, 145579311) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 142 43 43 15 185 15 = (3147429, 145579311) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem hMF_v6 : cFastB 43 43 15 185 43 43 = 464 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem hML_v6 : buildCMid 43 43 15 185 (nmin (142 + 1) 43) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 13 464 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 142 43 43 15 = (56376, 4587568, 1509944) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 104 43 43 15 80 63 0 = 498442 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 104 43 43 15 63 0 498442 = 1718299 := by decide +kernel
private theorem hTR_v6 : triRankFastB 104 142 43 43 15 = 1718299 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 188 0 0 = (655091, 11223106) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 148 655091 11223106 = (2243341, 65817144) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 108 2243341 65817144 = (3102141, 128397144) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 68 3102141 128397144 = (3272159, 146527336) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 28 3272159 146527336 = (3272159, 146527336) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 28 0 3272159 146527336 = (3272159, 146527336) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 142 43 43 15 185 13 = (3272159, 146527336) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof18stage6 :
    skewCheck cell18.lo cell18.hi 25000 15 ⟨104, 142, 43, 43, 15, 13, 121⟩ = true := by
  change skewCheck 3201 3265 25000 15 ⟨104, 142, 43, 43, 15, 13, 121⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_z7 : cFastB 37 37 14 159 37 37 = 360 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_z7 : buildCMid 37 37 14 159 (nmin (122 + 1) 37) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 14 360 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 122 37 37 14 159 14 18 cML_z7 rIL_z7 360 40 156 0 0 = (522365, 9574932) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 122 37 37 14 159 14 18 cML_z7 rIL_z7 360 40 116 522365 9574932 = (1426934, 45629548) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 122 37 37 14 159 14 18 cML_z7 rIL_z7 360 40 76 1426934 45629548 = (1756830, 70938422) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 122 37 37 14 159 14 18 cML_z7 rIL_z7 360 40 36 1756830 70938422 = (1762199, 71521183) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 122 37 37 14 159 14 18 cML_z7 rIL_z7 360 36 0 1762199 71521183 = (1762199, 71521183) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 122 37 37 14 159 14 = (1762199, 71521183) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 37 + 159 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  exact hPK_z7_4
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354]
private theorem hMF_v7 : cFastB 37 37 14 159 37 37 = 360 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_v7 : buildCMid 37 37 14 159 (nmin (122 + 1) 37) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 11 360 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 122 37 37 14 = (37620, 2630820, 876820) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 89 37 37 14 80 43 0 = 446330 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 89 37 37 14 43 0 446330 = 976490 := by decide +kernel
private theorem hTR_v7 : triRankFastB 89 122 37 37 14 = 976490 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 122 37 37 14 159 11 18 cML_v7 rIL_v7 360 40 156 0 0 = (539787, 8266755) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 122 37 37 14 159 11 18 cML_v7 rIL_v7 360 40 116 539787 8266755 = (1494078, 43077433) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 122 37 37 14 159 11 18 cML_v7 rIL_v7 360 40 76 1494078 43077433 = (1873128, 71039690) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 122 37 37 14 159 11 18 cML_v7 rIL_v7 360 40 36 1873128 71039690 = (1885943, 72384536) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 122 37 37 14 159 11 18 cML_v7 rIL_v7 360 36 0 1885943 72384536 = (1885943, 72384536) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 122 37 37 14 159 11 = (1885943, 72384536) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 37 + 159 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  exact hPK_v7_4

theorem proof18stage7 :
    skewCheck cell18.lo cell18.hi 25000 14 ⟨89, 122, 37, 37, 14, 11, 119⟩ = true := by
  change skewCheck 3201 3265 25000 14 ⟨89, 122, 37, 37, 14, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_z8 : cFastB 35 35 12 151 35 35 = 312 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_z8 : buildCMid 35 35 12 151 (nmin (116 + 1) 35) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 12 312 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 116 35 35 12 151 12 17 cML_z8 rIL_z8 312 40 146 0 0 = (475586, 7965989) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 116 35 35 12 151 12 17 cML_z8 rIL_z8 312 40 106 475586 7965989 = (1198371, 36579981) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 116 35 35 12 151 12 17 cML_z8 rIL_z8 312 40 66 1198371 36579981 = (1426062, 53761069) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 116 35 35 12 151 12 17 cML_z8 rIL_z8 312 40 26 1426062 53761069 = (1426766, 53837459) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 116 35 35 12 151 12 17 cML_z8 rIL_z8 312 26 0 1426766 53837459 = (1426766, 53837459) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 116 35 35 12 151 12 = (1426766, 53837459) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 35 + 151 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  exact hPK_z8_4
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297]
private theorem hMF_v8 : cFastB 35 35 12 151 35 35 = 312 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_v8 : buildCMid 35 35 12 151 (nmin (116 + 1) 35) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 10 312 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 116 35 35 12 = (31044, 2062528, 673998) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 85 35 35 12 80 37 0 = 411908 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 85 35 35 12 37 0 411908 = 775960 := by decide +kernel
private theorem hTR_v8 : triRankFastB 85 116 35 35 12 = 775960 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 116 35 35 12 151 10 17 cML_v8 rIL_v8 312 40 146 0 0 = (486780, 7165832) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 116 35 35 12 151 10 17 cML_v8 rIL_v8 312 40 106 486780 7165832 = (1239021, 35212068) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 116 35 35 12 151 10 17 cML_v8 rIL_v8 312 40 66 1239021 35212068 = (1494577, 54021203) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 116 35 35 12 151 10 17 cML_v8 rIL_v8 312 40 26 1494577 54021203 = (1496835, 54259474) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 116 35 35 12 151 10 17 cML_v8 rIL_v8 312 26 0 1496835 54259474 = (1496835, 54259474) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 116 35 35 12 151 10 = (1496835, 54259474) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 35 + 151 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  exact hPK_v8_4

theorem proof18stage8 :
    skewCheck cell18.lo cell18.hi 25000 12 ⟨85, 116, 35, 35, 12, 10, 118⟩ = true := by
  change skewCheck 3201 3265 25000 12 ⟨85, 116, 35, 35, 12, 10, 118⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279]
private theorem hMF_z9 : cFastB 33 33 13 141 33 33 = 294 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 294 = 17 := by decide +kernel
private theorem hML_z9 : buildCMid 33 33 13 141 (nmin (108 + 1) 33) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 13 294 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 108 33 33 13 141 13 17 cML_z9 rIL_z9 294 40 134 0 0 = (421600, 7594397) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 108 33 33 13 141 13 17 cML_z9 rIL_z9 294 40 94 421600 7594397 = (990320, 31300697) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 108 33 33 13 141 13 17 cML_z9 rIL_z9 294 40 54 990320 31300697 = (1112005, 40437253) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 108 33 33 13 141 13 17 cML_z9 rIL_z9 294 40 14 1112005 40437253 = (1112005, 40437253) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 108 33 33 13 141 13 17 cML_z9 rIL_z9 294 14 0 1112005 40437253 = (1112005, 40437253) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 108 33 33 13 141 13 = (1112005, 40437253) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 33 + 141 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285]
private theorem hMF_v9 : cFastB 33 33 13 141 33 33 = 294 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 294 = 17 := by decide +kernel
private theorem hML_v9 : buildCMid 33 33 13 141 (nmin (108 + 1) 33) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 9 294 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 108 33 33 13 = (27195, 1685110, 567840) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 79 33 33 13 80 29 0 = 411340 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 79 33 33 13 29 0 411340 = 628660 := by decide +kernel
private theorem hTR_v9 : triRankFastB 79 108 33 33 13 = 628660 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 108 33 33 13 141 9 17 cML_v9 rIL_v9 294 40 134 0 0 = (444029, 6176728) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 108 33 33 13 141 9 17 cML_v9 rIL_v9 294 40 94 444029 6176728 = (1067806, 29361005) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 108 33 33 13 141 9 17 cML_v9 rIL_v9 294 40 54 1067806 29361005 = (1232686, 41184446) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 108 33 33 13 141 9 17 cML_v9 rIL_v9 294 40 14 1232686 41184446 = (1232695, 41185405) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 108 33 33 13 141 9 17 cML_v9 rIL_v9 294 14 0 1232695 41185405 = (1232695, 41185405) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 108 33 33 13 141 9 = (1232695, 41185405) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 33 + 141 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof18stage9 :
    skewCheck cell18.lo cell18.hi 25000 13 ⟨79, 108, 33, 33, 13, 9, 118⟩ = true := by
  change skewCheck 3201 3265 25000 13 ⟨79, 108, 33, 33, 13, 9, 118⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

private def cML_z10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_z10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem hMF_z10 : cFastB 29 29 12 125 29 29 = 234 := by decide +kernel
private theorem hsB_z10 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_z10 : buildCMid 29 29 12 125 (nmin (96 + 1) 29) 0 = cML_z10 := by decide +kernel
private theorem hRL_z10 : buildRInf 12 234 200 1 = rIL_z10 := by decide +kernel
private theorem hPK_z10_0 : pluckerChunk 96 29 29 12 125 12 15 cML_z10 rIL_z10 234 40 114 0 0 = (326188, 5885497) := by decide +kernel
private theorem hPK_z10_1 : pluckerChunk 96 29 29 12 125 12 15 cML_z10 rIL_z10 234 40 74 326188 5885497 = (662028, 20399077) := by decide +kernel
private theorem hPK_z10_2 : pluckerChunk 96 29 29 12 125 12 15 cML_z10 rIL_z10 234 40 34 662028 20399077 = (693678, 22736424) := by decide +kernel
private theorem hPK_z10_3 : pluckerChunk 96 29 29 12 125 12 15 cML_z10 rIL_z10 234 34 0 693678 22736424 = (693678, 22736424) := by decide +kernel
private theorem hPK_z10 : pluckerUGFast 96 29 29 12 125 12 = (693678, 22736424) := by
  apply pluckerUGFast_of_chunk hMF_z10 hsB_z10 hML_z10 hRL_z10
  rw [show 29 + 125 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_2]
  exact hPK_z10_3
private def cML_v10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_v10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem hMF_v10 : cFastB 29 29 12 125 29 29 = 234 := by decide +kernel
private theorem hsB_v10 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_v10 : buildCMid 29 29 12 125 (nmin (96 + 1) 29) 0 = cML_v10 := by decide +kernel
private theorem hRL_v10 : buildRInf 7 234 200 1 = rIL_v10 := by decide +kernel
private theorem hTS_v10 : triStatsFast 96 29 29 12 = (19305, 1061814, 356148) := by decide +kernel
private theorem hTR_v10_0 : triRankChunk 70 29 29 12 80 17 0 = 339894 := by decide +kernel
private theorem hTR_v10_1 : triRankChunk 70 29 29 12 17 0 339894 = 395001 := by decide +kernel
private theorem hTR_v10 : triRankFastB 70 96 29 29 12 = 395001 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_0]
  exact hTR_v10_1
private theorem hPK_v10_0 : pluckerChunk 96 29 29 12 125 7 15 cML_v10 rIL_v10 234 40 114 0 0 = (352370, 4501279) := by decide +kernel
private theorem hPK_v10_1 : pluckerChunk 96 29 29 12 125 7 15 cML_v10 rIL_v10 234 40 74 352370 4501279 = (744049, 19246666) := by decide +kernel
private theorem hPK_v10_2 : pluckerChunk 96 29 29 12 125 7 15 cML_v10 rIL_v10 234 40 34 744049 19246666 = (802899, 23325327) := by decide +kernel
private theorem hPK_v10_3 : pluckerChunk 96 29 29 12 125 7 15 cML_v10 rIL_v10 234 34 0 802899 23325327 = (802899, 23325327) := by decide +kernel
private theorem hPK_v10 : pluckerUGFast 96 29 29 12 125 7 = (802899, 23325327) := by
  apply pluckerUGFast_of_chunk hMF_v10 hsB_v10 hML_v10 hRL_v10
  rw [show 29 + 125 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_2]
  exact hPK_v10_3

theorem proof18stage10 :
    skewCheck cell18.lo cell18.hi 25000 12 ⟨70, 96, 29, 29, 12, 7, 118⟩ = true := by
  change skewCheck 3201 3265 25000 12 ⟨70, 96, 29, 29, 12, 7, 118⟩ = true
  exact skewCheck_of_vals hTS_v10 hTR_v10 hPK_z10 hPK_v10 (by decide +kernel)

end Koala7039
