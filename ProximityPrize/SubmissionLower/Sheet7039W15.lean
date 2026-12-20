import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell15 : WindowCert :=
  { lo := 3201, hi := 3280
    ones := ![
    ⟨191, 260, 83, 83, 39, 2, 220180⟩,
    ⟨191, 260, 83, 83, 39, 2, 220180⟩,
    ⟨191, 260, 83, 83, 39, 2, 220180⟩,
    ⟨191, 260, 83, 83, 39, 2, 220180⟩,
    ⟨191, 260, 83, 83, 39, 2, 220180⟩,
    ⟨191, 260, 83, 83, 39, 2, 220180⟩,
    ⟨282, 383, 124, 124, 58, 7, 292824⟩,
    ⟨300, 408, 132, 132, 61, 8, 176115⟩,
    ⟨300, 408, 132, 132, 61, 8, 176115⟩,
    ⟨310, 421, 139, 139, 65, 3, 1594⟩]
    h0 := ⟨64, 86, 30, 30, 14, 1, 61⟩
    h1 := ⟨64, 86, 30, 30, 14, 1, 61⟩
    mI := 0
    skI := ⟨64, 202, 69, 69, 32, 188, 1⟩
    mT := 0
    skT := ⟨64, 202, 69, 69, 32, 188, 1⟩
    mU := 0
    skU := ⟨64, 202, 69, 69, 32, 188, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797, 1799]
private def rIL_o4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797]
private theorem hMF_o4 : cFastB 83 83 39 343 83 83 = 1800 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1800 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 83 83 39 343 (nmin (260 + 1) 83) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 2 1800 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 260 83 83 39 = (395100, 59289600, 21217780) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 191 83 83 39 80 181 0 = 1040190 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 191 83 83 39 80 101 1040190 = 8723620 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 191 83 83 39 80 21 8723620 = 21562424 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 191 83 83 39 21 0 21562424 = 21874120 := by decide +kernel
private theorem hTR_o4 : triRankFastB 191 260 83 83 39 = 21874120 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 386 0 0 = (1430751, 8585148) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 346 1430751 8585148 = (10018391, 94333178) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 306 10018391 94333178 = (24306704, 387304519) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 266 24306704 387304519 = (36483193, 990432317) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 226 36483193 990432317 = (45841553, 1815453877) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 186 45841553 1815453877 = (52319913, 2641784237) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 146 52319913 2641784237 = (55926929, 3240658111) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 106 55926929 3240658111 = (57038299, 3465562488) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 66 57038299 3465562488 = (57077794, 3474907218) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 40 26 57077794 3474907218 = (57077794, 3474907218) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 260 83 83 39 343 2 42 cML_o4 rIL_o4 1800 26 0 57077794 3474907218 = (57077794, 3474907218) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 260 83 83 39 343 2 = (57077794, 3474907218) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 83 + 343 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 4) = true := by
  change rowCheck 3201 3280 1 ⟨191, 260, 83, 83, 39, 2, 220180⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1829, 1888, 1947, 2006, 2065, 2124, 2183, 2242, 2300, 2357, 2413, 2468, 2522, 2575, 2627, 2678, 2728, 2777, 2825, 2872, 2918, 2963, 3007, 3050, 3092, 3133, 3173, 3212, 3250, 3287, 3323, 3358, 3392, 3425, 3457, 3488, 3518, 3547, 3575, 3602, 3628, 3653, 3677, 3700, 3722, 3743, 3763, 3782, 3800, 3817, 3833, 3848, 3862, 3875, 3887, 3898, 3908, 3917, 3925, 3932, 3938, 3943, 3947, 3950, 3952]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948]
private theorem hMF_o6 : cFastB 124 124 58 507 124 124 = 3953 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3953 = 62 := by decide +kernel
private theorem hML_o6 : buildCMid 124 124 58 507 (nmin (383 + 1) 124) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 3953 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 383 124 124 58 = (1272866, 281900289, 102187174) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 282 124 124 58 50 334 0 = 421812 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 282 124 124 58 50 284 421812 = 3118312 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 282 124 124 58 50 234 3118312 = 10677312 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 282 124 124 58 50 184 10677312 = 25696012 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 282 124 124 58 50 134 25696012 = 50113662 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 282 124 124 58 50 84 50113662 = 82244827 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 282 124 124 58 50 34 82244827 = 102100945 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 282 124 124 58 34 0 102100945 = 103937710 := by decide +kernel
private theorem hTR_o6 : triRankFastB 282 383 124 124 58 = 103937710 := by
  apply triRankFastB_of_chunk
  rw [show 383 + 1 = 50 + 334 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 334 = 50 + 284 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 284 = 50 + 234 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 234 = 50 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 184 = 50 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 134 = 50 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 84 = 50 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 603 0 0 = (777045, 7761011) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 575 777045 7761011 = (5559851, 68601703) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 547 5559851 68601703 = (17616522, 259255537) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 519 17616522 259255537 = (39651727, 678794225) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 491 39651727 678794225 = (71458777, 1440269597) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 463 71458777 1440269597 = (102877932, 2645095024) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 435 102877932 2645095024 = (131946274, 4365089183) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 407 131946274 4365089183 = (158173335, 6582225548) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 379 158173335 6582225548 = (181334416, 9178653793) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 351 181334416 9178653793 = (201396374, 11987396303) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 323 201396374 11987396303 = (218359180, 14834905261) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 295 218359180 14834905261 = (232222834, 17547628155) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 267 232222834 17547628155 = (242987336, 19952012473) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 239 242987336 19952012473 = (250656572, 21875543013) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 211 250656572 21875543013 = (255379325, 23188314838) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 183 255379325 23188314838 = (257644826, 23880066720) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 155 257644826 23880066720 = (258254323, 24083590110) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 127 258254323 24083590110 = (258272436, 24090175051) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 99 258272436 24090175051 = (258272436, 24090175051) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 71 258272436 24090175051 = (258272436, 24090175051) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 43 258272436 24090175051 = (258272436, 24090175051) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 28 15 258272436 24090175051 = (258272436, 24090175051) := by decide +kernel
private theorem hPK_o6_22 : pluckerChunk 383 124 124 58 507 7 62 cML_o6 rIL_o6 3953 15 0 258272436 24090175051 = (258272436, 24090175051) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 383 124 124 58 507 7 = (258272436, 24090175051) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 124 + 507 = 28 + 603 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 603 = 28 + 575 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 575 = 28 + 547 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 547 = 28 + 519 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 519 = 28 + 491 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 491 = 28 + 463 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 463 = 28 + 435 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 435 = 28 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 407 = 28 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 379 = 28 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 351 = 28 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 323 = 28 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 295 = 28 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 267 = 28 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 239 = 28 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 211 = 28 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 183 = 28 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 155 = 28 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 127 = 28 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 99 = 28 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 71 = 28 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  rw [show 43 = 28 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_21]
  exact hPK_o6_22
private theorem row_o6_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 6) = true := by
  change rowCheck 3201 3280 1 ⟨282, 383, 124, 124, 58, 7, 292824⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2511, 2573, 2634, 2694, 2753, 2811, 2868, 2924, 2979, 3033, 3086, 3138, 3189, 3239, 3288, 3336, 3383, 3429, 3474, 3518, 3561, 3603, 3644, 3684, 3723, 3761, 3798, 3834, 3869, 3903, 3936, 3968, 3999, 4029, 4058, 4086, 4113, 4139, 4164, 4188, 4211, 4233, 4254, 4274, 4293, 4311, 4328, 4344, 4359, 4373, 4386, 4398, 4409, 4419, 4428, 4436, 4443, 4449, 4454, 4458, 4461, 4463]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448]
private theorem hMF_o7 : cFastB 132 132 61 540 132 132 = 4464 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4464 = 66 := by decide +kernel
private theorem hML_o7 : buildCMid 132 132 61 540 (nmin (408 + 1) 132) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4464 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 408 132 132 61 = (1531152, 361204188, 130777623) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 300 132 132 61 50 359 0 = 444625 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 300 132 132 61 50 309 444625 = 3256681 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 300 132 132 61 50 259 3256681 = 11174159 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 300 132 132 61 50 209 11174159 = 26978835 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 300 132 132 61 50 159 26978835 = 53026785 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 300 132 132 61 50 109 53026785 = 89762935 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 300 132 132 61 50 59 89762935 = 123522762 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 300 132 132 61 50 9 123522762 = 132705687 := by decide +kernel
private theorem hTR_o7_8 : triRankChunk 300 132 132 61 9 0 132705687 = 132754197 := by decide +kernel
private theorem hTR_o7 : triRankFastB 300 408 132 132 61 = 132754197 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 50 + 359 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 359 = 50 + 309 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 309 = 50 + 259 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 259 = 50 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 209 = 50 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 159 = 50 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 109 = 50 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  rw [show 59 = 50 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_7]
  exact hTR_o7_8
private theorem hPK_o7_0 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 644 0 0 = (828285, 9100616) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 616 828285 9100616 = (5939867, 79216602) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 588 5939867 79216602 = (18866274, 296408275) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 560 18866274 296408275 = (42575599, 770969400) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 532 42575599 770969400 = (78792293, 1630859023) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 504 78792293 1630859023 = (117273501, 2996756565) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 476 117273501 2996756565 = (153317674, 4964734507) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 448 153317674 4964734507 = (186325654, 7557131729) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 420 186325654 7557131729 = (215944630, 10680743797) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 392 215944630 10680743797 = (242067678, 14164084357) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 364 242067678 14164084357 = (264690950, 17811898709) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 336 264690950 17811898709 = (283814446, 21428199397) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 308 283814446 21428199397 = (299438166, 24816998965) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 280 299438166 24816998965 = (311562110, 27782309957) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 252 311562110 27782309957 = (320195563, 30130816995) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 224 320195563 30130816995 = (325541176, 31730442989) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 196 325541176 31730442989 = (328155921, 32584918012) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 168 328155921 32584918012 = (328906902, 32852057141) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 140 328906902 32852057141 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 112 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 84 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 56 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 28 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 408 132 132 61 540 8 66 cML_o7 rIL_o7 4464 28 0 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 408 132 132 61 540 8 = (328938486, 32864231321) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 132 + 540 = 28 + 644 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 644 = 28 + 616 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 616 = 28 + 588 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 588 = 28 + 560 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 560 = 28 + 532 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 532 = 28 + 504 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 504 = 28 + 476 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 476 = 28 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 448 = 28 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 420 = 28 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 392 = 28 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 364 = 28 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 336 = 28 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 308 = 28 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 280 = 28 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 252 = 28 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 224 = 28 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 196 = 28 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 168 = 28 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 140 = 28 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 112 = 28 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 84 = 28 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 56 = 28 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  exact hPK_o7_23
private theorem row_o7_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 7) = true := by
  change rowCheck 3201 3280 1 ⟨300, 408, 132, 132, 61, 8, 176115⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2511, 2573, 2634, 2694, 2753, 2811, 2868, 2924, 2979, 3033, 3086, 3138, 3189, 3239, 3288, 3336, 3383, 3429, 3474, 3518, 3561, 3603, 3644, 3684, 3723, 3761, 3798, 3834, 3869, 3903, 3936, 3968, 3999, 4029, 4058, 4086, 4113, 4139, 4164, 4188, 4211, 4233, 4254, 4274, 4293, 4311, 4328, 4344, 4359, 4373, 4386, 4398, 4409, 4419, 4428, 4436, 4443, 4449, 4454, 4458, 4461, 4463]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448]
private theorem hMF_o8 : cFastB 132 132 61 540 132 132 = 4464 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4464 = 66 := by decide +kernel
private theorem hML_o8 : buildCMid 132 132 61 540 (nmin (408 + 1) 132) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 4464 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 408 132 132 61 = (1531152, 361204188, 130777623) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 300 132 132 61 50 359 0 = 444625 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 300 132 132 61 50 309 444625 = 3256681 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 300 132 132 61 50 259 3256681 = 11174159 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 300 132 132 61 50 209 11174159 = 26978835 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 300 132 132 61 50 159 26978835 = 53026785 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 300 132 132 61 50 109 53026785 = 89762935 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 300 132 132 61 50 59 89762935 = 123522762 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 300 132 132 61 50 9 123522762 = 132705687 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 300 132 132 61 9 0 132705687 = 132754197 := by decide +kernel
private theorem hTR_o8 : triRankFastB 300 408 132 132 61 = 132754197 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 50 + 359 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 359 = 50 + 309 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 309 = 50 + 259 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 259 = 50 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 209 = 50 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 159 = 50 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 109 = 50 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 59 = 50 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 644 0 0 = (828285, 9100616) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 616 828285 9100616 = (5939867, 79216602) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 588 5939867 79216602 = (18866274, 296408275) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 560 18866274 296408275 = (42575599, 770969400) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 532 42575599 770969400 = (78792293, 1630859023) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 504 78792293 1630859023 = (117273501, 2996756565) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 476 117273501 2996756565 = (153317674, 4964734507) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 448 153317674 4964734507 = (186325654, 7557131729) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 420 186325654 7557131729 = (215944630, 10680743797) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 392 215944630 10680743797 = (242067678, 14164084357) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 364 242067678 14164084357 = (264690950, 17811898709) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 336 264690950 17811898709 = (283814446, 21428199397) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 308 283814446 21428199397 = (299438166, 24816998965) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 280 299438166 24816998965 = (311562110, 27782309957) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 252 311562110 27782309957 = (320195563, 30130816995) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 224 320195563 30130816995 = (325541176, 31730442989) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 196 325541176 31730442989 = (328155921, 32584918012) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 168 328155921 32584918012 = (328906902, 32852057141) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 140 328906902 32852057141 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 112 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 84 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 56 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 28 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 408 132 132 61 540 8 66 cML_o8 rIL_o8 4464 28 0 328938486 32864231321 = (328938486, 32864231321) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 408 132 132 61 540 8 = (328938486, 32864231321) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 132 + 540 = 28 + 644 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 644 = 28 + 616 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 616 = 28 + 588 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 588 = 28 + 560 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 560 = 28 + 532 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 532 = 28 + 504 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 504 = 28 + 476 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 476 = 28 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 448 = 28 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 420 = 28 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 392 = 28 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 364 = 28 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 336 = 28 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 308 = 28 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 280 = 28 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 252 = 28 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 224 = 28 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 196 = 28 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 168 = 28 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 140 = 28 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 112 = 28 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 84 = 28 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 56 = 28 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  exact hPK_o8_23
private theorem row_o8_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 8) = true := by
  change rowCheck 3201 3280 1 ⟨300, 408, 132, 132, 61, 8, 176115⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2277, 2343, 2409, 2475, 2541, 2607, 2673, 2739, 2805, 2870, 2934, 2997, 3059, 3120, 3180, 3239, 3297, 3354, 3410, 3465, 3519, 3572, 3624, 3675, 3725, 3774, 3822, 3869, 3915, 3960, 4004, 4047, 4089, 4130, 4170, 4209, 4247, 4284, 4320, 4355, 4389, 4422, 4454, 4485, 4515, 4544, 4572, 4599, 4625, 4650, 4674, 4697, 4719, 4740, 4760, 4779, 4797, 4814, 4830, 4845, 4859, 4872, 4884, 4895, 4905, 4914, 4922, 4929, 4935, 4940, 4944, 4947, 4949]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812, 4882]
private theorem hMF_o9 : cFastB 139 139 65 560 139 139 = 4950 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 4950 = 70 := by decide +kernel
private theorem hML_o9 : buildCMid 139 139 65 560 (nmin (421 + 1) 139) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 4950 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 421 139 139 65 = (1744875, 425872425, 156974400) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 310 139 139 65 50 372 0 = 543453 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 310 139 139 65 50 322 543453 = 3710227 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 310 139 139 65 50 272 3710227 = 12388877 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 310 139 139 65 50 222 12388877 = 29513181 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 310 139 139 65 50 172 29513181 = 57709695 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 310 139 139 65 50 122 57709695 = 97997649 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 310 139 139 65 50 72 97997649 = 139412162 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 310 139 139 65 50 22 139412162 = 155446708 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 310 139 139 65 22 0 155446708 = 156042270 := by decide +kernel
private theorem hTR_o9 : triRankFastB 310 421 139 139 65 = 156042270 := by
  apply triRankFastB_of_chunk
  rw [show 421 + 1 = 50 + 372 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 372 = 50 + 322 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 322 = 50 + 272 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 272 = 50 + 222 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 222 = 50 + 172 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 172 = 50 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 122 = 50 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 72 = 50 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  exact hTR_o9_8
private theorem hPK_o9_0 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 671 0 0 = (866715, 5188961) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 643 866715 5188961 = (6224879, 51883493) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 615 6224879 51883493 = (19803588, 212042497) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 587 19803588 212042497 = (44768503, 586519471) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 559 44768503 586519471 = (83697111, 1299153199) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 531 83697111 1299153199 = (129011104, 2481723894) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 503 129011104 2481723894 = (172206956, 4255298341) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 475 172206956 4255298341 = (212591403, 6714512295) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 447 212591403 6714512295 = (249541855, 9866661936) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 419 249541855 9866661936 = (282706224, 13595436235) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 391 282706224 13595436235 = (311992656, 17704390833) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 363 311992656 17704390833 = (337398288, 21976741223) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 335 337398288 21976741223 = (358923120, 26195162605) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 307 358923120 26195162605 = (376567152, 30142330179) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 279 376567152 30142330179 = (390330385, 33600919412) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 251 390330385 33600919412 = (400242966, 36362495950) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 223 400242966 36362495950 = (406554439, 38291796728) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 195 406554439 38291796728 = (409824580, 39381117180) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 167 409824580 39381117180 = (410920493, 39777790456) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 139 410920493 39777790456 = (411010528, 39813033584) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 111 411010528 39813033584 = (411010528, 39813033584) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 83 411010528 39813033584 = (411010528, 39813033584) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 55 411010528 39813033584 = (411010528, 39813033584) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 28 27 411010528 39813033584 = (411010528, 39813033584) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 421 139 139 65 560 3 70 cML_o9 rIL_o9 4950 27 0 411010528 39813033584 = (411010528, 39813033584) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 421 139 139 65 560 3 = (411010528, 39813033584) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 139 + 560 = 28 + 671 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 671 = 28 + 643 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 643 = 28 + 615 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 615 = 28 + 587 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 587 = 28 + 559 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 559 = 28 + 531 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 531 = 28 + 503 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 503 = 28 + 475 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 475 = 28 + 447 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 447 = 28 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 419 = 28 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 391 = 28 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 363 = 28 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 335 = 28 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 307 = 28 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 279 = 28 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 251 = 28 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 223 = 28 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 195 = 28 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 167 = 28 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 139 = 28 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 111 = 28 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 83 = 28 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  rw [show 55 = 28 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_23]
  exact hPK_o9_24
private theorem row_o9_ok : rowCheck cell15.lo cell15.hi 1 (cell15.ones 9) = true := by
  change rowCheck 3201 3280 1 ⟨310, 421, 139, 139, 65, 3, 1594⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 116 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 116 (nmin (86 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 86 30 30 14 = (18360, 921740, 352720) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 64 30 30 14 80 7 0 = 339792 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 64 30 30 14 7 0 339792 = 344790 := by decide +kernel
private theorem hTR_h0 : triRankFastB 64 86 30 30 14 = 344790 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 40 106 0 0 = (352091, 2016043) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 40 66 352091 2016043 = (794990, 13345936) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 40 26 794990 13345936 = (873125, 17813253) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 26 0 873125 17813253 = (873125, 17813253) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 86 30 30 14 116 1 = (873125, 17813253) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 116 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell15.lo cell15.hi 2 (cell15.h0) = true := by
  change rowCheck 3201 3280 2 ⟨64, 86, 30, 30, 14, 1, 61⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window15_ok : windowCheck cell15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_z0 : cFastB 64 64 29 263 64 64 = 1080 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 29 263 (nmin (199 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1080 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 287 0 0 = (1055901, 8457993) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 247 1055901 8457993 = (6521274, 81758560) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 207 6521274 81758560 = (12153899, 288780763) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 167 12153899 288780763 = (16104819, 584760603) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 127 16104819 584760603 = (18327778, 837395386) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 87 18327778 837395386 = (18967018, 932875559) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 47 18967018 932875559 = (18977674, 934821675) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 7 18977674 934821675 = (18977674, 934821675) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 7 0 18977674 934821675 = (18977674, 934821675) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 199 64 64 29 263 4 = (18977674, 934821675) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v0 : cFastB 64 64 29 263 64 64 = 1080 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 29 263 (nmin (199 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 59 1080 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 199 64 64 29 = (181440, 20857590, 7484340) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 146 64 64 29 80 120 0 = 834480 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 146 64 64 29 80 40 834480 = 6353020 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 146 64 64 29 40 0 6353020 = 7667120 := by decide +kernel
private theorem hTR_v0 : triRankFastB 146 199 64 64 29 = 7667120 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 287 0 0 = (728651, 45924653) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 247 728651 45924653 = (4220418, 290756905) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 207 4220418 290756905 = (7040978, 576914465) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 167 7040978 576914465 = (8143538, 730775262) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 127 8143538 730775262 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 87 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 47 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 7 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 7 0 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 199 64 64 29 263 59 = (8191751, 739173537) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof15stage0 :
    skewCheck cell15.lo cell15.hi 25000 4 ⟨146, 199, 64, 64, 29, 59, 119⟩ = true := by
  change skewCheck 3201 3280 25000 4 ⟨146, 199, 64, 64, 29, 59, 119⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_z1 : cFastB 58 58 27 238 58 58 = 896 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 58 58 27 238 (nmin (180 + 1) 58) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 8 896 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 40 256 0 0 = (919051, 11043100) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 40 216 919051 11043100 = (5110162, 93057660) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 40 176 5110162 93057660 = (8714957, 273930064) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 40 136 8714957 273930064 = (10888397, 467899104) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 40 96 10888397 467899104 = (11660668, 565219314) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 40 56 11660668 565219314 = (11691043, 570030314) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 40 16 11691043 570030314 = (11691043, 570030314) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 180 58 58 27 238 8 29 cML_z1 rIL_z1 896 16 0 11691043 570030314 = (11691043, 570030314) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 180 58 58 27 238 8 = (11691043, 570030314) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 58 + 238 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v1 : cFastB 58 58 27 238 58 58 = 896 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 58 58 27 238 (nmin (180 + 1) 58) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 180 58 58 27 = (136192, 14164640, 5097904) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 132 58 58 27 80 101 0 = 770563 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 132 58 58 27 80 21 770563 = 4994430 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 132 58 58 27 21 0 4994430 = 5201637 := by decide +kernel
private theorem hTR_v1 : triRankFastB 132 180 58 58 27 = 5201637 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 40 256 0 0 = (734601, 31607322) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 40 216 734601 31607322 = (3895006, 196833754) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 40 176 3895006 196833754 = (6190206, 395443154) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 40 136 6190206 395443154 = (7059951, 503519040) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 40 96 7059951 503519040 = (7088827, 508092342) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 40 56 7088827 508092342 = (7088827, 508092342) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 40 16 7088827 508092342 = (7088827, 508092342) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 180 58 58 27 238 39 29 cML_v1 rIL_v1 896 16 0 7088827 508092342 = (7088827, 508092342) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 180 58 58 27 238 39 = (7088827, 508092342) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 238 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof15stage1 :
    skewCheck cell15.lo cell15.hi 25000 8 ⟨132, 180, 58, 58, 27, 39, 119⟩ = true := by
  change skewCheck 3201 3280 25000 8 ⟨132, 180, 58, 58, 27, 39, 119⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem hMF_z2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_z2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 12 837 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 249 0 0 = (877401, 14054031) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 209 877401 14054031 = (4652348, 108550341) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 169 4652348 108550341 = (7666233, 285513803) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 129 7666233 285513803 = (9340933, 449140023) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 89 9340933 449140023 = (9759596, 504844989) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 49 9759596 504844989 = (9760457, 504990399) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 9 9760457 504990399 = (9760457, 504990399) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 9 0 9760457 504990399 = (9760457, 504990399) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 177 56 56 26 233 12 = (9760457, 504990399) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811]
private theorem hMF_v2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 29 837 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_v2 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 249 0 0 = (776251, 25634635) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 209 776251 25634635 = (4004332, 164904810) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 169 4004332 164904810 = (6357312, 349329550) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 129 6357312 349329550 = (7372388, 467705649) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 89 7372388 467705649 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 49 7441343 478044467 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 9 7441343 478044467 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 9 0 7441343 478044467 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 177 56 56 26 233 29 = (7441343, 478044467) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof15stage2 :
    skewCheck cell15.lo cell15.hi 25000 12 ⟨130, 177, 56, 56, 26, 29, 119⟩ = true := by
  change skewCheck 3201 3280 25000 12 ⟨130, 177, 56, 56, 26, 29, 119⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762]
private theorem hMF_z3 : cFastB 54 54 25 226 54 54 = 780 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_z3 : buildCMid 54 54 25 226 (nmin (172 + 1) 54) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 15 780 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 172 54 54 25 226 15 27 cML_z3 rIL_z3 780 40 240 0 0 = (829801, 15783122) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 172 54 54 25 226 15 27 cML_z3 rIL_z3 780 40 200 829801 15783122 = (4177445, 114116798) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 172 54 54 25 226 15 27 cML_z3 rIL_z3 780 40 160 4177445 114116798 = (6669885, 275559878) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 172 54 54 25 226 15 27 cML_z3 rIL_z3 780 40 120 6669885 275559878 = (7914330, 404270536) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 172 54 54 25 226 15 27 cML_z3 rIL_z3 780 40 80 7914330 404270536 = (8099139, 429584262) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 172 54 54 25 226 15 27 cML_z3 rIL_z3 780 40 40 8099139 429584262 = (8099139, 429584262) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 172 54 54 25 226 15 27 cML_z3 rIL_z3 780 40 0 8099139 429584262 = (8099139, 429584262) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 172 54 54 25 226 15 = (8099139, 429584262) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 54 + 226 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772]
private theorem hMF_v3 : cFastB 54 54 25 226 54 54 = 780 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_v3 : buildCMid 54 54 25 226 (nmin (172 + 1) 54) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 23 780 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 172 54 54 25 = (113880, 11279905, 3968900) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 126 54 54 25 80 93 0 = 688306 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 126 54 54 25 80 13 688306 = 4113160 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 126 54 54 25 13 0 4113160 = 4166395 := by decide +kernel
private theorem hTR_v3 : triRankFastB 126 172 54 54 25 = 4166395 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 172 54 54 25 226 23 27 cML_v3 rIL_v3 780 40 240 0 0 = (782201, 21137618) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 172 54 54 25 226 23 27 cML_v3 rIL_v3 780 40 200 782201 21137618 = (3882366, 138829865) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 172 54 54 25 226 23 27 cML_v3 rIL_v3 780 40 160 3882366 138829865 = (6086926, 301861345) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 172 54 54 25 226 23 27 cML_v3 rIL_v3 780 40 120 6086926 301861345 = (7044401, 409239878) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 172 54 54 25 226 23 27 cML_v3 rIL_v3 780 40 80 7044401 409239878 = (7111424, 418971342) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 172 54 54 25 226 23 27 cML_v3 rIL_v3 780 40 40 7111424 418971342 = (7111424, 418971342) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 172 54 54 25 226 23 27 cML_v3 rIL_v3 780 40 0 7111424 418971342 = (7111424, 418971342) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 172 54 54 25 226 23 = (7111424, 418971342) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 54 + 226 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof15stage3 :
    skewCheck cell15.lo cell15.hi 25000 15 ⟨126, 172, 54, 54, 25, 23, 119⟩ = true := by
  change skewCheck 3201 3280 25000 15 ⟨126, 172, 54, 54, 25, 23, 119⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem hMF_z4 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 16 672 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 158 50 50 23 208 16 25 cML_z4 rIL_z4 672 40 218 0 0 = (740551, 14830338) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 158 50 50 23 208 16 25 cML_z4 rIL_z4 672 40 178 740551 14830338 = (3331654, 99128451) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 158 50 50 23 208 16 25 cML_z4 rIL_z4 672 40 138 3331654 99128451 = (5018054, 216416291) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 158 50 50 23 208 16 25 cML_z4 rIL_z4 672 40 98 5018054 216416291 = (5635815, 282333937) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 158 50 50 23 208 16 25 cML_z4 rIL_z4 672 40 58 5635815 282333937 = (5652314, 284637240) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 158 50 50 23 208 16 25 cML_z4 rIL_z4 672 40 18 5652314 284637240 = (5652314, 284637240) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 158 50 50 23 208 16 25 cML_z4 rIL_z4 672 18 0 5652314 284637240 = (5652314, 284637240) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 158 50 50 23 208 16 = (5652314, 284637240) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_v4 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 19 672 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 158 50 50 23 = (90048, 8201368, 2902504) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 116 50 50 23 80 79 0 = 660612 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 116 50 50 23 79 0 660612 = 3039807 := by decide +kernel
private theorem hTR_v4 : triRankFastB 116 158 50 50 23 = 3039807 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 158 50 50 23 208 19 25 cML_v4 rIL_v4 672 40 218 0 0 = (722701, 16641924) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 158 50 50 23 208 19 25 cML_v4 rIL_v4 672 40 178 722701 16641924 = (3229709, 106347676) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 158 50 50 23 208 19 25 cML_v4 rIL_v4 672 40 138 3229709 106347676 = (4823549, 222609796) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 158 50 50 23 208 19 25 cML_v4 rIL_v4 672 40 98 4823549 222609796 = (5354344, 280812509) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 158 50 50 23 208 19 25 cML_v4 rIL_v4 672 40 58 5354344 280812509 = (5360854, 281747562) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 158 50 50 23 208 19 25 cML_v4 rIL_v4 672 40 18 5360854 281747562 = (5360854, 281747562) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 158 50 50 23 208 19 25 cML_v4 rIL_v4 672 18 0 5360854 281747562 = (5360854, 281747562) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 158 50 50 23 208 19 = (5360854, 281747562) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof15stage4 :
    skewCheck cell15.lo cell15.hi 25000 16 ⟨116, 158, 50, 50, 23, 19, 119⟩ = true := by
  change skewCheck 3201 3280 25000 16 ⟨116, 158, 50, 50, 23, 19, 119⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_z5 : cFastB 45 45 20 192 45 45 = 546 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_z5 : buildCMid 45 45 20 192 (nmin (147 + 1) 45) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 16 546 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 147 45 45 20 192 16 23 cML_z5 rIL_z5 546 40 197 0 0 = (675101, 13523109) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 147 45 45 20 192 16 23 cML_z5 rIL_z5 546 40 157 675101 13523109 = (2590367, 81662339) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 147 45 45 20 192 16 23 cML_z5 rIL_z5 546 40 117 2590367 81662339 = (3669727, 161371679) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 147 45 45 20 192 16 23 cML_z5 rIL_z5 546 40 77 3669727 161371679 = (3918691, 188333966) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 147 45 45 20 192 16 23 cML_z5 rIL_z5 546 40 37 3918691 188333966 = (3918691, 188333966) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 147 45 45 20 192 16 23 cML_z5 rIL_z5 546 37 0 3918691 188333966 = (3918691, 188333966) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 147 45 45 20 192 16 = (3918691, 188333966) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 45 + 192 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_v5 : cFastB 45 45 20 192 45 45 = 546 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_v5 : buildCMid 45 45 20 192 (nmin (147 + 1) 45) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 16 546 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 147 45 45 20 = (68523, 5781958, 1982995) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 108 45 45 20 80 68 0 = 572995 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 108 45 45 20 68 0 572995 = 2169702 := by decide +kernel
private theorem hTR_v5 : triRankFastB 108 147 45 45 20 = 2169702 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 147 45 45 20 192 16 23 cML_v5 rIL_v5 546 40 197 0 0 = (675101, 13523109) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 147 45 45 20 192 16 23 cML_v5 rIL_v5 546 40 157 675101 13523109 = (2590367, 81662339) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 147 45 45 20 192 16 23 cML_v5 rIL_v5 546 40 117 2590367 81662339 = (3669727, 161371679) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 147 45 45 20 192 16 23 cML_v5 rIL_v5 546 40 77 3669727 161371679 = (3918691, 188333966) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 147 45 45 20 192 16 23 cML_v5 rIL_v5 546 40 37 3918691 188333966 = (3918691, 188333966) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 147 45 45 20 192 16 23 cML_v5 rIL_v5 546 37 0 3918691 188333966 = (3918691, 188333966) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 147 45 45 20 192 16 = (3918691, 188333966) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 45 + 192 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem proof15stage5 :
    skewCheck cell15.lo cell15.hi 25000 16 ⟨108, 147, 45, 45, 20, 16, 118⟩ = true := by
  change skewCheck 3201 3280 25000 16 ⟨108, 147, 45, 45, 20, 16, 118⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem hMF_z6 : cFastB 46 46 17 196 46 46 = 540 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem hML_z6 : buildCMid 46 46 17 196 (nmin (150 + 1) 46) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 17 540 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 150 46 46 17 196 17 23 cML_z6 rIL_z6 540 40 202 0 0 = (685439, 14428705) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 150 46 46 17 196 17 23 cML_z6 rIL_z6 540 40 162 685439 14428705 = (2609810, 84749463) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 150 46 46 17 196 17 23 cML_z6 rIL_z6 540 40 122 2609810 84749463 = (3715450, 167416663) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 150 46 46 17 196 17 23 cML_z6 rIL_z6 540 40 82 3715450 167416663 = (3989975, 197551683) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 150 46 46 17 196 17 23 cML_z6 rIL_z6 540 40 42 3989975 197551683 = (3989982, 197552724) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 150 46 46 17 196 17 23 cML_z6 rIL_z6 540 40 2 3989982 197552724 = (3989982, 197552724) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 150 46 46 17 196 17 23 cML_z6 rIL_z6 540 2 0 3989982 197552724 = (3989982, 197552724) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 150 46 46 17 196 17 = (3989982, 197552724) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem hMF_v6 : cFastB 46 46 17 196 46 46 = 540 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem hML_v6 : buildCMid 46 46 17 196 (nmin (150 + 1) 46) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 540 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 150 46 46 17 = (69120, 5951385, 1998258) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 110 46 46 17 80 71 0 = 551424 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 110 46 46 17 71 0 551424 = 2224905 := by decide +kernel
private theorem hTR_v6 : triRankFastB 110 150 46 46 17 = 2224905 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 150 46 46 17 196 14 23 cML_v6 rIL_v6 540 40 202 0 0 = (703250, 12692863) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 150 46 46 17 196 14 23 cML_v6 rIL_v6 540 40 162 703250 12692863 = (2698480, 79038165) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 150 46 46 17 196 14 23 cML_v6 rIL_v6 540 40 122 2698480 79038165 = (3878880, 163302165) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 150 46 46 17 196 14 23 cML_v6 rIL_v6 540 40 82 3878880 163302165 = (4215686, 199377690) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 150 46 46 17 196 14 23 cML_v6 rIL_v6 540 40 42 4215686 199377690 = (4216465, 199488456) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 150 46 46 17 196 14 23 cML_v6 rIL_v6 540 40 2 4216465 199488456 = (4216465, 199488456) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 150 46 46 17 196 14 23 cML_v6 rIL_v6 540 2 0 4216465 199488456 = (4216465, 199488456) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 150 46 46 17 196 14 = (4216465, 199488456) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof15stage6 :
    skewCheck cell15.lo cell15.hi 25000 17 ⟨110, 150, 46, 46, 17, 14, 119⟩ = true := by
  change skewCheck 3201 3280 25000 17 ⟨110, 150, 46, 46, 17, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_z7 : cFastB 40 40 14 174 40 40 = 405 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem hML_z7 : buildCMid 40 40 14 174 (nmin (134 + 1) 40) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 14 405 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 134 40 40 14 174 14 20 cML_z7 rIL_z7 405 40 174 0 0 = (596315, 10858031) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 134 40 40 14 174 14 20 cML_z7 rIL_z7 405 40 134 596315 10858031 = (1824296, 57215158) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 134 40 40 14 174 14 20 cML_z7 rIL_z7 405 40 94 1824296 57215158 = (2404676, 101371297) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 134 40 40 14 174 14 20 cML_z7 rIL_z7 405 40 54 2404676 101371297 = (2462270, 107590015) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 134 40 40 14 174 14 20 cML_z7 rIL_z7 405 40 14 2462270 107590015 = (2462270, 107590015) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 134 40 40 14 174 14 20 cML_z7 rIL_z7 405 14 0 2462270 107590015 = (2462270, 107590015) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 134 40 40 14 174 14 = (2462270, 107590015) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 40 + 174 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391]
private theorem hMF_v7 : cFastB 40 40 14 174 40 40 = 405 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem hML_v7 : buildCMid 40 40 14 174 (nmin (134 + 1) 40) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 405 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 134 40 40 14 = (46575, 3570210, 1160995) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 98 40 40 14 80 55 0 = 458300 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 98 40 40 14 55 0 458300 = 1339040 := by decide +kernel
private theorem hTR_v7 : triRankFastB 98 134 40 40 14 = 1339040 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 134 40 40 14 174 12 20 cML_v7 rIL_v7 405 40 174 0 0 = (607965, 9853481) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 134 40 40 14 174 12 20 cML_v7 rIL_v7 405 40 134 607965 9853481 = (1873108, 54761636) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 134 40 40 14 174 12 20 cML_v7 rIL_v7 405 40 94 1873108 54761636 = (2491288, 100439715) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 134 40 40 14 174 12 20 cML_v7 rIL_v7 405 40 54 2491288 100439715 = (2565650, 108323950) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 134 40 40 14 174 12 20 cML_v7 rIL_v7 405 40 14 2565650 108323950 = (2565650, 108323950) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 134 40 40 14 174 12 20 cML_v7 rIL_v7 405 14 0 2565650 108323950 = (2565650, 108323950) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 134 40 40 14 174 12 = (2565650, 108323950) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 40 + 174 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof15stage7 :
    skewCheck cell15.lo cell15.hi 25000 14 ⟨98, 134, 40, 40, 14, 12, 116⟩ = true := by
  change skewCheck 3201 3280 25000 14 ⟨98, 134, 40, 40, 14, 12, 116⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 247, 259, 270, 280, 289, 297, 304, 310, 315, 319, 322, 324]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem hMF_z8 : cFastB 36 36 12 159 36 36 = 325 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 325 = 18 := by decide +kernel
private theorem hML_z8 : buildCMid 36 36 12 159 (nmin (123 + 1) 36) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 12 325 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 123 36 36 12 159 12 18 cML_z8 rIL_z8 325 40 155 0 0 = (518984, 8626590) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 123 36 36 12 159 12 18 cML_z8 rIL_z8 325 40 115 518984 8626590 = (1367065, 41712197) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 123 36 36 12 159 12 18 cML_z8 rIL_z8 325 40 75 1367065 41712197 = (1695615, 66761942) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 123 36 36 12 159 12 18 cML_z8 rIL_z8 325 40 35 1695615 66761942 = (1704199, 67686307) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 123 36 36 12 159 12 18 cML_z8 rIL_z8 325 35 0 1704199 67686307 = (1704199, 67686307) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 123 36 36 12 159 12 = (1704199, 67686307) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 36 + 159 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  exact hPK_z8_4
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 247, 259, 270, 280, 289, 297, 304, 310, 315, 319, 322, 324]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem hMF_v8 : cFastB 36 36 12 159 36 36 = 325 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 325 = 18 := by decide +kernel
private theorem hML_v8 : buildCMid 36 36 12 159 (nmin (123 + 1) 36) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 325 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 123 36 36 12 = (34450, 2418000, 766766) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 90 36 36 12 80 44 0 = 400955 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 90 36 36 12 44 0 400955 = 914455 := by decide +kernel
private theorem hTR_v8 : triRankFastB 90 123 36 36 12 = 914455 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 123 36 36 12 159 11 18 cML_v8 rIL_v8 325 40 155 0 0 = (524598, 8190707) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 123 36 36 12 159 11 18 cML_v8 rIL_v8 325 40 115 524598 8190707 = (1387817, 40881264) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 123 36 36 12 159 11 18 cML_v8 rIL_v8 325 40 75 1387817 40881264 = (1731413, 66733161) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 123 36 36 12 159 11 18 cML_v8 rIL_v8 325 40 35 1731413 66733161 = (1742622, 67927031) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 123 36 36 12 159 11 18 cML_v8 rIL_v8 325 35 0 1742622 67927031 = (1742622, 67927031) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 123 36 36 12 159 11 = (1742622, 67927031) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 36 + 159 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  exact hPK_v8_4

theorem proof15stage8 :
    skewCheck cell15.lo cell15.hi 25000 12 ⟨90, 123, 36, 36, 12, 11, 119⟩ = true := by
  change skewCheck 3201 3280 25000 12 ⟨90, 123, 36, 36, 12, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 224, 237, 249, 260, 270, 279, 287, 294, 300, 305, 309, 312, 314]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310]
private theorem hMF_z9 : cFastB 34 34 14 149 34 34 = 315 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 315 = 17 := by decide +kernel
private theorem hML_z9 : buildCMid 34 34 14 149 (nmin (115 + 1) 34) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 14 315 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 115 34 34 14 149 14 17 cML_z9 rIL_z9 315 40 143 0 0 = (466771, 8758534) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 115 34 34 14 149 14 17 cML_z9 rIL_z9 315 40 103 466771 8758534 = (1157071, 37790934) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 115 34 34 14 149 14 17 cML_z9 rIL_z9 315 40 63 1157071 37790934 = (1351501, 52779502) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 115 34 34 14 149 14 17 cML_z9 rIL_z9 315 40 23 1351501 52779502 = (1351541, 52783987) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 115 34 34 14 149 14 17 cML_z9 rIL_z9 315 23 0 1351541 52783987 = (1351541, 52783987) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 115 34 34 14 149 14 = (1351541, 52783987) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 34 + 149 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 224, 237, 249, 260, 270, 279, 287, 294, 300, 305, 309, 312, 314]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297]
private theorem hMF_v9 : cFastB 34 34 14 149 34 34 = 315 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 315 = 17 := by decide +kernel
private theorem hML_v9 : buildCMid 34 34 14 149 (nmin (115 + 1) 34) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 10 315 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 115 34 34 14 = (31185, 2049495, 675570) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 84 34 34 14 80 36 0 = 412856 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 84 34 34 14 36 0 412856 = 768701 := by decide +kernel
private theorem hTR_v9 : triRankFastB 84 115 34 34 14 = 768701 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 115 34 34 14 149 10 17 cML_v9 rIL_v9 315 40 143 0 0 = (489608, 7192962) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 115 34 34 14 149 10 17 cML_v9 rIL_v9 315 40 103 489608 7192962 = (1237522, 35322152) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 115 34 34 14 149 10 17 cML_v9 rIL_v9 315 40 63 1237522 35322152 = (1484651, 53523841) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 115 34 34 14 149 10 17 cML_v9 rIL_v9 315 40 23 1484651 53523841 = (1486307, 53698402) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 115 34 34 14 149 10 17 cML_v9 rIL_v9 315 23 0 1486307 53698402 = (1486307, 53698402) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 115 34 34 14 149 10 = (1486307, 53698402) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 34 + 149 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof15stage9 :
    skewCheck cell15.lo cell15.hi 25000 14 ⟨84, 115, 34, 34, 14, 10, 119⟩ = true := by
  change skewCheck 3201 3280 25000 14 ⟨84, 115, 34, 34, 14, 10, 119⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)


end Koala7039
