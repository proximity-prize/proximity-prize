import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell13 : WindowCert :=
  { lo := 3001, hi := 3100
    ones := ![
    ⟨189, 257, 82, 82, 39, 2, 217625⟩,
    ⟨189, 257, 82, 82, 39, 2, 217625⟩,
    ⟨189, 257, 82, 82, 39, 2, 217625⟩,
    ⟨189, 257, 82, 82, 39, 2, 217625⟩,
    ⟨189, 257, 82, 82, 39, 2, 217625⟩,
    ⟨189, 257, 82, 82, 39, 2, 217625⟩,
    ⟨274, 373, 121, 121, 58, 7, 110855⟩,
    ⟨291, 396, 128, 128, 60, 8, 152433⟩,
    ⟨291, 396, 128, 128, 60, 8, 152433⟩,
    ⟨288, 391, 129, 129, 61, 3, 1593⟩]
    h0 := ⟨64, 86, 30, 29, 14, 1, 63⟩
    h1 := ⟨64, 86, 30, 29, 14, 1, 63⟩
    mI := 0
    skI := ⟨64, 202, 69, 69, 32, 197, 1⟩
    mT := 0
    skT := ⟨64, 202, 69, 69, 32, 197, 1⟩
    mU := 0
    skU := ⟨64, 202, 69, 69, 32, 197, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1019, 1057, 1094, 1130, 1165, 1199, 1232, 1264, 1295, 1325, 1354, 1382, 1409, 1435, 1460, 1484, 1507, 1529, 1550, 1570, 1589, 1607, 1624, 1640, 1655, 1669, 1682, 1694, 1705, 1715, 1724, 1732, 1739, 1745, 1750, 1754, 1757, 1759]
private def rIL_o4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755]
private theorem hMF_o4 : cFastB 82 82 39 339 82 82 = 1760 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1760 = 41 := by decide +kernel
private theorem hML_o4 : buildCMid 82 82 39 339 (nmin (257 + 1) 82) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 2 1760 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 257 82 82 39 = (381920, 56646920, 20274620) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 189 82 82 39 80 178 0 = 1037402 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 189 82 82 39 80 98 1037402 = 8659060 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 189 82 82 39 80 18 8659060 = 20755695 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 189 82 82 39 18 0 20755695 = 20956620 := by decide +kernel
private theorem hTR_o4 : triRankFastB 189 257 82 82 39 = 20956620 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 381 0 0 = (1412901, 8478531) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 341 1412901 8478531 = (9883091, 93075011) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 301 9883091 93075011 = (23668264, 381276065) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 261 23668264 381276065 = (35328342, 969907221) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 221 35328342 969907221 = (44223382, 1763807901) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 181 44223382 1763807901 = (50302422, 2545599781) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 141 50302422 2545599781 = (53579250, 3092620790) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 101 53579250 3092620790 = (54492790, 3278014006) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 61 54492790 3278014006 = (54511641, 3282495743) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 40 21 54511641 3282495743 = (54511641, 3282495743) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 257 82 82 39 339 2 41 cML_o4 rIL_o4 1760 21 0 54511641 3282495743 = (54511641, 3282495743) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 257 82 82 39 339 2 = (54511641, 3282495743) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 82 + 339 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 4) = true := by
  change rowCheck 3001 3100 1 ⟨189, 257, 82, 82, 39, 2, 217625⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1829, 1888, 1947, 2006, 2065, 2123, 2180, 2236, 2291, 2345, 2398, 2450, 2501, 2551, 2600, 2648, 2695, 2741, 2786, 2830, 2873, 2915, 2956, 2996, 3035, 3073, 3110, 3146, 3181, 3215, 3248, 3280, 3311, 3341, 3370, 3398, 3425, 3451, 3476, 3500, 3523, 3545, 3566, 3586, 3605, 3623, 3640, 3656, 3671, 3685, 3698, 3710, 3721, 3731, 3740, 3748, 3755, 3761, 3766, 3770, 3773, 3775]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760]
private theorem hMF_o6 : cFastB 121 121 58 494 121 121 = 3776 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3776 = 61 := by decide +kernel
private theorem hML_o6 : buildCMid 121 121 58 494 (nmin (373 + 1) 121) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 3776 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 373 121 121 58 = (1183776, 255391648, 92836382) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 274 121 121 58 50 324 0 = 400215 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 274 121 121 58 50 274 400215 = 3014840 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 274 121 121 58 50 224 3014840 = 10375090 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 274 121 121 58 50 174 10375090 = 25008890 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 274 121 121 58 50 124 25008890 = 48706804 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 274 121 121 58 50 74 48706804 = 78368280 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 274 121 121 58 50 24 78368280 = 92930230 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 274 121 121 58 24 0 92930230 = 93597780 := by decide +kernel
private theorem hTR_o6 : triRankFastB 274 373 121 121 58 = 93597780 := by
  apply triRankFastB_of_chunk
  rw [show 373 + 1 = 50 + 324 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 324 = 50 + 274 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 274 = 50 + 224 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 224 = 50 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 174 = 50 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 124 = 50 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 74 = 50 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 587 0 0 = (755695, 7547961) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 559 755695 7547961 = (5401511, 66653773) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 531 5401511 66653773 = (17095792, 251636177) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 503 17095792 251636177 = (38433447, 658127735) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 475 38433447 658127735 = (68336969, 1393722228) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 447 68336969 1393722228 = (97261637, 2552482714) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 419 97261637 2552482714 = (123849737, 4194251410) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 391 123849737 4194251410 = (147665321, 6282786992) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 363 147665321 6282786992 = (168536829, 8691893076) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 335 168536829 8691893076 = (186447953, 11258832472) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 307 186447953 11258832472 = (201398693, 13817823676) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 279 201398693 13817823676 = (213389049, 16203085184) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 251 213389049 16203085184 = (222419021, 18248835492) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 223 222419021 18248835492 = (228512325, 19795680787) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 195 228512325 19795680787 = (231934674, 20757260301) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 167 231934674 20757260301 = (233289419, 21175434052) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 139 233289419 21175434052 = (233487568, 21242220084) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 111 233487568 21242220084 = (233487568, 21242220084) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 83 233487568 21242220084 = (233487568, 21242220084) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 55 233487568 21242220084 = (233487568, 21242220084) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 28 27 233487568 21242220084 = (233487568, 21242220084) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 373 121 121 58 494 7 61 cML_o6 rIL_o6 3776 27 0 233487568 21242220084 = (233487568, 21242220084) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 373 121 121 58 494 7 = (233487568, 21242220084) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 121 + 494 = 28 + 587 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 587 = 28 + 559 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 559 = 28 + 531 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 531 = 28 + 503 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 503 = 28 + 475 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 475 = 28 + 447 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 447 = 28 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 419 = 28 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 391 = 28 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 363 = 28 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 335 = 28 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 307 = 28 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 279 = 28 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 251 = 28 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 223 = 28 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 195 = 28 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 167 = 28 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 139 = 28 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 111 = 28 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 83 = 28 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 55 = 28 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  exact hPK_o6_21
private theorem row_o6_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 6) = true := by
  change rowCheck 3001 3100 1 ⟨274, 373, 121, 121, 58, 7, 110855⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2196, 2257, 2318, 2379, 2439, 2498, 2556, 2613, 2669, 2724, 2778, 2831, 2883, 2934, 2984, 3033, 3081, 3128, 3174, 3219, 3263, 3306, 3348, 3389, 3429, 3468, 3506, 3543, 3579, 3614, 3648, 3681, 3713, 3744, 3774, 3803, 3831, 3858, 3884, 3909, 3933, 3956, 3978, 3999, 4019, 4038, 4056, 4073, 4089, 4104, 4118, 4131, 4143, 4154, 4164, 4173, 4181, 4188, 4194, 4199, 4203, 4206, 4208]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182]
private theorem hMF_o7 : cFastB 128 128 60 524 128 128 = 4209 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4209 = 64 := by decide +kernel
private theorem hML_o7 : buildCMid 128 128 60 524 (nmin (396 + 1) 128) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4209 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 396 128 128 60 = (1401597, 320880130, 116181698) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 291 128 128 60 50 347 0 = 422064 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 291 128 128 60 50 297 422064 = 3143828 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 291 128 128 60 50 247 3143828 = 10828925 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 291 128 128 60 50 197 10828925 = 26171080 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 291 128 128 60 50 147 26171080 = 51341800 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 291 128 128 60 50 97 51341800 = 85995531 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 291 128 128 60 50 47 85995531 = 113081766 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 291 128 128 60 47 0 113081766 = 117807522 := by decide +kernel
private theorem hTR_o7 : triRankFastB 291 396 128 128 60 = 117807522 := by
  apply triRankFastB_of_chunk
  rw [show 396 + 1 = 50 + 347 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 347 = 50 + 297 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 297 = 50 + 247 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 247 = 50 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 197 = 50 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 147 = 50 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 97 = 50 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 624 0 0 = (802665, 8819336) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 596 802665 8819336 = (5749859, 76689078) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 568 5749859 76689078 = (18241398, 286640167) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 540 18241398 286640167 = (41113663, 744707676) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 512 41113663 744707676 = (75250518, 1572557321) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 484 75250518 1572557321 = (110104263, 2880978571) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 456 110104263 2880978571 = (142531082, 4752964286) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 428 142531082 4752964286 = (171993281, 7185478525) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 400 171993281 7185478525 = (198214184, 10067556887) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 372 198214184 10067556887 = (221135698, 13226702247) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 344 221135698 13226702247 = (240757356, 16478204375) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 316 240757356 16478204375 = (257079158, 19637271335) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 288 257079158 19637271335 = (270101104, 22519111191) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 260 270101104 22519111191 = (279823210, 24938936247) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 232 279823210 24938936247 = (286298314, 26727319493) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 204 286298314 26727319493 = (289884981, 27815611035) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 176 289884981 27815611035 = (291274684, 28276271250) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 148 291274684 28276271250 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 120 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 92 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 64 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 36 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 28 8 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 396 128 128 60 524 8 64 cML_o7 rIL_o7 4209 8 0 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 396 128 128 60 524 8 = (291466200, 28345271948) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 128 + 524 = 28 + 624 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 624 = 28 + 596 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 596 = 28 + 568 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 568 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  exact hPK_o7_23
private theorem row_o7_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 7) = true := by
  change rowCheck 3001 3100 1 ⟨291, 396, 128, 128, 60, 8, 152433⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2196, 2257, 2318, 2379, 2439, 2498, 2556, 2613, 2669, 2724, 2778, 2831, 2883, 2934, 2984, 3033, 3081, 3128, 3174, 3219, 3263, 3306, 3348, 3389, 3429, 3468, 3506, 3543, 3579, 3614, 3648, 3681, 3713, 3744, 3774, 3803, 3831, 3858, 3884, 3909, 3933, 3956, 3978, 3999, 4019, 4038, 4056, 4073, 4089, 4104, 4118, 4131, 4143, 4154, 4164, 4173, 4181, 4188, 4194, 4199, 4203, 4206, 4208]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182]
private theorem hMF_o8 : cFastB 128 128 60 524 128 128 = 4209 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4209 = 64 := by decide +kernel
private theorem hML_o8 : buildCMid 128 128 60 524 (nmin (396 + 1) 128) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 4209 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 396 128 128 60 = (1401597, 320880130, 116181698) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 291 128 128 60 50 347 0 = 422064 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 291 128 128 60 50 297 422064 = 3143828 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 291 128 128 60 50 247 3143828 = 10828925 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 291 128 128 60 50 197 10828925 = 26171080 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 291 128 128 60 50 147 26171080 = 51341800 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 291 128 128 60 50 97 51341800 = 85995531 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 291 128 128 60 50 47 85995531 = 113081766 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 291 128 128 60 47 0 113081766 = 117807522 := by decide +kernel
private theorem hTR_o8 : triRankFastB 291 396 128 128 60 = 117807522 := by
  apply triRankFastB_of_chunk
  rw [show 396 + 1 = 50 + 347 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 347 = 50 + 297 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 297 = 50 + 247 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 247 = 50 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 197 = 50 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 147 = 50 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 97 = 50 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 624 0 0 = (802665, 8819336) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 596 802665 8819336 = (5749859, 76689078) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 568 5749859 76689078 = (18241398, 286640167) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 540 18241398 286640167 = (41113663, 744707676) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 512 41113663 744707676 = (75250518, 1572557321) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 484 75250518 1572557321 = (110104263, 2880978571) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 456 110104263 2880978571 = (142531082, 4752964286) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 428 142531082 4752964286 = (171993281, 7185478525) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 400 171993281 7185478525 = (198214184, 10067556887) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 372 198214184 10067556887 = (221135698, 13226702247) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 344 221135698 13226702247 = (240757356, 16478204375) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 316 240757356 16478204375 = (257079158, 19637271335) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 288 257079158 19637271335 = (270101104, 22519111191) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 260 270101104 22519111191 = (279823210, 24938936247) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 232 279823210 24938936247 = (286298314, 26727319493) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 204 286298314 26727319493 = (289884981, 27815611035) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 176 289884981 27815611035 = (291274684, 28276271250) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 148 291274684 28276271250 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 120 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 92 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 64 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 36 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 28 8 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 396 128 128 60 524 8 64 cML_o8 rIL_o8 4209 8 0 291466200 28345271948 = (291466200, 28345271948) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 396 128 128 60 524 8 = (291466200, 28345271948) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 128 + 524 = 28 + 624 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 624 = 28 + 596 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 596 = 28 + 568 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 568 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  exact hPK_o8_23
private theorem row_o8_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 8) = true := by
  change rowCheck 3001 3100 1 ⟨291, 396, 128, 128, 60, 8, 152433⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2448, 2508, 2567, 2625, 2682, 2738, 2793, 2847, 2900, 2952, 3003, 3053, 3102, 3150, 3197, 3243, 3288, 3332, 3375, 3417, 3458, 3498, 3537, 3575, 3612, 3648, 3683, 3717, 3750, 3782, 3813, 3843, 3872, 3900, 3927, 3953, 3978, 4002, 4025, 4047, 4068, 4088, 4107, 4125, 4142, 4158, 4173, 4187, 4200, 4212, 4223, 4233, 4242, 4250, 4257, 4263, 4268, 4272, 4275, 4277]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272]
private theorem hMF_o9 : cFastB 129 129 61 520 129 129 = 4278 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 4278 = 65 := by decide +kernel
private theorem hML_o9 : buildCMid 129 129 61 520 (nmin (391 + 1) 129) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 4278 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 391 129 129 61 = (1401045, 317554514, 117026953) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 288 129 129 61 50 342 0 = 492037 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 288 129 129 61 50 292 492037 = 3445190 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 288 129 129 61 50 242 3445190 = 11554801 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 288 129 129 61 50 192 11554801 = 27533881 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 288 129 129 61 50 142 27533881 = 53542300 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 288 129 129 61 50 92 53542300 = 88517157 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 288 129 129 61 50 42 88517157 = 113087477 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 288 129 129 61 42 0 113087477 = 116494496 := by decide +kernel
private theorem hTR_o9 : triRankFastB 288 391 129 129 61 = 116494496 := by
  apply triRankFastB_of_chunk
  rw [show 391 + 1 = 50 + 342 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 342 = 50 + 292 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 292 = 50 + 242 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 242 = 50 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 192 = 50 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 142 = 50 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 92 = 50 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  exact hTR_o9_7
private theorem hPK_o9_0 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 621 0 0 = (802665, 4806011) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 593 802665 4806011 = (5749859, 47939783) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 565 5749859 47939783 = (18241398, 195433177) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 537 18241398 195433177 = (41113663, 539139361) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 509 41113663 539139361 = (75508358, 1190076048) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 481 75508358 1190076048 = (111195111, 2259108885) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 453 111195111 2259108885 = (144765154, 3844038435) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 425 144765154 3844038435 = (175581590, 5994136152) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 397 175581590 5994136152 = (203208849, 8650041865) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 369 203208849 8650041865 = (227493641, 11659241863) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 341 227493641 11659241863 = (248424481, 14836060277) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 313 248424481 14836060277 = (266001369, 17992675795) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 285 266001369 17992675795 = (280224305, 20941267105) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 257 280224305 20941267105 = (291093305, 23494016911) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 229 291093305 23494016911 = (298646452, 25473704023) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 201 298646452 25473704023 = (303155131, 26777336478) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 173 303155131 26777336478 = (305201070, 27425243231) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 145 305201070 27425243231 = (305673325, 27588450949) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 117 305673325 27588450949 = (305678955, 27590571637) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 89 305678955 27590571637 = (305678955, 27590571637) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 61 305678955 27590571637 = (305678955, 27590571637) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 33 305678955 27590571637 = (305678955, 27590571637) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 28 5 305678955 27590571637 = (305678955, 27590571637) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 391 129 129 61 520 3 65 cML_o9 rIL_o9 4278 5 0 305678955 27590571637 = (305678955, 27590571637) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 391 129 129 61 520 3 = (305678955, 27590571637) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 129 + 520 = 28 + 621 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 621 = 28 + 593 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 593 = 28 + 565 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 565 = 28 + 537 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 537 = 28 + 509 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 509 = 28 + 481 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 481 = 28 + 453 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 453 = 28 + 425 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 425 = 28 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 397 = 28 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 369 = 28 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 341 = 28 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 313 = 28 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 285 = 28 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 257 = 28 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 229 = 28 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 201 = 28 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 173 = 28 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 145 = 28 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 117 = 28 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 89 = 28 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 61 = 28 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 33 = 28 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  exact hPK_o9_23
private theorem row_o9_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 9) = true := by
  change rowCheck 3001 3100 1 ⟨288, 391, 129, 129, 61, 3, 1593⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 29 14 116 29 30 = 254 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 254 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 29 14 116 (nmin (86 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 254 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 86 30 29 14 = (18303, 918434, 351010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 64 30 29 14 80 7 0 = 338968 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 64 30 29 14 7 0 338968 = 343966 := by decide +kernel
private theorem hTR_h0 : triRankFastB 64 86 30 29 14 = 343966 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 86 30 29 14 116 1 15 cML_h0 rIL_h0 254 40 106 0 0 = (351521, 2015747) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 86 30 29 14 116 1 15 cML_h0 rIL_h0 254 40 66 351521 2015747 = (792393, 13324825) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 86 30 29 14 116 1 15 cML_h0 rIL_h0 254 40 26 792393 13324825 = (869933, 17763437) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 86 30 29 14 116 1 15 cML_h0 rIL_h0 254 26 0 869933 17763437 = (869933, 17763437) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 86 30 29 14 116 1 = (869933, 17763437) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 116 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell13.lo cell13.hi 2 (cell13.h0) = true := by
  change rowCheck 3001 3100 2 ⟨64, 86, 30, 29, 14, 1, 63⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window13_ok : windowCheck cell13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_z0 : cFastB 64 64 29 261 64 64 = 1080 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 29 261 (nmin (197 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1080 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 285 0 0 = (1044001, 8363115) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 245 1044001 8363115 = (6439924, 80739388) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 205 6439924 80739388 = (11986149, 284511641) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 165 11986149 284511641 = (15850669, 573878121) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 125 15850669 573878121 = (17987338, 816458591) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 85 17987338 816458591 = (18564938, 902518158) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 45 18564938 902518158 = (18571338, 903687691) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 40 5 18571338 903687691 = (18571338, 903687691) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 197 64 64 29 261 4 32 cML_z0 rIL_z0 1080 5 0 18571338 903687691 = (18571338, 903687691) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 197 64 64 29 261 4 = (18571338, 903687691) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 261 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v0 : cFastB 64 64 29 261 64 64 = 1080 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 29 261 (nmin (197 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 61 1080 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 197 64 64 29 = (179280, 20428830, 7392890) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 145 64 64 29 80 118 0 = 866779 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 145 64 64 29 80 38 866779 = 6399053 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 145 64 64 29 38 0 6399053 = 7543880 := by decide +kernel
private theorem hTR_v0 : triRankFastB 145 197 64 64 29 = 7543880 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 285 0 0 = (704851, 45835599) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 245 704851 45835599 = (4057718, 287630573) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 205 4057718 287630573 = (6705478, 561335493) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 165 6705478 561335493 = (7645974, 694023712) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 125 7645974 694023712 = (7669235, 698128191) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 85 7669235 698128191 = (7669235, 698128191) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 45 7669235 698128191 = (7669235, 698128191) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 40 5 7669235 698128191 = (7669235, 698128191) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 197 64 64 29 261 61 32 cML_v0 rIL_v0 1080 5 0 7669235 698128191 = (7669235, 698128191) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 197 64 64 29 261 61 = (7669235, 698128191) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 261 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof13stage0 :
    skewCheck cell13.lo cell13.hi 25000 4 ⟨145, 197, 64, 64, 29, 61, 123⟩ = true := by
  change skewCheck 3001 3100 25000 4 ⟨145, 197, 64, 64, 29, 61, 123⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_z1 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 8 896 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 257 0 0 = (925001, 11114339) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 217 925001 11114339 = (5147416, 93744954) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 177 5147416 93744954 = (8788051, 276460243) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 137 8788051 276460243 = (10997331, 473703523) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 97 10997331 473703523 = (11801381, 575145767) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 57 11801381 575145767 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 17 11836841 580765517 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 17 0 11836841 580765517 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 181 58 58 27 239 8 = (11836841, 580765517) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v1 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 181 58 58 27 = (137088, 14326816, 5132330) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 133 58 58 27 80 102 0 = 770563 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 133 58 58 27 80 22 770563 = 5057507 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 133 58 58 27 22 0 5057507 = 5294821 := by decide +kernel
private theorem hTR_v1 : triRankFastB 133 181 58 58 27 = 5294821 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 257 0 0 = (740551, 31863011) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 217 740551 31863011 = (3932260, 198736204) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 177 3932260 198736204 = (6263300, 400498084) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 137 6263300 400498084 = (7167301, 512944337) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 97 7167301 512944337 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 57 7201829 518411800 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 17 7201829 518411800 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 17 0 7201829 518411800 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 181 58 58 27 239 39 = (7201829, 518411800) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof13stage1 :
    skewCheck cell13.lo cell13.hi 25000 8 ⟨133, 181, 58, 58, 27, 39, 119⟩ = true := by
  change skewCheck 3001 3100 25000 8 ⟨133, 181, 58, 58, 27, 39, 119⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem hMF_z2 : cFastB 56 56 25 233 56 56 = 832 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_z2 : buildCMid 56 56 25 233 (nmin (177 + 1) 56) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 12 832 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 40 249 0 0 = (877401, 14054031) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 40 209 877401 14054031 = (4634627, 108298489) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 40 169 4634627 108298489 = (7627412, 284325451) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 40 129 7627412 284325451 = (9289012, 446847171) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 40 89 9289012 446847171 = (9702575, 501918493) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 40 49 9702575 501918493 = (9703361, 502051419) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 40 9 9703361 502051419 = (9703361, 502051419) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 177 56 56 25 233 12 28 cML_z2 rIL_z2 832 9 0 9703361 502051419 = (9703361, 502051419) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 177 56 56 25 233 12 = (9703361, 502051419) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814]
private theorem hMF_v2 : cFastB 56 56 25 233 56 56 = 832 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 56 56 25 233 (nmin (177 + 1) 56) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 30 832 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 177 56 56 25 = (124800, 12733136, 4497922) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 130 56 56 25 80 98 0 = 724354 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 130 56 56 25 80 18 724354 = 4586567 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 130 56 56 25 18 0 4586567 = 4720232 := by decide +kernel
private theorem hTR_v2 : triRankFastB 130 177 56 56 25 = 4720232 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 40 249 0 0 = (770301, 26208747) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 40 209 770301 26208747 = (3953438, 166846417) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 40 169 3953438 166846417 = (6256598, 349815537) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 40 129 6256598 349815537 = (7230343, 464334276) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 40 89 7230343 464334276 = (7289457, 473260082) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 40 49 7289457 473260082 = (7289457, 473260082) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 40 9 7289457 473260082 = (7289457, 473260082) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 177 56 56 25 233 30 28 cML_v2 rIL_v2 832 9 0 7289457 473260082 = (7289457, 473260082) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 177 56 56 25 233 30 = (7289457, 473260082) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof13stage2 :
    skewCheck cell13.lo cell13.hi 25000 12 ⟨130, 177, 56, 56, 25, 30, 123⟩ = true := by
  change skewCheck 3001 3100 25000 12 ⟨130, 177, 56, 56, 25, 30, 123⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_z3 : cFastB 48 48 22 202 48 48 = 621 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_z3 : buildCMid 48 48 22 202 (nmin (154 + 1) 48) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 12 621 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 154 48 48 22 202 12 24 cML_z3 rIL_z3 621 40 210 0 0 = (740551, 11868134) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 154 48 48 22 202 12 24 cML_z3 rIL_z3 621 40 170 740551 11868134 = (3178101, 82782615) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 154 48 48 22 202 12 24 cML_z3 rIL_z3 621 40 130 3178101 82782615 = (4739081, 186324855) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 154 48 48 22 202 12 24 cML_z3 rIL_z3 621 40 90 4739081 186324855 = (5312987, 245631482) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 154 48 48 22 202 12 24 cML_z3 rIL_z3 621 40 50 5312987 245631482 = (5329871, 247920362) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 154 48 48 22 202 12 24 cML_z3 rIL_z3 621 40 10 5329871 247920362 = (5329871, 247920362) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 154 48 48 22 202 12 24 cML_z3 rIL_z3 621 10 0 5329871 247920362 = (5329871, 247920362) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 154 48 48 22 202 12 = (5329871, 247920362) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 48 + 202 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616]
private theorem hMF_v3 : cFastB 48 48 22 202 48 48 = 621 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_v3 : buildCMid 48 48 22 202 (nmin (154 + 1) 48) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 23 621 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 154 48 48 22 = (81351, 7207740, 2517143) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 113 48 48 22 80 75 0 = 621232 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 113 48 48 22 75 0 621232 = 2680906 := by decide +kernel
private theorem hTR_v3 : triRankFastB 113 154 48 48 22 = 2680906 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  exact hTR_v3_1
private theorem hPK_v3_0 : pluckerChunk 154 48 48 22 202 23 24 cML_v3 rIL_v3 621 40 210 0 0 = (675101, 18248816) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 154 48 48 22 202 23 24 cML_v3 rIL_v3 621 40 170 675101 18248816 = (2822172, 106325225) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 154 48 48 22 202 23 24 cML_v3 rIL_v3 621 40 130 2822172 106325225 = (4069592, 204500065) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 154 48 48 22 202 23 24 cML_v3 rIL_v3 621 40 90 4069592 204500065 = (4367582, 238334111) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 154 48 48 22 202 23 24 cML_v3 rIL_v3 621 40 50 4367582 238334111 = (4367582, 238334111) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 154 48 48 22 202 23 24 cML_v3 rIL_v3 621 40 10 4367582 238334111 = (4367582, 238334111) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 154 48 48 22 202 23 24 cML_v3 rIL_v3 621 10 0 4367582 238334111 = (4367582, 238334111) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 154 48 48 22 202 23 = (4367582, 238334111) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 48 + 202 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof13stage3 :
    skewCheck cell13.lo cell13.hi 25000 12 ⟨113, 154, 48, 48, 22, 23, 119⟩ = true := by
  change skewCheck 3001 3100 25000 12 ⟨113, 154, 48, 48, 22, 23, 119⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem hMF_z4 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 16 672 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 161 50 50 23 211 16 25 cML_z4 rIL_z4 672 40 221 0 0 = (758401, 15186855) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 161 50 50 23 211 16 25 cML_z4 rIL_z4 672 40 181 758401 15186855 = (3426250, 102037497) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 161 50 50 23 211 16 25 cML_z4 rIL_z4 672 40 141 3426250 102037497 = (5193290, 225071897) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 161 50 50 23 211 16 25 cML_z4 rIL_z4 672 40 101 5193290 225071897 = (5888294, 299545152) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 161 50 50 23 211 16 25 cML_z4 rIL_z4 672 40 61 5888294 299545152 = (5916734, 303519174) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 161 50 50 23 211 16 25 cML_z4 rIL_z4 672 40 21 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 161 50 50 23 211 16 25 cML_z4 rIL_z4 672 21 0 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 161 50 50 23 211 16 = (5916734, 303519174) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_v4 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 19 672 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 161 50 50 23 = (92064, 8523928, 2969188) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 118 50 50 23 80 82 0 = 635602 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 118 50 50 23 80 2 635602 = 3163697 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 118 50 50 23 2 0 3163697 = 3164166 := by decide +kernel
private theorem hTR_v4 : triRankFastB 118 161 50 50 23 = 3164166 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 161 50 50 23 211 19 25 cML_v4 rIL_v4 672 40 221 0 0 = (740551, 17051991) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 161 50 50 23 211 19 25 cML_v4 rIL_v4 672 40 181 740551 17051991 = (3324305, 109562557) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 161 50 50 23 211 19 25 cML_v4 rIL_v4 672 40 141 3324305 109562557 = (4998785, 231848917) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 161 50 50 23 211 19 25 cML_v4 rIL_v4 672 40 101 4998785 231848917 = (5604626, 298601489) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 161 50 50 23 211 19 25 cML_v4 rIL_v4 672 40 61 5604626 298601489 = (5618332, 300567537) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 161 50 50 23 211 19 25 cML_v4 rIL_v4 672 40 21 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 161 50 50 23 211 19 25 cML_v4 rIL_v4 672 21 0 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 161 50 50 23 211 19 = (5618332, 300567537) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof13stage4 :
    skewCheck cell13.lo cell13.hi 25000 16 ⟨118, 161, 50, 50, 23, 19, 119⟩ = true := by
  change skewCheck 3001 3100 25000 16 ⟨118, 161, 50, 50, 23, 19, 119⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem hMF_z5 : cFastB 46 46 21 194 46 46 = 572 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_z5 : buildCMid 46 46 21 194 (nmin (148 + 1) 46) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 16 572 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 148 46 46 21 194 16 23 cML_z5 rIL_z5 572 40 200 0 0 = (681051, 13641948) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 148 46 46 21 194 16 23 cML_z5 rIL_z5 572 40 160 681051 13641948 = (2705493, 84253339) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 148 46 46 21 194 16 23 cML_z5 rIL_z5 572 40 120 2705493 84253339 = (3870373, 169206659) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 148 46 46 21 194 16 23 cML_z5 rIL_z5 572 40 80 3870373 169206659 = (4157754, 200178189) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 148 46 46 21 194 16 23 cML_z5 rIL_z5 572 40 40 4157754 200178189 = (4157773, 200180959) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 148 46 46 21 194 16 23 cML_z5 rIL_z5 572 40 0 4157773 200180959 = (4157773, 200180959) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 148 46 46 21 194 16 = (4157773, 200180959) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 46 + 194 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem hMF_v5 : cFastB 46 46 21 194 46 46 = 572 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_v5 : buildCMid 46 46 21 194 (nmin (148 + 1) 46) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 16 572 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 148 46 46 21 = (72072, 6134557, 2136068) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 109 46 46 21 80 69 0 = 605896 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 109 46 46 21 69 0 605896 = 2304346 := by decide +kernel
private theorem hTR_v5 : triRankFastB 109 148 46 46 21 = 2304346 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 148 46 46 21 194 16 23 cML_v5 rIL_v5 572 40 200 0 0 = (681051, 13641948) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 148 46 46 21 194 16 23 cML_v5 rIL_v5 572 40 160 681051 13641948 = (2705493, 84253339) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 148 46 46 21 194 16 23 cML_v5 rIL_v5 572 40 120 2705493 84253339 = (3870373, 169206659) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 148 46 46 21 194 16 23 cML_v5 rIL_v5 572 40 80 3870373 169206659 = (4157754, 200178189) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 148 46 46 21 194 16 23 cML_v5 rIL_v5 572 40 40 4157754 200178189 = (4157773, 200180959) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 148 46 46 21 194 16 23 cML_v5 rIL_v5 572 40 0 4157773 200180959 = (4157773, 200180959) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 148 46 46 21 194 16 = (4157773, 200180959) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 46 + 194 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem proof13stage5 :
    skewCheck cell13.lo cell13.hi 25000 16 ⟨109, 148, 46, 46, 21, 16, 118⟩ = true := by
  change skewCheck 3001 3100 25000 16 ⟨109, 148, 46, 46, 21, 16, 118⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 436, 453, 469, 484, 498, 511, 523, 534, 544, 553, 561, 568, 574, 579, 583, 586, 588]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576]
private theorem hMF_z6 : cFastB 48 48 18 206 48 48 = 589 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 589 = 24 := by decide +kernel
private theorem hML_z6 : buildCMid 48 48 18 206 (nmin (158 + 1) 48) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 18 589 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 158 48 48 18 206 18 24 cML_z6 rIL_z6 589 40 214 0 0 = (728269, 16045075) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 158 48 48 18 206 18 24 cML_z6 rIL_z6 589 40 174 728269 16045075 = (2973959, 97718211) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 158 48 48 18 206 18 24 cML_z6 rIL_z6 589 40 134 2973959 97718211 = (4363379, 200937051) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 158 48 48 18 206 18 24 cML_z6 rIL_z6 589 40 94 4363379 200937051 = (4820399, 251643435) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 158 48 48 18 206 18 24 cML_z6 rIL_z6 589 40 54 4820399 251643435 = (4824814, 252284129) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 158 48 48 18 206 18 24 cML_z6 rIL_z6 589 40 14 4824814 252284129 = (4824814, 252284129) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 158 48 48 18 206 18 24 cML_z6 rIL_z6 589 14 0 4824814 252284129 = (4824814, 252284129) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 158 48 48 18 206 18 = (4824814, 252284129) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 436, 453, 469, 484, 498, 511, 523, 534, 544, 553, 561, 568, 574, 579, 583, 586, 588]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585]
private theorem hMF_v6 : cFastB 48 48 18 206 48 48 = 589 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 589 = 24 := by decide +kernel
private theorem hML_v6 : buildCMid 48 48 18 206 (nmin (158 + 1) 48) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 589 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 158 48 48 18 = (79515, 7203470, 2405305) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 116 48 48 18 80 79 0 = 567793 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 116 48 48 18 79 0 567793 = 2706188 := by decide +kernel
private theorem hTR_v6 : triRankFastB 116 158 48 48 18 = 2706188 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 158 48 48 18 206 14 24 cML_v6 rIL_v6 589 40 214 0 0 = (752057, 13559655) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 158 48 48 18 206 14 24 cML_v6 rIL_v6 589 40 174 752057 13559655 = (3099276, 88642537) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 158 48 48 18 206 14 24 cML_v6 rIL_v6 589 40 134 3099276 88642537 = (4598056, 193124937) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 158 48 48 18 206 14 24 cML_v6 rIL_v6 589 40 94 4598056 193124937 = (5158532, 253088629) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 158 48 48 18 206 14 24 cML_v6 rIL_v6 589 40 54 5158532 253088629 = (5174776, 255358304) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 158 48 48 18 206 14 24 cML_v6 rIL_v6 589 40 14 5174776 255358304 = (5174776, 255358304) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 158 48 48 18 206 14 24 cML_v6 rIL_v6 589 14 0 5174776 255358304 = (5174776, 255358304) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 158 48 48 18 206 14 = (5174776, 255358304) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof13stage6 :
    skewCheck cell13.lo cell13.hi 25000 18 ⟨116, 158, 48, 48, 18, 14, 119⟩ = true := by
  change skewCheck 3001 3100 25000 18 ⟨116, 158, 48, 48, 18, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_z7 : cFastB 42 42 15 183 42 42 = 448 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem hML_z7 : buildCMid 42 42 15 183 (nmin (141 + 1) 42) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 448 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 141 42 42 15 183 15 21 cML_z7 rIL_z7 448 40 185 0 0 = (637451, 12196841) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 141 42 42 15 183 15 21 cML_z7 rIL_z7 448 40 145 637451 12196841 = (2111969, 67127832) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 141 42 42 15 183 15 21 cML_z7 rIL_z7 448 40 105 2111969 67127832 = (2875569, 125036392) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 141 42 42 15 183 15 21 cML_z7 rIL_z7 448 40 65 2875569 125036392 = (2998419, 138405758) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 141 42 42 15 183 15 21 cML_z7 rIL_z7 448 40 25 2998419 138405758 = (2998419, 138405758) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 141 42 42 15 183 15 21 cML_z7 rIL_z7 448 25 0 2998419 138405758 = (2998419, 138405758) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 141 42 42 15 183 15 = (2998419, 138405758) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 42 + 183 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem hMF_v7 : cFastB 42 42 15 183 42 42 = 448 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem hML_v7 : buildCMid 42 42 15 183 (nmin (141 + 1) 42) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 448 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 141 42 42 15 = (54208, 4371472, 1423896) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 103 42 42 15 80 62 0 = 476822 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 103 42 42 15 62 0 476822 = 1635014 := by decide +kernel
private theorem hTR_v7 : triRankFastB 103 141 42 42 15 = 1635014 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 141 42 42 15 183 12 21 cML_v7 rIL_v7 448 40 185 0 0 = (655091, 10568015) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 141 42 42 15 183 12 21 cML_v7 rIL_v7 448 40 145 655091 10568015 = (2191016, 62595986) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 141 42 42 15 183 12 21 cML_v7 rIL_v7 448 40 105 2191016 62595986 = (3017856, 122490786) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 141 42 42 15 183 12 21 cML_v7 rIL_v7 448 40 65 3017856 122490786 = (3180543, 139747967) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 141 42 42 15 183 12 21 cML_v7 rIL_v7 448 40 25 3180543 139747967 = (3180543, 139747967) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 141 42 42 15 183 12 21 cML_v7 rIL_v7 448 25 0 3180543 139747967 = (3180543, 139747967) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 141 42 42 15 183 12 = (3180543, 139747967) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 42 + 183 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof13stage7 :
    skewCheck cell13.lo cell13.hi 25000 15 ⟨103, 141, 42, 42, 15, 12, 116⟩ = true := by
  change skewCheck 3001 3100 25000 15 ⟨103, 141, 42, 42, 15, 12, 116⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem hMF_z8 : cFastB 38 38 13 166 38 38 = 364 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_z8 : buildCMid 38 38 13 166 (nmin (128 + 1) 38) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 13 364 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 128 38 38 13 166 13 19 cML_z8 rIL_z8 364 40 164 0 0 = (557954, 9676430) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 128 38 38 13 166 13 19 cML_z8 rIL_z8 364 40 124 557954 9676430 = (1577497, 48801145) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 128 38 38 13 166 13 19 cML_z8 rIL_z8 364 40 84 1577497 48801145 = (2014856, 82133653) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 128 38 38 13 166 13 19 cML_z8 rIL_z8 364 40 44 2014856 82133653 = (2038763, 84706475) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 128 38 38 13 166 13 19 cML_z8 rIL_z8 364 40 4 2038763 84706475 = (2038763, 84706475) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 128 38 38 13 166 13 19 cML_z8 rIL_z8 364 4 0 2038763 84706475 = (2038763, 84706475) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 128 38 38 13 166 13 = (2038763, 84706475) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 38 + 166 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354]
private theorem hMF_v8 : cFastB 38 38 13 166 38 38 = 364 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_v8 : buildCMid 38 38 13 166 (nmin (128 + 1) 38) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 364 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 128 38 38 13 = (40040, 2929745, 944580) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 94 38 38 13 80 49 0 = 438155 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 94 38 38 13 49 0 438155 = 1112010 := by decide +kernel
private theorem hTR_v8 : triRankFastB 94 128 38 38 13 = 1112010 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 128 38 38 13 166 11 19 cML_v8 rIL_v8 364 40 164 0 0 = (569439, 8734245) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 128 38 38 13 166 11 19 cML_v8 rIL_v8 364 40 124 569439 8734245 = (1622971, 46748605) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 128 38 38 13 166 11 19 cML_v8 rIL_v8 364 40 84 1622971 46748605 = (2094656, 81688043) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 128 38 38 13 166 11 19 cML_v8 rIL_v8 364 40 44 2094656 81688043 = (2128876, 85297511) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 128 38 38 13 166 11 19 cML_v8 rIL_v8 364 40 4 2128876 85297511 = (2128876, 85297511) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 128 38 38 13 166 11 19 cML_v8 rIL_v8 364 4 0 2128876 85297511 = (2128876, 85297511) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 128 38 38 13 166 11 = (2128876, 85297511) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 38 + 166 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem proof13stage8 :
    skewCheck cell13.lo cell13.hi 25000 13 ⟨94, 128, 38, 38, 13, 11, 119⟩ = true := by
  change skewCheck 3001 3100 25000 13 ⟨94, 128, 38, 38, 13, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem hMF_z9 : cFastB 36 36 15 155 36 36 = 352 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_z9 : buildCMid 36 36 15 155 (nmin (119 + 1) 36) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 15 352 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 119 36 36 15 155 15 18 cML_z9 rIL_z9 352 40 151 0 0 = (499729, 9689436) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 119 36 36 15 155 15 18 cML_z9 rIL_z9 352 40 111 499729 9689436 = (1324328, 43866617) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 119 36 36 15 155 15 18 cML_z9 rIL_z9 352 40 71 1324328 43866617 = (1589824, 64429247) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 119 36 36 15 155 15 18 cML_z9 rIL_z9 352 40 31 1589824 64429247 = (1590933, 64551655) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 119 36 36 15 155 15 18 cML_z9 rIL_z9 352 31 0 1590933 64551655 = (1590933, 64551655) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 119 36 36 15 155 15 = (1590933, 64551655) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem hMF_v9 : cFastB 36 36 15 155 36 36 = 352 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_v9 : buildCMid 36 36 15 155 (nmin (119 + 1) 36) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 10 352 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 119 36 36 15 = (35904, 2448600, 824544) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 87 36 36 15 80 40 0 = 449862 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 87 36 36 15 40 0 449862 = 913710 := by decide +kernel
private theorem hTR_v9 : triRankFastB 87 119 36 36 15 = 913710 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 119 36 36 15 155 10 18 cML_v9 rIL_v9 352 40 151 0 0 = (528915, 7586505) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 119 36 36 15 155 10 18 cML_v9 rIL_v9 352 40 111 528915 7586505 = (1434498, 40034152) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 119 36 36 15 155 10 18 cML_v9 rIL_v9 352 40 71 1434498 40034152 = (1778173, 65041874) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 119 36 36 15 155 10 18 cML_v9 rIL_v9 352 40 31 1778173 65041874 = (1786762, 65933092) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 119 36 36 15 155 10 18 cML_v9 rIL_v9 352 31 0 1786762 65933092 = (1786762, 65933092) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 119 36 36 15 155 10 = (1786762, 65933092) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof13stage9 :
    skewCheck cell13.lo cell13.hi 25000 15 ⟨87, 119, 36, 36, 15, 10, 120⟩ = true := by
  change skewCheck 3001 3100 25000 15 ⟨87, 119, 36, 36, 15, 10, 120⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)


end Koala7039
