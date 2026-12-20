import ProximityPrize.SubmissionLower.FractionalDimensions7040W7
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704008 : WindowCert :=
  { lo := 2031, hi := 2340
    ones := ![
    ⟨197,268,86,86,41,3,69470⟩,
    ⟨197,268,86,86,41,3,69470⟩,
    ⟨197,268,86,86,41,3,69470⟩,
    ⟨197,268,86,86,41,3,69470⟩,
    ⟨197,268,86,86,41,3,69470⟩,
    ⟨197,268,86,86,41,3,69470⟩,
    ⟨259,352,115,115,55,8,1387861⟩,
    ⟨254,345,112,112,51,7,14046⟩,
    ⟨271,368,119,119,56,8,8951⟩,
    ⟨241,327,107,107,51,3,1582⟩]
    h0 := ⟨67,91,30,30,14,1,77⟩
    h1 := ⟨67,91,30,30,14,1,77⟩
    mI := 0
    skI := ⟨67,188,60,60,27,224,2⟩
    mT := 0
    skT := ⟨67,202,69,69,32,239,2⟩
    mU := 0
    skU := ⟨67,202,69,69,32,239,2⟩
  }

private theorem stats_r0 : triStatsFast 268 86 86 41 = (436632, 67584097, 24312708) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 197 86 86 41 70 199 0 = 729023 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 197 86 86 41 70 129 729023 = 6086734 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 197 86 86 41 70 59 6086734 = 19605547 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 197 86 86 41 59 0 19605547 = 24926835 := by decide +kernel
private theorem rank_r0 : triRankFastB 197 268 86 86 41 = 24926835 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1112, 1152, 1191, 1229, 1266, 1302, 1337, 1371, 1404, 1436, 1467, 1497, 1526, 1554, 1581, 1607, 1632, 1656, 1679, 1701, 1722, 1742, 1761, 1779, 1796, 1812, 1827, 1841, 1854, 1866, 1877, 1887, 1896, 1904, 1911, 1917, 1922, 1926, 1929, 1931]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918]
private theorem cMF_ug_r0 : cFastB 86 86 41 354 86 86 = 1932 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1932 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 86 86 41 354 (nmin (268 + 1) 86) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 3 1932 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 414 0 0 = (438942, 2556756) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 388 438942 2556756 = (3085794, 24734229) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 362 3085794 24734229 = (9630049, 98611703) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 336 9630049 98611703 = (19893867, 265724675) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 310 19893867 265724675 = (29709581, 565584486) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 284 29709581 565584486 = (38437364, 1017563521) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 258 38437364 1017563521 = (45890551, 1591094495) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 232 45890551 1591094495 = (52037887, 2223058815) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 206 52037887 2223058815 = (56879191, 2845564543) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 180 56879191 2845564543 = (60414463, 3390698015) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 154 60414463 3390698015 = (62651982, 3792152819) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 128 62651982 3792152819 = (63722896, 4010847335) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 102 63722896 4010847335 = (63987342, 4071433088) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 76 63987342 4071433088 = (63991462, 4072484359) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 50 63991462 4072484359 = (63991462, 4072484359) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 26 24 63991462 4072484359 = (63991462, 4072484359) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 268 86 86 41 354 3 43 cML_ug_r0 rIL_ug_r0 1932 24 0 63991462 4072484359 = (63991462, 4072484359) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 268 86 86 41 354 3 = (63991462, 4072484359) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 86 + 354 = 26 + 414 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 414 = 26 + 388 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 388 = 26 + 362 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 362 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 2031 2340 1 ⟨197,268,86,86,41,3,69470⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 352 115 115 55 = (1009428, 205704688, 75203660) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 259 115 115 55 70 283 0 = 1034030 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 259 115 115 55 70 213 1034030 = 8214665 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 259 115 115 55 70 143 8214665 = 28045150 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 259 115 115 55 70 73 28045150 = 61944197 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 259 115 115 55 70 3 61944197 = 75530099 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 259 115 115 55 3 0 75530099 = 75532674 := by decide +kernel
private theorem rank_r6 : triRankFastB 259 352 115 115 55 = 75532674 := by
  apply triRankFastB_of_chunk
  rw [show 352 + 1 = 70 + 283 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 283 = 70 + 213 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 213 = 70 + 143 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 143 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1652, 1708, 1764, 1820, 1876, 1931, 1985, 2038, 2090, 2141, 2191, 2240, 2288, 2335, 2381, 2426, 2470, 2513, 2555, 2596, 2636, 2675, 2713, 2750, 2786, 2821, 2855, 2888, 2920, 2951, 2981, 3010, 3038, 3065, 3091, 3116, 3140, 3163, 3185, 3206, 3226, 3245, 3263, 3280, 3296, 3311, 3325, 3338, 3350, 3361, 3371, 3380, 3388, 3395, 3401, 3406, 3410, 3413, 3415]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373]
private theorem cMF_ug_r6 : cFastB 115 115 55 467 115 115 = 3416 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 3416 = 58 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 115 115 55 467 (nmin (352 + 1) 115) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 8 3416 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 556 0 0 = (575533, 6228529) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 530 575533 6228529 = (4093281, 53229957) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 504 4093281 53229957 = (12936989, 196804577) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 478 12936989 196804577 = (29071507, 507130553) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 452 29071507 507130553 = (52334241, 1062744714) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 426 52334241 1062744714 = (75225952, 1931056270) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 400 75225952 1931056270 = (96299199, 3153996601) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 374 96299199 3153996601 = (115220209, 4705651712) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 348 115220209 4705651712 = (131847469, 6496862952) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 322 131847469 6496862952 = (146165513, 8410278768) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 296 146165513 8410278768 = (158174341, 10325819928) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 270 158174341 10325819928 = (167873953, 12123407200) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 244 167873953 12123407200 = (175264349, 13682961352) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 218 175264349 13682961352 = (180354814, 14886729319) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 192 180354814 14886729319 = (183315083, 15661510940) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 166 183315083 15661510940 = (184582817, 16025878911) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 140 184582817 16025878911 = (184825904, 16102233703) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 114 184825904 16102233703 = (184826397, 16102403679) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 88 184826397 16102403679 = (184826397, 16102403679) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 62 184826397 16102403679 = (184826397, 16102403679) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 36 184826397 16102403679 = (184826397, 16102403679) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 26 10 184826397 16102403679 = (184826397, 16102403679) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 352 115 115 55 467 8 58 cML_ug_r6 rIL_ug_r6 3416 10 0 184826397 16102403679 = (184826397, 16102403679) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 352 115 115 55 467 8 = (184826397, 16102403679) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 115 + 467 = 26 + 556 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 556 = 26 + 530 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 530 = 26 + 504 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 504 = 26 + 478 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 478 = 26 + 452 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 452 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  exact ug_r6_22
private theorem r6 : rowCheck 2031 2340 1 ⟨259,352,115,115,55,8,1387861⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 345 112 112 51 = (934960, 186580134, 67647008) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 254 112 112 51 70 276 0 = 983981 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 254 112 112 51 70 206 983981 = 7893711 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 254 112 112 51 70 136 7893711 = 26992910 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 254 112 112 51 70 66 26992910 = 58577722 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 254 112 112 51 66 0 58577722 = 68752576 := by decide +kernel
private theorem rank_r7 : triRankFastB 254 345 112 112 51 = 68752576 := by
  apply triRankFastB_of_chunk
  rw [show 345 + 1 = 70 + 276 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 276 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  exact rank_r7_4
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1794, 1846, 1898, 1949, 1999, 2048, 2096, 2143, 2189, 2234, 2278, 2321, 2363, 2404, 2444, 2483, 2521, 2558, 2594, 2629, 2663, 2696, 2728, 2759, 2789, 2818, 2846, 2873, 2899, 2924, 2948, 2971, 2993, 3014, 3034, 3053, 3071, 3088, 3104, 3119, 3133, 3146, 3158, 3169, 3179, 3188, 3196, 3203, 3209, 3214, 3218, 3221, 3223]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222]
private theorem cMF_ug_r7 : cFastB 112 112 51 457 112 112 = 3224 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 3224 = 56 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 112 112 51 457 (nmin (345 + 1) 112) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 7 3224 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 543 0 0 = (565159, 5551188) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 517 565159 5551188 = (4016763, 48220782) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 491 4016763 48220782 = (12685829, 180318042) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 465 12685829 180318042 = (28484479, 468492016) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 439 28484479 468492016 = (50399528, 986928250) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 413 50399528 986928250 = (71492721, 1798903462) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 387 71492721 1798903462 = (90837035, 2939902002) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 361 90837035 2939902002 = (108126451, 4379331359) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 335 108126451 4379331359 = (123245165, 6028085895) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 309 123245165 6028085895 = (136184455, 7774315575) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 283 136184455 7774315575 = (146944321, 9504690351) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 257 146944321 9504690351 = (155524763, 11105880175) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 231 155524763 11105880175 = (161925781, 12464554999) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 205 161925781 12464554999 = (166171091, 13473348297) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 179 166171091 13473348297 = (168483336, 14081176342) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 153 168483336 14081176342 = (169336942, 14327693806) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 127 169336942 14327693806 = (169434380, 14358396350) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 101 169434380 14358396350 = (169434380, 14358396350) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 75 169434380 14358396350 = (169434380, 14358396350) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 49 169434380 14358396350 = (169434380, 14358396350) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 26 23 169434380 14358396350 = (169434380, 14358396350) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 345 112 112 51 457 7 56 cML_ug_r7 rIL_ug_r7 3224 23 0 169434380 14358396350 = (169434380, 14358396350) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 345 112 112 51 457 7 = (169434380, 14358396350) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 112 + 457 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  exact ug_r7_21
private theorem r7 : rowCheck 2031 2340 1 ⟨254,345,112,112,51,7,14046⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 368 119 119 56 = (1129056, 240219584, 87010196) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 271 119 119 56 70 299 0 = 1037225 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 271 119 119 56 70 229 1037225 = 8325248 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 271 119 119 56 70 159 8325248 = 28640224 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 271 119 119 56 70 89 28640224 = 65439130 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 271 119 119 56 70 19 65439130 = 88306807 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 271 119 119 56 19 0 88306807 = 88649282 := by decide +kernel
private theorem rank_r8 : triRankFastB 271 368 119 119 56 = 88649282 := by
  apply triRankFastB_of_chunk
  rw [show 368 + 1 = 70 + 299 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 299 = 70 + 229 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 229 = 70 + 159 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 159 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  exact rank_r8_5
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1710, 1767, 1824, 1881, 1938, 1995, 2052, 2108, 2163, 2217, 2270, 2322, 2373, 2423, 2472, 2520, 2567, 2613, 2658, 2702, 2745, 2787, 2828, 2868, 2907, 2945, 2982, 3018, 3053, 3087, 3120, 3152, 3183, 3213, 3242, 3270, 3297, 3323, 3348, 3372, 3395, 3417, 3438, 3458, 3477, 3495, 3512, 3528, 3543, 3557, 3570, 3582, 3593, 3603, 3612, 3620, 3627, 3633, 3638, 3642, 3645, 3647]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613]
private theorem cMF_ug_r8 : cFastB 119 119 56 487 119 119 = 3648 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 3648 = 60 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 119 119 56 487 (nmin (368 + 1) 119) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 8 3648 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 580 0 0 = (603197, 6527681) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 554 603197 6527681 = (4297329, 55876389) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 528 4297329 55876389 = (13606749, 206939793) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 502 13606749 206939793 = (30636915, 534208041) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 476 30636915 534208041 = (56079345, 1122660982) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 450 56079345 1122660982 = (82081188, 2048780494) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 424 82081188 2048780494 = (106247210, 3368303587) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 398 106247210 3368303587 = (128185482, 5075097838) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 372 128185482 5075097838 = (147697362, 7089661912) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 346 147697362 7089661912 = (164743404, 9291461668) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 320 164743404 9291461668 = (179323398, 11552296504) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 294 179323398 11552296504 = (191437344, 13743931924) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 268 191437344 13743931924 = (201085242, 15738133432) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 242 201085242 15738133432 = (208267108, 17406670484) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 216 208267108 17406670484 = (213024664, 18632622830) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 190 213024664 18632622830 = (215635428, 19371487788) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 164 215635428 19371487788 = (216626665, 19677914405) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 138 216626665 19677914405 = (216754003, 19720687397) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 112 216754003 19720687397 = (216754003, 19720687397) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 86 216754003 19720687397 = (216754003, 19720687397) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 60 216754003 19720687397 = (216754003, 19720687397) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 34 216754003 19720687397 = (216754003, 19720687397) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 26 8 216754003 19720687397 = (216754003, 19720687397) := by decide +kernel
private theorem ug_r8_23 : pluckerChunk 368 119 119 56 487 8 60 cML_ug_r8 rIL_ug_r8 3648 8 0 216754003 19720687397 = (216754003, 19720687397) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 368 119 119 56 487 8 = (216754003, 19720687397) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 119 + 487 = 26 + 580 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 580 = 26 + 554 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 554 = 26 + 528 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 528 = 26 + 502 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 502 = 26 + 476 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 476 = 26 + 450 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 450 = 26 + 424 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 424 = 26 + 398 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 398 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_22]
  exact ug_r8_23
private theorem r8 : rowCheck 2031 2340 1 ⟨271,368,119,119,56,8,8951⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 327 107 107 51 = (813618, 154055876, 56375488) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 241 107 107 51 70 258 0 = 981606 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 241 107 107 51 70 188 981606 = 7772472 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 241 107 107 51 70 118 7772472 = 26265950 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 241 107 107 51 70 48 26265950 = 52744172 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 241 107 107 51 48 0 52744172 = 56776872 := by decide +kernel
private theorem rank_r9 : triRankFastB 241 327 107 107 51 = 56776872 := by
  apply triRankFastB_of_chunk
  rw [show 327 + 1 = 70 + 258 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 258 = 70 + 188 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 188 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  exact rank_r9_4
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1689, 1739, 1788, 1836, 1883, 1929, 1974, 2018, 2061, 2103, 2144, 2184, 2223, 2261, 2298, 2334, 2369, 2403, 2436, 2468, 2499, 2529, 2558, 2586, 2613, 2639, 2664, 2688, 2711, 2733, 2754, 2774, 2793, 2811, 2828, 2844, 2859, 2873, 2886, 2898, 2909, 2919, 2928, 2936, 2943, 2949, 2954, 2958, 2961, 2963]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952]
private theorem cMF_ug_r9 : cFastB 107 107 51 434 107 107 = 2964 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 2964 = 54 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 107 107 51 434 (nmin (327 + 1) 107) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 3 2964 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 515 0 0 = (540953, 3149824) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 489 540953 3149824 = (3838221, 30730812) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 463 3838221 30730812 = (12099789, 123636612) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 437 12099789 123636612 = (27114747, 337709958) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 411 27114747 337709958 = (46654488, 736759614) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 385 46654488 736759614 = (65135366, 1379070481) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 359 65135366 1379070481 = (82052812, 2303094868) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 333 82052812 2303094868 = (97088732, 3487332829) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 307 97088732 3487332829 = (110129630, 4850395491) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 281 110129630 4850395491 = (121166864, 6289483817) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 255 121166864 6289483817 = (130200434, 7700407279) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 229 130200434 7700407279 = (137230340, 8978975349) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 203 137230340 8978975349 = (142258488, 10021420631) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 177 142258488 10021420631 = (145365345, 10743500877) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 151 145365345 10743500877 = (146848619, 11125537603) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 125 146848619 11125537603 = (147235590, 11235289064) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 99 147235590 11235289064 = (147245030, 11238222599) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 73 147245030 11238222599 = (147245030, 11238222599) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 47 147245030 11238222599 = (147245030, 11238222599) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 26 21 147245030 11238222599 = (147245030, 11238222599) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 327 107 107 51 434 3 54 cML_ug_r9 rIL_ug_r9 2964 21 0 147245030 11238222599 = (147245030, 11238222599) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 327 107 107 51 434 3 = (147245030, 11238222599) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 107 + 434 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  exact ug_r9_20
private theorem r9 : rowCheck 2031 2340 1 ⟨241,327,107,107,51,3,1582⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 91 30 30 14 = (19635, 1035215, 377970) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 67 30 30 14 70 22 0 = 285776 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 67 30 30 14 22 0 285776 = 383871 := by decide +kernel
private theorem rank_r10 : triRankFastB 67 91 30 30 14 = 383871 := by
  apply triRankFastB_of_chunk
  rw [show 91 + 1 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_ug_r10 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_ug_r10 : cFastB 30 30 14 121 30 30 = 255 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 30 30 14 121 (nmin (91 + 1) 30) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 1 255 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 91 30 30 14 121 1 15 cML_ug_r10 rIL_ug_r10 255 26 125 0 0 = (136367, 524922) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 91 30 30 14 121 1 15 cML_ug_r10 rIL_ug_r10 255 26 99 136367 524922 = (567238, 4994970) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 91 30 30 14 121 1 15 cML_ug_r10 rIL_ug_r10 255 26 73 567238 4994970 = (856617, 14238308) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 91 30 30 14 121 1 15 cML_ug_r10 rIL_ug_r10 255 26 47 856617 14238308 = (975056, 20874091) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 91 30 30 14 121 1 15 cML_ug_r10 rIL_ug_r10 255 26 21 975056 20874091 = (983220, 21495263) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 91 30 30 14 121 1 15 cML_ug_r10 rIL_ug_r10 255 21 0 983220 21495263 = (983220, 21495263) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 91 30 30 14 121 1 = (983220, 21495263) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 30 + 121 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 2031 2340 2 ⟨67,91,30,30,14,1,77⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w8_stage0 : triStatsFast 188 60 60 27 = (151368, 16422238, 5849774) := by decide +kernel
private theorem rank_w8_stage0_0 : triRankChunk 138 60 60 27 70 119 0 = 516523 := by decide +kernel
private theorem rank_w8_stage0_1 : triRankChunk 138 60 60 27 70 49 516523 = 4168366 := by decide +kernel
private theorem rank_w8_stage0_2 : triRankChunk 138 60 60 27 49 0 4168366 = 6060691 := by decide +kernel
private theorem rank_w8_stage0 : triRankFastB 138 188 60 60 27 = 6060691 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage0_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage0_1]
  exact rank_w8_stage0_2
private def cML_ug_w8_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_ug_w8_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug_w8_stage0 : cFastB 60 60 27 248 60 60 = 952 := by decide +kernel
private theorem root_ug_w8_stage0 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_ug_w8_stage0 : buildCMid 60 60 27 248 (nmin (188 + 1) 60) 0 = cML_ug_w8_stage0 := by decide +kernel
private theorem rl_ug_w8_stage0 : buildRInf 44 952 200 1 = rIL_ug_w8_stage0 := by decide +kernel
private theorem ug_w8_stage0_0 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 282 0 0 = (229733, 10759517) := by decide +kernel
private theorem ug_w8_stage0_1 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 256 229733 10759517 = (1542681, 75686073) := by decide +kernel
private theorem ug_w8_stage0_2 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 230 1542681 75686073 = (3963719, 215271172) := by decide +kernel
private theorem ug_w8_stage0_3 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 204 3963719 215271172 = (5863409, 371251802) := by decide +kernel
private theorem ug_w8_stage0_4 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 178 5863409 371251802 = (7119547, 506959192) := by decide +kernel
private theorem ug_w8_stage0_5 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 152 7119547 506959192 = (7733429, 589096707) := by decide +kernel
private theorem ug_w8_stage0_6 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 126 7733429 589096707 = (7831373, 604599595) := by decide +kernel
private theorem ug_w8_stage0_7 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 100 7831373 604599595 = (7831373, 604599595) := by decide +kernel
private theorem ug_w8_stage0_8 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 74 7831373 604599595 = (7831373, 604599595) := by decide +kernel
private theorem ug_w8_stage0_9 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 48 7831373 604599595 = (7831373, 604599595) := by decide +kernel
private theorem ug_w8_stage0_10 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 26 22 7831373 604599595 = (7831373, 604599595) := by decide +kernel
private theorem ug_w8_stage0_11 : pluckerChunk 188 60 60 27 248 44 30 cML_ug_w8_stage0 rIL_ug_w8_stage0 952 22 0 7831373 604599595 = (7831373, 604599595) := by decide +kernel
private theorem ug_w8_stage0 : pluckerUGFast 188 60 60 27 248 44 = (7831373, 604599595) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage0 root_ug_w8_stage0 cm_ug_w8_stage0 rl_ug_w8_stage0
  rw [show 60 + 248 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage0_10]
  exact ug_w8_stage0_11
private def cML_other_w8_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_other_w8_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948]
private theorem cMF_other_w8_stage0 : cFastB 60 60 27 248 60 60 = 952 := by decide +kernel
private theorem root_other_w8_stage0 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_other_w8_stage0 : buildCMid 60 60 27 248 (nmin (188 + 1) 60) 0 = cML_other_w8_stage0 := by decide +kernel
private theorem rl_other_w8_stage0 : buildRInf 8 952 200 1 = rIL_other_w8_stage0 := by decide +kernel
private theorem other_w8_stage0_0 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 282 0 0 = (291977, 3162221) := by decide +kernel
private theorem other_w8_stage0_1 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 256 291977 3162221 = (2001789, 26104029) := by decide +kernel
private theorem other_w8_stage0_2 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 230 2001789 26104029 = (5324771, 91677245) := by decide +kernel
private theorem other_w8_stage0_3 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 204 5324771 91677245 = (8256840, 209487180) := by decide +kernel
private theorem other_w8_stage0_4 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 178 8256840 209487180 = (10552224, 360326700) := by decide +kernel
private theorem other_w8_stage0_5 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 152 10552224 360326700 = (12204056, 511469068) := by decide +kernel
private theorem other_w8_stage0_6 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 126 12204056 511469068 = (13212337, 629449710) := by decide +kernel
private theorem other_w8_stage0_7 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 100 13212337 629449710 = (13609495, 685725288) := by decide +kernel
private theorem other_w8_stage0_8 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 74 13609495 685725288 = (13650210, 692427921) := by decide +kernel
private theorem other_w8_stage0_9 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 48 13650210 692427921 = (13650210, 692427921) := by decide +kernel
private theorem other_w8_stage0_10 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 26 22 13650210 692427921 = (13650210, 692427921) := by decide +kernel
private theorem other_w8_stage0_11 : pluckerChunk 188 60 60 27 248 8 30 cML_other_w8_stage0 rIL_other_w8_stage0 952 22 0 13650210 692427921 = (13650210, 692427921) := by decide +kernel
private theorem other_w8_stage0 : pluckerUGFast 188 60 60 27 248 8 = (13650210, 692427921) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage0 root_other_w8_stage0 cm_other_w8_stage0 rl_other_w8_stage0
  rw [show 60 + 248 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage0_10]
  exact other_w8_stage0_11
theorem w8_stage0 : skewCheck 2031 2340 25000 8 ⟨138,188,60,60,27,44,134⟩ = true :=
  skewCheck_of_vals stats_w8_stage0 rank_w8_stage0 other_w8_stage0 ug_w8_stage0 (by decide +kernel)

private theorem stats_w8_stage1 : triStatsFast 178 56 56 26 = (126387, 12958992, 4569453) := by decide +kernel
private theorem rank_w8_stage1_0 : triRankChunk 131 56 56 26 70 109 0 = 482513 := by decide +kernel
private theorem rank_w8_stage1_1 : triRankChunk 131 56 56 26 70 39 482513 = 3788061 := by decide +kernel
private theorem rank_w8_stage1_2 : triRankChunk 131 56 56 26 39 0 3788061 = 4834488 := by decide +kernel
private theorem rank_w8_stage1 : triRankFastB 131 178 56 56 26 = 4834488 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 70 + 109 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage1_0]
  rw [show 109 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage1_1]
  exact rank_w8_stage1_2
private def cML_ug_w8_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_ug_w8_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem cMF_ug_w8_stage1 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem root_ug_w8_stage1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_ug_w8_stage1 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_ug_w8_stage1 := by decide +kernel
private theorem rl_ug_w8_stage1 : buildRInf 34 837 200 1 = rIL_ug_w8_stage1 := by decide +kernel
private theorem ug_w8_stage1_0 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 264 0 0 = (229733, 8462187) := by decide +kernel
private theorem ug_w8_stage1_1 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 238 229733 8462187 = (1542681, 60259263) := by decide +kernel
private theorem ug_w8_stage1_2 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 212 1542681 60259263 = (3714310, 168842278) := by decide +kernel
private theorem ug_w8_stage1_3 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 186 3714310 168842278 = (5352297, 292517830) := by decide +kernel
private theorem ug_w8_stage1_4 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 160 5352297 292517830 = (6424472, 401219982) := by decide +kernel
private theorem ug_w8_stage1_5 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 134 6424472 401219982 = (6932131, 465688745) := by decide +kernel
private theorem ug_w8_stage1_6 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 108 6932131 465688745 = (7000881, 476066736) := by decide +kernel
private theorem ug_w8_stage1_7 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 82 7000881 476066736 = (7000881, 476066736) := by decide +kernel
private theorem ug_w8_stage1_8 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 56 7000881 476066736 = (7000881, 476066736) := by decide +kernel
private theorem ug_w8_stage1_9 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 30 7000881 476066736 = (7000881, 476066736) := by decide +kernel
private theorem ug_w8_stage1_10 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 26 4 7000881 476066736 = (7000881, 476066736) := by decide +kernel
private theorem ug_w8_stage1_11 : pluckerChunk 178 56 56 26 234 34 28 cML_ug_w8_stage1 rIL_ug_w8_stage1 837 4 0 7000881 476066736 = (7000881, 476066736) := by decide +kernel
private theorem ug_w8_stage1 : pluckerUGFast 178 56 56 26 234 34 = (7000881, 476066736) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage1 root_ug_w8_stage1 cm_ug_w8_stage1 rl_ug_w8_stage1
  rw [show 56 + 234 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage1_10]
  exact ug_w8_stage1_11
private def cML_other_w8_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_other_w8_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826]
private theorem cMF_other_w8_stage1 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem root_other_w8_stage1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_other_w8_stage1 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_other_w8_stage1 := by decide +kernel
private theorem rl_other_w8_stage1 : buildRInf 11 837 200 1 = rIL_other_w8_stage1 := by decide +kernel
private theorem other_w8_stage1_0 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 264 0 0 = (269500, 3727660) := by decide +kernel
private theorem other_w8_stage1_1 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 238 269500 3727660 = (1836000, 29461803) := by decide +kernel
private theorem other_w8_stage1_2 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 212 1836000 29461803 = (4539667, 97868769) := by decide +kernel
private theorem other_w8_stage1_3 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 186 4539667 97868769 = (6748747, 206338188) := by decide +kernel
private theorem other_w8_stage1_4 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 160 6748747 206338188 = (8392194, 329524524) := by decide +kernel
private theorem other_w8_stage1_5 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 134 8392194 329524524 = (9469829, 438021380) := by decide +kernel
private theorem other_w8_stage1_6 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 108 9469829 438021380 = (9984811, 502831841) := by decide +kernel
private theorem other_w8_stage1_7 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 82 9984811 502831841 = (10072808, 515973838) := by decide +kernel
private theorem other_w8_stage1_8 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 56 10072808 515973838 = (10072808, 515973838) := by decide +kernel
private theorem other_w8_stage1_9 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 30 10072808 515973838 = (10072808, 515973838) := by decide +kernel
private theorem other_w8_stage1_10 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 26 4 10072808 515973838 = (10072808, 515973838) := by decide +kernel
private theorem other_w8_stage1_11 : pluckerChunk 178 56 56 26 234 11 28 cML_other_w8_stage1 rIL_other_w8_stage1 837 4 0 10072808 515973838 = (10072808, 515973838) := by decide +kernel
private theorem other_w8_stage1 : pluckerUGFast 178 56 56 26 234 11 = (10072808, 515973838) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage1 root_other_w8_stage1 cm_other_w8_stage1 rl_other_w8_stage1
  rw [show 56 + 234 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage1_10]
  exact other_w8_stage1_11
theorem w8_stage1 : skewCheck 2031 2340 25000 11 ⟨131,178,56,56,26,34,139⟩ = true :=
  skewCheck_of_vals stats_w8_stage1 rank_w8_stage1 other_w8_stage1 ug_w8_stage1 (by decide +kernel)

private theorem stats_w8_stage2 : triStatsFast 169 53 53 24 = (107625, 10472750, 3675275) := by decide +kernel
private theorem rank_w8_stage2_0 : triRankChunk 124 53 53 24 70 100 0 = 448843 := by decide +kernel
private theorem rank_w8_stage2_1 : triRankChunk 124 53 53 24 70 30 448843 = 3380970 := by decide +kernel
private theorem rank_w8_stage2_2 : triRankChunk 124 53 53 24 30 0 3380970 = 3884770 := by decide +kernel
private theorem rank_w8_stage2 : triRankFastB 124 169 53 53 24 = 3884770 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage2_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage2_1]
  exact rank_w8_stage2_2
private def cML_ug_w8_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_ug_w8_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718]
private theorem cMF_ug_w8_stage2 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem root_ug_w8_stage2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_ug_w8_stage2 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_ug_w8_stage2 := by decide +kernel
private theorem rl_ug_w8_stage2 : buildRInf 28 750 200 1 = rIL_ug_w8_stage2 := by decide +kernel
private theorem ug_w8_stage2_0 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 249 0 0 = (224546, 6923958) := by decide +kernel
private theorem ug_w8_stage2_1 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 223 224546 6923958 = (1504049, 49733906) := by decide +kernel
private theorem ug_w8_stage2_2 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 197 1504049 49733906 = (3394650, 137126968) := by decide +kernel
private theorem ug_w8_stage2_3 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 171 3394650 137126968 = (4780788, 237100907) := by decide +kernel
private theorem ug_w8_stage2_4 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 145 4780788 237100907 = (5659926, 323217522) := by decide +kernel
private theorem ug_w8_stage2_5 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 119 5659926 323217522 = (6035228, 369507615) := by decide +kernel
private theorem ug_w8_stage2_6 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 93 6035228 369507615 = (6066791, 374146254) := by decide +kernel
private theorem ug_w8_stage2_7 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 67 6066791 374146254 = (6066791, 374146254) := by decide +kernel
private theorem ug_w8_stage2_8 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 41 6066791 374146254 = (6066791, 374146254) := by decide +kernel
private theorem ug_w8_stage2_9 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 26 15 6066791 374146254 = (6066791, 374146254) := by decide +kernel
private theorem ug_w8_stage2_10 : pluckerChunk 169 53 53 24 222 28 27 cML_ug_w8_stage2 rIL_ug_w8_stage2 750 15 0 6066791 374146254 = (6066791, 374146254) := by decide +kernel
private theorem ug_w8_stage2 : pluckerUGFast 169 53 53 24 222 28 = (6066791, 374146254) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage2 root_ug_w8_stage2 cm_ug_w8_stage2 rl_ug_w8_stage2
  rw [show 53 + 222 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage2_9]
  exact ug_w8_stage2_10
private def cML_other_w8_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_other_w8_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719]
private theorem cMF_other_w8_stage2 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem root_other_w8_stage2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_other_w8_stage2 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_other_w8_stage2 := by decide +kernel
private theorem rl_other_w8_stage2 : buildRInf 13 750 200 1 = rIL_other_w8_stage2 := by decide +kernel
private theorem other_w8_stage2_0 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 249 0 0 = (250481, 3965898) := by decide +kernel
private theorem other_w8_stage2_1 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 223 250481 3965898 = (1695299, 30610436) := by decide +kernel
private theorem other_w8_stage2_2 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 197 1695299 30610436 = (3904514, 96638687) := by decide +kernel
private theorem other_w8_stage2_3 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 171 3904514 96638687 = (5620254, 191221162) := by decide +kernel
private theorem other_w8_stage2_4 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 145 5620254 191221162 = (6828994, 289085617) := by decide +kernel
private theorem other_w8_stage2_5 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 119 6828994 289085617 = (7530734, 363868031) := by decide +kernel
private theorem other_w8_stage2_6 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 93 7530734 363868031 = (7753034, 393017189) := by decide +kernel
private theorem other_w8_stage2_7 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 67 7753034 393017189 = (7759724, 394051345) := by decide +kernel
private theorem other_w8_stage2_8 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 41 7759724 394051345 = (7759724, 394051345) := by decide +kernel
private theorem other_w8_stage2_9 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 26 15 7759724 394051345 = (7759724, 394051345) := by decide +kernel
private theorem other_w8_stage2_10 : pluckerChunk 169 53 53 24 222 13 27 cML_other_w8_stage2 rIL_other_w8_stage2 750 15 0 7759724 394051345 = (7759724, 394051345) := by decide +kernel
private theorem other_w8_stage2 : pluckerUGFast 169 53 53 24 222 13 = (7759724, 394051345) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage2 root_other_w8_stage2 cm_other_w8_stage2 rl_other_w8_stage2
  rw [show 53 + 222 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage2_9]
  exact other_w8_stage2_10
theorem w8_stage2 : skewCheck 2031 2340 25000 13 ⟨124,169,53,53,24,28,144⟩ = true :=
  skewCheck_of_vals stats_w8_stage2 rank_w8_stage2 other_w8_stage2 ug_w8_stage2 (by decide +kernel)

private theorem stats_w8_stage3 : triStatsFast 165 51 51 24 = (98350, 9326800, 3240750) := by decide +kernel
private theorem rank_w8_stage3_0 : triRankChunk 121 51 51 24 70 96 0 = 424009 := by decide +kernel
private theorem rank_w8_stage3_1 : triRankChunk 121 51 51 24 70 26 424009 = 3136059 := by decide +kernel
private theorem rank_w8_stage3_2 : triRankChunk 121 51 51 24 26 0 3136059 = 3470934 := by decide +kernel
private theorem rank_w8_stage3 : triRankFastB 121 165 51 51 24 = 3470934 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage3_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage3_1]
  exact rank_w8_stage3_2
private def cML_ug_w8_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_ug_w8_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693]
private theorem cMF_ug_w8_stage3 : cFastB 51 51 24 216 51 51 = 700 := by decide +kernel
private theorem root_ug_w8_stage3 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem cm_ug_w8_stage3 : buildCMid 51 51 24 216 (nmin (165 + 1) 51) 0 = cML_ug_w8_stage3 := by decide +kernel
private theorem rl_ug_w8_stage3 : buildRInf 23 700 200 1 = rIL_ug_w8_stage3 := by decide +kernel
private theorem ug_w8_stage3_0 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 241 0 0 = (226275, 5845860) := by decide +kernel
private theorem ug_w8_stage3_1 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 215 226275 5845860 = (1516799, 42570312) := by decide +kernel
private theorem ug_w8_stage3_2 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 189 1516799 42570312 = (3290615, 118459531) := by decide +kernel
private theorem ug_w8_stage3_3 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 163 3290615 118459531 = (4591083, 207804553) := by decide +kernel
private theorem ug_w8_stage3_4 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 137 4591083 207804553 = (5418351, 285986111) := by decide +kernel
private theorem ug_w8_stage3_5 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 111 5418351 285986111 = (5774820, 328691732) := by decide +kernel
private theorem ug_w8_stage3_6 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 85 5774820 328691732 = (5805669, 333108022) := by decide +kernel
private theorem ug_w8_stage3_7 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 59 5805669 333108022 = (5805669, 333108022) := by decide +kernel
private theorem ug_w8_stage3_8 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 33 5805669 333108022 = (5805669, 333108022) := by decide +kernel
private theorem ug_w8_stage3_9 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 26 7 5805669 333108022 = (5805669, 333108022) := by decide +kernel
private theorem ug_w8_stage3_10 : pluckerChunk 165 51 51 24 216 23 26 cML_ug_w8_stage3 rIL_ug_w8_stage3 700 7 0 5805669 333108022 = (5805669, 333108022) := by decide +kernel
private theorem ug_w8_stage3 : pluckerUGFast 165 51 51 24 216 23 = (5805669, 333108022) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage3 root_ug_w8_stage3 cm_ug_w8_stage3 rl_ug_w8_stage3
  rw [show 51 + 216 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_0]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_1]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_2]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_3]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_4]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_5]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_6]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_7]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_8]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage3_9]
  exact ug_w8_stage3_10
private def cML_other_w8_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_other_w8_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem cMF_other_w8_stage3 : cFastB 51 51 24 216 51 51 = 700 := by decide +kernel
private theorem root_other_w8_stage3 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem cm_other_w8_stage3 : buildCMid 51 51 24 216 (nmin (165 + 1) 51) 0 = cML_other_w8_stage3 := by decide +kernel
private theorem rl_other_w8_stage3 : buildRInf 15 700 200 1 = rIL_other_w8_stage3 := by decide +kernel
private theorem other_w8_stage3_0 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 241 0 0 = (240107, 4282060) := by decide +kernel
private theorem other_w8_stage3_1 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 215 240107 4282060 = (1618799, 32473128) := by decide +kernel
private theorem other_w8_stage3_2 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 189 1618799 32473128 = (3553460, 98138706) := by decide +kernel
private theorem other_w8_stage3_3 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 163 3553460 98138706 = (5017832, 185483704) := by decide +kernel
private theorem other_w8_stage3_4 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 137 5017832 185483704 = (6009004, 270188246) := by decide +kernel
private theorem other_w8_stage3_5 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 111 6009004 270188246 = (6527057, 327654770) := by decide +kernel
private theorem other_w8_stage3_6 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 85 6527057 327654770 = (6634224, 342092840) := by decide +kernel
private theorem other_w8_stage3_7 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 59 6634224 342092840 = (6634268, 342099963) := by decide +kernel
private theorem other_w8_stage3_8 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 33 6634268 342099963 = (6634268, 342099963) := by decide +kernel
private theorem other_w8_stage3_9 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 26 7 6634268 342099963 = (6634268, 342099963) := by decide +kernel
private theorem other_w8_stage3_10 : pluckerChunk 165 51 51 24 216 15 26 cML_other_w8_stage3 rIL_other_w8_stage3 700 7 0 6634268 342099963 = (6634268, 342099963) := by decide +kernel
private theorem other_w8_stage3 : pluckerUGFast 165 51 51 24 216 15 = (6634268, 342099963) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage3 root_other_w8_stage3 cm_other_w8_stage3 rl_other_w8_stage3
  rw [show 51 + 216 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_0]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_1]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_2]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_3]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_4]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_5]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_6]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_7]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_8]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage3_9]
  exact other_w8_stage3_10
theorem w8_stage3 : skewCheck 2031 2340 25000 15 ⟨121,165,51,51,24,23,143⟩ = true :=
  skewCheck_of_vals stats_w8_stage3 rank_w8_stage3 other_w8_stage3 ug_w8_stage3 (by decide +kernel)

private theorem stats_w8_stage4 : triStatsFast 165 52 52 24 = (101500, 9649025, 3404550) := by decide +kernel
private theorem rank_w8_stage4_0 : triRankChunk 121 52 52 24 70 96 0 = 446231 := by decide +kernel
private theorem rank_w8_stage4_1 : triRankChunk 121 52 52 24 70 26 446231 = 3235045 := by decide +kernel
private theorem rank_w8_stage4_2 : triRankChunk 121 52 52 24 26 0 3235045 = 3569920 := by decide +kernel
private theorem rank_w8_stage4 : triRankFastB 121 165 52 52 24 = 3569920 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage4_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage4_1]
  exact rank_w8_stage4_2
private def cML_ug_w8_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_ug_w8_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem cMF_ug_w8_stage4 : cFastB 52 52 24 217 52 52 = 725 := by decide +kernel
private theorem root_ug_w8_stage4 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem cm_ug_w8_stage4 : buildCMid 52 52 24 217 (nmin (165 + 1) 52) 0 = cML_ug_w8_stage4 := by decide +kernel
private theorem rl_ug_w8_stage4 : buildRInf 20 725 200 1 = rIL_ug_w8_stage4 := by decide +kernel
private theorem ug_w8_stage4_0 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 243 0 0 = (231462, 5285370) := by decide +kernel
private theorem ug_w8_stage4_1 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 217 231462 5285370 = (1555049, 38975118) := by decide +kernel
private theorem ug_w8_stage4_2 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 191 1555049 38975118 = (3459505, 112727801) := by decide +kernel
private theorem ug_w8_stage4_3 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 165 3459505 112727801 = (4874282, 204139888) := by decide +kernel
private theorem ug_w8_stage4_4 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 139 4874282 204139888 = (5798959, 287763779) := by decide +kernel
private theorem ug_w8_stage4_5 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 113 5798959 287763779 = (6234451, 338221405) := by decide +kernel
private theorem ug_w8_stage4_6 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 87 6234451 338221405 = (6291574, 346181200) := by decide +kernel
private theorem ug_w8_stage4_7 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 61 6291574 346181200 = (6291574, 346181200) := by decide +kernel
private theorem ug_w8_stage4_8 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 35 6291574 346181200 = (6291574, 346181200) := by decide +kernel
private theorem ug_w8_stage4_9 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 26 9 6291574 346181200 = (6291574, 346181200) := by decide +kernel
private theorem ug_w8_stage4_10 : pluckerChunk 165 52 52 24 217 20 26 cML_ug_w8_stage4 rIL_ug_w8_stage4 725 9 0 6291574 346181200 = (6291574, 346181200) := by decide +kernel
private theorem ug_w8_stage4 : pluckerUGFast 165 52 52 24 217 20 = (6291574, 346181200) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage4 root_ug_w8_stage4 cm_ug_w8_stage4 rl_ug_w8_stage4
  rw [show 52 + 217 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_0]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_1]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_2]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_3]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_4]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_5]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_6]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_7]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_8]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage4_9]
  exact ug_w8_stage4_10
private def cML_other_w8_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_other_w8_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712]
private theorem cMF_other_w8_stage4 : cFastB 52 52 24 217 52 52 = 725 := by decide +kernel
private theorem root_other_w8_stage4 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem cm_other_w8_stage4 : buildCMid 52 52 24 217 (nmin (165 + 1) 52) 0 = cML_other_w8_stage4 := by decide +kernel
private theorem rl_other_w8_stage4 : buildRInf 18 725 200 1 = rIL_other_w8_stage4 := by decide +kernel
private theorem other_w8_stage4_0 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 243 0 0 = (234920, 4894420) := by decide +kernel
private theorem other_w8_stage4_1 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 217 234920 4894420 = (1580549, 36450822) := by decide +kernel
private theorem other_w8_stage4_2 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 191 1580549 36450822 = (3526512, 107526731) := by decide +kernel
private theorem other_w8_stage4_3 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 165 3526512 107526731 = (4983721, 198380572) := by decide +kernel
private theorem other_w8_stage4_4 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 139 4983721 198380572 = (5950830, 283652681) := by decide +kernel
private theorem other_w8_stage4_5 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 113 5950830 283652681 = (6428249, 337904150) := by decide +kernel
private theorem other_w8_stage4_6 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 87 6428249 337904150 = (6505455, 348500209) := by decide +kernel
private theorem other_w8_stage4_7 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 61 6505455 348500209 = (6505455, 348500209) := by decide +kernel
private theorem other_w8_stage4_8 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 35 6505455 348500209 = (6505455, 348500209) := by decide +kernel
private theorem other_w8_stage4_9 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 26 9 6505455 348500209 = (6505455, 348500209) := by decide +kernel
private theorem other_w8_stage4_10 : pluckerChunk 165 52 52 24 217 18 26 cML_other_w8_stage4 rIL_other_w8_stage4 725 9 0 6505455 348500209 = (6505455, 348500209) := by decide +kernel
private theorem other_w8_stage4 : pluckerUGFast 165 52 52 24 217 18 = (6505455, 348500209) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage4 root_other_w8_stage4 cm_other_w8_stage4 rl_other_w8_stage4
  rw [show 52 + 217 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_0]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_1]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_2]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_3]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_4]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_5]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_6]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_7]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_8]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage4_9]
  exact other_w8_stage4_10
theorem w8_stage4 : skewCheck 2031 2340 25000 18 ⟨121,165,52,52,24,20,145⟩ = true :=
  skewCheck_of_vals stats_w8_stage4 rank_w8_stage4 other_w8_stage4 ug_w8_stage4 (by decide +kernel)

private theorem stats_w8_stage5 : triStatsFast 165 50 50 19 = (90240, 8534880, 2849910) := by decide +kernel
private theorem rank_w8_stage5_0 : triRankChunk 121 50 50 19 70 96 0 = 382131 := by decide +kernel
private theorem rank_w8_stage5_1 : triRankChunk 121 50 50 19 70 26 382131 = 2869136 := by decide +kernel
private theorem rank_w8_stage5_2 : triRankChunk 121 50 50 19 26 0 2869136 = 3198661 := by decide +kernel
private theorem rank_w8_stage5 : triRankFastB 121 165 50 50 19 = 3198661 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage5_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage5_1]
  exact rank_w8_stage5_2
private def cML_ug_w8_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_ug_w8_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem cMF_ug_w8_stage5 : cFastB 50 50 19 215 50 50 = 640 := by decide +kernel
private theorem root_ug_w8_stage5 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem cm_ug_w8_stage5 : buildCMid 50 50 19 215 (nmin (165 + 1) 50) 0 = cML_ug_w8_stage5 := by decide +kernel
private theorem rl_ug_w8_stage5 : buildRInf 15 640 200 1 = rIL_ug_w8_stage5 := by decide +kernel
private theorem ug_w8_stage5_0 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 239 0 0 = (240107, 4282060) := by decide +kernel
private theorem ug_w8_stage5_1 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 213 240107 4282060 = (1589820, 32202052) := by decide +kernel
private theorem ug_w8_stage5_2 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 187 1589820 32202052 = (3341390, 94393357) := by decide +kernel
private theorem ug_w8_stage5_3 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 161 3341390 94393357 = (4661982, 175340613) := by decide +kernel
private theorem ug_w8_stage5_4 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 135 4661982 175340613 = (5549934, 252707773) := by decide +kernel
private theorem ug_w8_stage5_5 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 109 5549934 252707773 = (6005327, 304005842) := by decide +kernel
private theorem ug_w8_stage5_6 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 83 6005327 304005842 = (6090394, 315608700) := by decide +kernel
private theorem ug_w8_stage5_7 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 57 6090394 315608700 = (6090394, 315608700) := by decide +kernel
private theorem ug_w8_stage5_8 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 31 6090394 315608700 = (6090394, 315608700) := by decide +kernel
private theorem ug_w8_stage5_9 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 26 5 6090394 315608700 = (6090394, 315608700) := by decide +kernel
private theorem ug_w8_stage5_10 : pluckerChunk 165 50 50 19 215 15 25 cML_ug_w8_stage5 rIL_ug_w8_stage5 640 5 0 6090394 315608700 = (6090394, 315608700) := by decide +kernel
private theorem ug_w8_stage5 : pluckerUGFast 165 50 50 19 215 15 = (6090394, 315608700) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage5 root_ug_w8_stage5 cm_ug_w8_stage5 rl_ug_w8_stage5
  rw [show 50 + 215 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage5_9]
  exact ug_w8_stage5_10
private def cML_other_w8_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_other_w8_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem cMF_other_w8_stage5 : cFastB 50 50 19 215 50 50 = 640 := by decide +kernel
private theorem root_other_w8_stage5 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem cm_other_w8_stage5 : buildCMid 50 50 19 215 (nmin (165 + 1) 50) 0 = cML_other_w8_stage5 := by decide +kernel
private theorem rl_other_w8_stage5 : buildRInf 19 640 200 1 = rIL_other_w8_stage5 := by decide +kernel
private theorem other_w8_stage5_0 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 239 0 0 = (233191, 5091624) := by decide +kernel
private theorem other_w8_stage5_1 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 213 233191 5091624 = (1539650, 37354462) := by decide +kernel
private theorem other_w8_stage5_2 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 187 1539650 37354462 = (3216026, 104461877) := by decide +kernel
private theorem other_w8_stage5_3 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 161 3216026 104461877 = (4459996, 186480827) := by decide +kernel
private theorem other_w8_stage5_4 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 135 4459996 186480827 = (5271326, 260935337) := by decide +kernel
private theorem other_w8_stage5_5 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 109 5271326 260935337 = (5650641, 305400468) := by decide +kernel
private theorem other_w8_stage5_6 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 83 5650641 305400468 = (5697046, 311928451) := by decide +kernel
private theorem other_w8_stage5_7 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 57 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem other_w8_stage5_8 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 31 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem other_w8_stage5_9 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 26 5 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem other_w8_stage5_10 : pluckerChunk 165 50 50 19 215 19 25 cML_other_w8_stage5 rIL_other_w8_stage5 640 5 0 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem other_w8_stage5 : pluckerUGFast 165 50 50 19 215 19 = (5697046, 311928451) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage5 root_other_w8_stage5 cm_other_w8_stage5 rl_other_w8_stage5
  rw [show 50 + 215 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage5_9]
  exact other_w8_stage5_10
theorem w8_stage5 : skewCheck 2031 2340 25000 19 ⟨121,165,50,50,19,15,143⟩ = true :=
  skewCheck_of_vals stats_w8_stage5 rank_w8_stage5 other_w8_stage5 ug_w8_stage5 (by decide +kernel)

private theorem stats_w8_stage6 : triStatsFast 153 46 46 18 = (72181, 6324378, 2105352) := by decide +kernel
private theorem rank_w8_stage6_0 : triRankChunk 112 46 46 18 70 84 0 = 354141 := by decide +kernel
private theorem rank_w8_stage6_1 : triRankChunk 112 46 46 18 70 14 354141 = 2309454 := by decide +kernel
private theorem rank_w8_stage6_2 : triRankChunk 112 46 46 18 14 0 2309454 = 2366714 := by decide +kernel
private theorem rank_w8_stage6 : triRankFastB 112 153 46 46 18 = 2366714 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage6_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage6_1]
  exact rank_w8_stage6_2
private def cML_ug_w8_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 398, 415, 431, 446, 460, 473, 485, 496, 506, 515, 523, 530, 536, 541, 545, 548, 550]
private def rIL_ug_w8_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem cMF_ug_w8_stage6 : cFastB 46 46 18 199 46 46 = 551 := by decide +kernel
private theorem root_ug_w8_stage6 : Nat.sqrt 551 = 23 := by decide +kernel
private theorem cm_ug_w8_stage6 : buildCMid 46 46 18 199 (nmin (153 + 1) 46) 0 = cML_ug_w8_stage6 := by decide +kernel
private theorem rl_ug_w8_stage6 : buildRInf 14 551 200 1 = rIL_ug_w8_stage6 := by decide +kernel
private theorem ug_w8_stage6_0 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 219 0 0 = (221088, 3722172) := by decide +kernel
private theorem ug_w8_stage6_1 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 193 221088 3722172 = (1409131, 27747353) := by decide +kernel
private theorem ug_w8_stage6_2 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 167 1409131 27747353 = (2739209, 78048435) := by decide +kernel
private theorem ug_w8_stage6_3 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 141 2739209 78048435 = (3697114, 139024675) := by decide +kernel
private theorem ug_w8_stage6_4 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 115 3697114 139024675 = (4282543, 191333243) := by decide +kernel
private theorem ug_w8_stage6_5 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 89 4282543 191333243 = (4500715, 216233332) := by decide +kernel
private theorem ug_w8_stage6_6 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 63 4500715 216233332 = (4510539, 217579800) := by decide +kernel
private theorem ug_w8_stage6_7 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 37 4510539 217579800 = (4510539, 217579800) := by decide +kernel
private theorem ug_w8_stage6_8 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 26 11 4510539 217579800 = (4510539, 217579800) := by decide +kernel
private theorem ug_w8_stage6_9 : pluckerChunk 153 46 46 18 199 14 23 cML_ug_w8_stage6 rIL_ug_w8_stage6 551 11 0 4510539 217579800 = (4510539, 217579800) := by decide +kernel
private theorem ug_w8_stage6 : pluckerUGFast 153 46 46 18 199 14 = (4510539, 217579800) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage6 root_ug_w8_stage6 cm_ug_w8_stage6 rl_ug_w8_stage6
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage6_8]
  exact ug_w8_stage6_9
private def cML_other_w8_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 398, 415, 431, 446, 460, 473, 485, 496, 506, 515, 523, 530, 536, 541, 545, 548, 550]
private def rIL_other_w8_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem cMF_other_w8_stage6 : cFastB 46 46 18 199 46 46 = 551 := by decide +kernel
private theorem root_other_w8_stage6 : Nat.sqrt 551 = 23 := by decide +kernel
private theorem cm_other_w8_stage6 : buildCMid 46 46 18 199 (nmin (153 + 1) 46) 0 = cML_other_w8_stage6 := by decide +kernel
private theorem rl_other_w8_stage6 : buildRInf 18 551 200 1 = rIL_other_w8_stage6 := by decide +kernel
private theorem other_w8_stage6_0 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 219 0 0 = (214172, 4462576) := by decide +kernel
private theorem other_w8_stage6_1 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 193 214172 4462576 = (1359881, 32282551) := by decide +kernel
private theorem other_w8_stage6_2 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 167 1359881 32282551 = (2624757, 85894999) := by decide +kernel
private theorem other_w8_stage6_3 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 141 2624757 85894999 = (3517168, 146801975) := by decide +kernel
private theorem other_w8_stage6_4 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 115 3517168 146801975 = (4037103, 195635591) := by decide +kernel
private theorem other_w8_stage6_5 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 89 4037103 195635591 = (4196716, 214531061) := by decide +kernel
private theorem other_w8_stage6_6 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 63 4196716 214531061 = (4198708, 214815295) := by decide +kernel
private theorem other_w8_stage6_7 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 37 4198708 214815295 = (4198708, 214815295) := by decide +kernel
private theorem other_w8_stage6_8 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 26 11 4198708 214815295 = (4198708, 214815295) := by decide +kernel
private theorem other_w8_stage6_9 : pluckerChunk 153 46 46 18 199 18 23 cML_other_w8_stage6 rIL_other_w8_stage6 551 11 0 4198708 214815295 = (4198708, 214815295) := by decide +kernel
private theorem other_w8_stage6 : pluckerUGFast 153 46 46 18 199 18 = (4198708, 214815295) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage6 root_other_w8_stage6 cm_other_w8_stage6 rl_other_w8_stage6
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage6_8]
  exact other_w8_stage6_9
theorem w8_stage6 : skewCheck 2031 2340 25000 18 ⟨112,153,46,46,18,14,149⟩ = true :=
  skewCheck_of_vals stats_w8_stage6 rank_w8_stage6 other_w8_stage6 ug_w8_stage6 (by decide +kernel)

private theorem stats_w8_stage7 : triStatsFast 145 45 45 19 = (66690, 5559930, 1919110) := by decide +kernel
private theorem rank_w8_stage7_0 : triRankChunk 106 45 45 19 70 76 0 = 374096 := by decide +kernel
private theorem rank_w8_stage7_1 : triRankChunk 106 45 45 19 70 6 374096 = 2048685 := by decide +kernel
private theorem rank_w8_stage7_2 : triRankChunk 106 45 45 19 6 0 2048685 = 2054411 := by decide +kernel
private theorem rank_w8_stage7 : triRankFastB 106 145 45 45 19 = 2054411 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage7_0]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage7_1]
  exact rank_w8_stage7_2
private def cML_ug_w8_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_ug_w8_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem cMF_ug_w8_stage7 : cFastB 45 45 19 190 45 45 = 540 := by decide +kernel
private theorem root_ug_w8_stage7 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_ug_w8_stage7 : buildCMid 45 45 19 190 (nmin (145 + 1) 45) 0 = cML_ug_w8_stage7 := by decide +kernel
private theorem rl_ug_w8_stage7 : buildRInf 12 540 200 1 = rIL_ug_w8_stage7 := by decide +kernel
private theorem ug_w8_stage7_0 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 209 0 0 = (210714, 3126318) := by decide +kernel
private theorem ug_w8_stage7_1 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 183 210714 3126318 = (1333915, 23664381) := by decide +kernel
private theorem ug_w8_stage7_2 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 157 1333915 23664381 = (2556987, 67662512) := by decide +kernel
private theorem ug_w8_stage7_3 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 131 2556987 67662512 = (3415611, 120669908) := by decide +kernel
private theorem ug_w8_stage7_4 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 105 3415611 120669908 = (3909195, 163752272) := by decide +kernel
private theorem ug_w8_stage7_5 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 79 3909195 163752272 = (4054734, 179961221) := by decide +kernel
private theorem ug_w8_stage7_6 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 53 4054734 179961221 = (4056726, 180229699) := by decide +kernel
private theorem ug_w8_stage7_7 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 27 4056726 180229699 = (4056726, 180229699) := by decide +kernel
private theorem ug_w8_stage7_8 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 26 1 4056726 180229699 = (4056726, 180229699) := by decide +kernel
private theorem ug_w8_stage7_9 : pluckerChunk 145 45 45 19 190 12 23 cML_ug_w8_stage7 rIL_ug_w8_stage7 540 1 0 4056726 180229699 = (4056726, 180229699) := by decide +kernel
private theorem ug_w8_stage7 : pluckerUGFast 145 45 45 19 190 12 = (4056726, 180229699) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage7 root_ug_w8_stage7 cm_ug_w8_stage7 rl_ug_w8_stage7
  rw [show 45 + 190 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_0]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_1]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_2]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_3]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_4]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_5]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_6]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_7]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage7_8]
  exact ug_w8_stage7_9
private def cML_other_w8_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_other_w8_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519]
private theorem cMF_other_w8_stage7 : cFastB 45 45 19 190 45 45 = 540 := by decide +kernel
private theorem root_other_w8_stage7 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_other_w8_stage7 : buildCMid 45 45 19 190 (nmin (145 + 1) 45) 0 = cML_other_w8_stage7 := by decide +kernel
private theorem rl_other_w8_stage7 : buildRInf 19 540 200 1 = rIL_other_w8_stage7 := by decide +kernel
private theorem other_w8_stage7_0 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 209 0 0 = (198611, 4337304) := by decide +kernel
private theorem other_w8_stage7_1 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 183 198611 4337304 = (1247481, 31011049) := by decide +kernel
private theorem other_w8_stage7_2 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 157 1247481 31011049 = (2356979, 79929893) := by decide +kernel
private theorem other_w8_stage7_3 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 131 2356979 79929893 = (3101437, 131969153) := by decide +kernel
private theorem other_w8_stage7_4 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 105 3101437 131969153 = (3480871, 168147797) := by decide +kernel
private theorem other_w8_stage7_5 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 79 3480871 168147797 = (3545293, 175780092) := by decide +kernel
private theorem other_w8_stage7_6 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 53 3545293 175780092 = (3545293, 175780092) := by decide +kernel
private theorem other_w8_stage7_7 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 27 3545293 175780092 = (3545293, 175780092) := by decide +kernel
private theorem other_w8_stage7_8 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 26 1 3545293 175780092 = (3545293, 175780092) := by decide +kernel
private theorem other_w8_stage7_9 : pluckerChunk 145 45 45 19 190 19 23 cML_other_w8_stage7 rIL_other_w8_stage7 540 1 0 3545293 175780092 = (3545293, 175780092) := by decide +kernel
private theorem other_w8_stage7 : pluckerUGFast 145 45 45 19 190 19 = (3545293, 175780092) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage7 root_other_w8_stage7 cm_other_w8_stage7 rl_other_w8_stage7
  rw [show 45 + 190 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_0]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_1]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_2]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_3]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_4]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_5]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_6]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_7]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage7_8]
  exact other_w8_stage7_9
theorem w8_stage7 : skewCheck 2031 2340 25000 19 ⟨106,145,45,45,19,12,142⟩ = true :=
  skewCheck_of_vals stats_w8_stage7 rank_w8_stage7 other_w8_stage7 ug_w8_stage7 (by decide +kernel)

private theorem stats_w8_stage8 : triStatsFast 113 34 34 16 = (31331, 2027794, 686681) := by decide +kernel
private theorem rank_w8_stage8_0 : triRankChunk 83 34 34 16 70 44 0 = 295382 := by decide +kernel
private theorem rank_w8_stage8_1 : triRankChunk 83 34 34 16 44 0 295382 = 766316 := by decide +kernel
private theorem rank_w8_stage8 : triRankFastB 83 113 34 34 16 = 766316 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w8_stage8_0]
  exact rank_w8_stage8_1
private def cML_ug_w8_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_ug_w8_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316]
private theorem cMF_ug_w8_stage8 : cFastB 34 34 16 147 34 34 = 323 := by decide +kernel
private theorem root_ug_w8_stage8 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem cm_ug_w8_stage8 : buildCMid 34 34 16 147 (nmin (113 + 1) 34) 0 = cML_ug_w8_stage8 := by decide +kernel
private theorem rl_ug_w8_stage8 : buildRInf 5 323 200 1 = rIL_ug_w8_stage8 := by decide +kernel
private theorem ug_w8_stage8_0 : pluckerChunk 113 34 34 16 147 5 17 cML_ug_w8_stage8 rIL_ug_w8_stage8 323 26 155 0 0 = (167489, 1313570) := by decide +kernel
private theorem ug_w8_stage8_1 : pluckerChunk 113 34 34 16 147 5 17 cML_ug_w8_stage8 rIL_ug_w8_stage8 323 26 129 167489 1313570 = (817024, 10490332) := by decide +kernel
private theorem ug_w8_stage8_2 : pluckerChunk 113 34 34 16 147 5 17 cML_ug_w8_stage8 rIL_ug_w8_stage8 323 26 103 817024 10490332 = (1319888, 28706576) := by decide +kernel
private theorem ug_w8_stage8_3 : pluckerChunk 113 34 34 16 147 5 17 cML_ug_w8_stage8 rIL_ug_w8_stage8 323 26 77 1319888 28706576 = (1604419, 46214872) := by decide +kernel
private theorem ug_w8_stage8_4 : pluckerChunk 113 34 34 16 147 5 17 cML_ug_w8_stage8 rIL_ug_w8_stage8 323 26 51 1604419 46214872 = (1682183, 52790085) := by decide +kernel
private theorem ug_w8_stage8_5 : pluckerChunk 113 34 34 16 147 5 17 cML_ug_w8_stage8 rIL_ug_w8_stage8 323 26 25 1682183 52790085 = (1682657, 52840536) := by decide +kernel
private theorem ug_w8_stage8_6 : pluckerChunk 113 34 34 16 147 5 17 cML_ug_w8_stage8 rIL_ug_w8_stage8 323 25 0 1682657 52840536 = (1682657, 52840536) := by decide +kernel
private theorem ug_w8_stage8 : pluckerUGFast 113 34 34 16 147 5 = (1682657, 52840536) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_stage8 root_ug_w8_stage8 cm_ug_w8_stage8 rl_ug_w8_stage8
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage8_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage8_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage8_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage8_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage8_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_stage8_5]
  exact ug_w8_stage8_6
private def cML_other_w8_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_other_w8_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem cMF_other_w8_stage8 : cFastB 34 34 16 147 34 34 = 323 := by decide +kernel
private theorem root_other_w8_stage8 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem cm_other_w8_stage8 : buildCMid 34 34 16 147 (nmin (113 + 1) 34) 0 = cML_other_w8_stage8 := by decide +kernel
private theorem rl_other_w8_stage8 : buildRInf 17 323 200 1 = rIL_other_w8_stage8 := by decide +kernel
private theorem other_w8_stage8_0 : pluckerChunk 113 34 34 16 147 17 17 cML_other_w8_stage8 rIL_other_w8_stage8 323 26 155 0 0 = (146741, 2912342) := by decide +kernel
private theorem other_w8_stage8_1 : pluckerChunk 113 34 34 16 147 17 17 cML_other_w8_stage8 rIL_other_w8_stage8 323 26 129 146741 2912342 = (691034, 17853417) := by decide +kernel
private theorem other_w8_stage8_2 : pluckerChunk 113 34 34 16 147 17 17 cML_other_w8_stage8 rIL_other_w8_stage8 323 26 103 691034 17853417 = (1067605, 37146847) := by decide +kernel
private theorem other_w8_stage8_3 : pluckerChunk 113 34 34 16 147 17 17 cML_other_w8_stage8 rIL_other_w8_stage8 323 26 77 1067605 37146847 = (1226084, 49186335) := by decide +kernel
private theorem other_w8_stage8_4 : pluckerChunk 113 34 34 16 147 17 17 cML_other_w8_stage8 rIL_other_w8_stage8 323 26 51 1226084 49186335 = (1235209, 50075401) := by decide +kernel
private theorem other_w8_stage8_5 : pluckerChunk 113 34 34 16 147 17 17 cML_other_w8_stage8 rIL_other_w8_stage8 323 26 25 1235209 50075401 = (1235209, 50075401) := by decide +kernel
private theorem other_w8_stage8_6 : pluckerChunk 113 34 34 16 147 17 17 cML_other_w8_stage8 rIL_other_w8_stage8 323 25 0 1235209 50075401 = (1235209, 50075401) := by decide +kernel
private theorem other_w8_stage8 : pluckerUGFast 113 34 34 16 147 17 = (1235209, 50075401) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_stage8 root_other_w8_stage8 cm_other_w8_stage8 rl_other_w8_stage8
  rw [show 34 + 147 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage8_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage8_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage8_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage8_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage8_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w8_stage8_5]
  exact other_w8_stage8_6
theorem w8_stage8 : skewCheck 2031 2340 25000 17 ⟨83,113,34,34,16,5,143⟩ = true :=
  skewCheck_of_vals stats_w8_stage8 rank_w8_stage8 other_w8_stage8 ug_w8_stage8 (by decide +kernel)

theorem w8_window_dimensions : windowCheck win704008 = true :=
  windowCheck_of_rows (W := win704008) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w8_window_dimensions

end Koala7000.MiddleBanks
