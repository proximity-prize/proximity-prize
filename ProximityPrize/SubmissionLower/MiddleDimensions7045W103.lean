import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704603 : WindowCert :=
  { lo := 1051, hi := 1080
    ones := ![
    ⟨213,290,94,94,44,6,64809⟩,
    ⟨213,290,94,94,44,6,64809⟩,
    ⟨213,290,94,94,44,6,64809⟩,
    ⟨213,290,94,94,44,6,64809⟩,
    ⟨213,290,94,94,44,6,64809⟩,
    ⟨213,290,94,94,44,6,64809⟩,
    ⟨299,407,132,132,62,9,857⟩,
    ⟨300,408,132,132,62,9,857⟩,
    ⟨300,408,132,132,62,10,941⟩,
    ⟨285,387,127,127,59,2,517⟩]
    h0 := ⟨106,144,45,45,21,5,162⟩
    h1 := ⟨106,144,45,45,21,5,162⟩
    mI := 0
    skI := ⟨106,204,65,65,30,4,5⟩
    mT := 0
    skT := ⟨106,278,94,94,44,6,5⟩
    mU := 0
    skU := ⟨106,278,94,94,44,6,5⟩
  }

private theorem stats_w103_7045_row0 : triStatsFast 290 94 94 44 = (559980, 93914460, 34050360) := by decide +kernel
private theorem rank_w103_7045_row0_0 : triRankChunk 213 94 94 44 70 221 0 = 809123 := by decide +kernel
private theorem rank_w103_7045_row0_1 : triRankChunk 213 94 94 44 70 151 809123 = 6664458 := by decide +kernel
private theorem rank_w103_7045_row0_2 : triRankChunk 213 94 94 44 70 81 6664458 = 22286529 := by decide +kernel
private theorem rank_w103_7045_row0_3 : triRankChunk 213 94 94 44 70 11 22286529 = 34394106 := by decide +kernel
private theorem rank_w103_7045_row0_4 : triRankChunk 213 94 94 44 11 0 34394106 = 34452879 := by decide +kernel
private theorem rank_w103_7045_row0 : triRankFastB 213 290 94 94 44 = 34452879 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 70 + 221 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row0_0]
  rw [show 221 = 70 + 151 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row0_1]
  rw [show 151 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row0_2]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row0_3]
  exact rank_w103_7045_row0_4
private def cML_ug_w103_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_ug_w103_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289]
private theorem cMF_ug_w103_7045_row0 : cFastB 94 94 44 384 94 94 = 2295 := by decide +kernel
private theorem root_ug_w103_7045_row0 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem cm_ug_w103_7045_row0 : buildCMid 94 94 44 384 (nmin (290 + 1) 94) 0 = cML_ug_w103_7045_row0 := by decide +kernel
private theorem rl_ug_w103_7045_row0 : buildRInf 6 2295 200 1 = rIL_ug_w103_7045_row0 := by decide +kernel
private theorem ug_w103_7045_row0_0 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 452 0 0 = (471793, 4163123) := by decide +kernel
private theorem ug_w103_7045_row0_1 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 426 471793 4163123 = (3328101, 36649635) := by decide +kernel
private theorem ug_w103_7045_row0_2 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 400 3328101 36649635 = (10425389, 137946739) := by decide +kernel
private theorem ug_w103_7045_row0_3 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 374 10425389 137946739 = (22690893, 358762677) := by decide +kernel
private theorem ug_w103_7045_row0_4 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 348 22690893 358762677 = (35438629, 747237648) := by decide +kernel
private theorem ug_w103_7045_row0_5 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 322 35438629 747237648 = (46954073, 1331347353) := by decide +kernel
private theorem ug_w103_7045_row0_6 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 296 46954073 1331347353 = (56990165, 2086787234) := by decide +kernel
private theorem ug_w103_7045_row0_7 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 270 56990165 2086787234 = (65477046, 2945029333) := by decide +kernel
private theorem ug_w103_7045_row0_8 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 244 65477046 2945029333 = (72412507, 3825705844) := by decide +kernel
private theorem ug_w103_7045_row0_9 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 218 72412507 3825705844 = (77796548, 4648142927) := by decide +kernel
private theorem ug_w103_7045_row0_10 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 192 77796548 4648142927 = (81629170, 5331666935) := by decide +kernel
private theorem ug_w103_7045_row0_11 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 166 81629170 5331666935 = (83939931, 5802015914) := by decide +kernel
private theorem ug_w103_7045_row0_12 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 140 83939931 5802015914 = (84959716, 6035147683) := by decide +kernel
private theorem ug_w103_7045_row0_13 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 114 84959716 6035147683 = (85163062, 6086794889) := by decide +kernel
private theorem ug_w103_7045_row0_14 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 88 85163062 6086794889 = (85163601, 6086947272) := by decide +kernel
private theorem ug_w103_7045_row0_15 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 62 85163601 6086947272 = (85163601, 6086947272) := by decide +kernel
private theorem ug_w103_7045_row0_16 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 36 85163601 6086947272 = (85163601, 6086947272) := by decide +kernel
private theorem ug_w103_7045_row0_17 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 26 10 85163601 6086947272 = (85163601, 6086947272) := by decide +kernel
private theorem ug_w103_7045_row0_18 : pluckerChunk 290 94 94 44 384 6 47 cML_ug_w103_7045_row0 rIL_ug_w103_7045_row0 2295 10 0 85163601 6086947272 = (85163601, 6086947272) := by decide +kernel
private theorem ug_w103_7045_row0 : pluckerUGFast 290 94 94 44 384 6 = (85163601, 6086947272) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_row0 root_ug_w103_7045_row0 cm_ug_w103_7045_row0 rl_ug_w103_7045_row0
  rw [show 94 + 384 = 26 + 452 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_0]
  rw [show 452 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_1]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_2]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_3]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_4]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_5]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_6]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_7]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_8]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_9]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_10]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_11]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_12]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_13]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_14]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_15]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_16]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row0_17]
  exact ug_w103_7045_row0_18
private theorem w103_7045_row0 : rowCheck 1051 1080 1 ⟨213,290,94,94,44,6,64809⟩ = true :=
  rowCheck_of_vals stats_w103_7045_row0 rank_w103_7045_row0 ug_w103_7045_row0 (by decide +kernel)

private theorem stats_w103_7045_row6 : triStatsFast 407 132 132 62 = (1529766, 360110793, 130780482) := by decide +kernel
private theorem rank_w103_7045_row6_0 : triRankChunk 299 132 132 62 70 338 0 = 1136817 := by decide +kernel
private theorem rank_w103_7045_row6_1 : triRankChunk 299 132 132 62 70 268 1136817 = 9068171 := by decide +kernel
private theorem rank_w103_7045_row6_2 : triRankChunk 299 132 132 62 70 198 9068171 = 31380401 := by decide +kernel
private theorem rank_w103_7045_row6_3 : triRankChunk 299 132 132 62 70 128 31380401 = 74131911 := by decide +kernel
private theorem rank_w103_7045_row6_4 : triRankChunk 299 132 132 62 70 58 74131911 = 123203822 := by decide +kernel
private theorem rank_w103_7045_row6_5 : triRankChunk 299 132 132 62 58 0 123203822 = 131972697 := by decide +kernel
private theorem rank_w103_7045_row6 : triRankFastB 299 407 132 132 62 = 131972697 := by
  apply triRankFastB_of_chunk
  rw [show 407 + 1 = 70 + 338 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row6_0]
  rw [show 338 = 70 + 268 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row6_1]
  rw [show 268 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row6_2]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row6_3]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row6_4]
  exact rank_w103_7045_row6_5
private def cML_ug_w103_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w103_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w103_7045_row6 : cFastB 132 132 62 539 132 132 = 4473 := by decide +kernel
private theorem root_ug_w103_7045_row6 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w103_7045_row6 : buildCMid 132 132 62 539 (nmin (407 + 1) 132) 0 = cML_ug_w103_7045_row6 := by decide +kernel
private theorem rl_ug_w103_7045_row6 : buildRInf 9 4473 200 1 = rIL_ug_w103_7045_row6 := by decide +kernel
private theorem ug_w103_7045_row6_0 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 645 0 0 = (668899, 7907066) := by decide +kernel
private theorem ug_w103_7045_row6_1 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 619 668899 7907066 = (4781943, 66943608) := by decide +kernel
private theorem ug_w103_7045_row6_2 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 593 4781943 66943608 = (15197429, 246208360) := by decide +kernel
private theorem ug_w103_7045_row6_3 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 567 15197429 246208360 = (34354759, 632871834) := by decide +kernel
private theorem ug_w103_7045_row6_4 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 541 34354759 632871834 = (64269970, 1328101716) := by decide +kernel
private theorem ug_w103_7045_row6_5 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 515 64269970 1328101716 = (100495992, 2434423087) := by decide +kernel
private theorem ug_w103_7045_row6_6 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 489 100495992 2434423087 = (134872239, 4035498066) := by decide +kernel
private theorem ug_w103_7045_row6_7 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 463 134872239 4035498066 = (166815988, 6180230112) := by decide +kernel
private theorem ug_w103_7045_row6_8 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 437 166815988 6180230112 = (195949317, 8833114648) := by decide +kernel
private theorem ug_w103_7045_row6_9 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 411 195949317 8833114648 = (222089279, 11883485599) := by decide +kernel
private theorem ug_w103_7045_row6_10 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 385 222089279 11883485599 = (245205528, 15180391068) := by decide +kernel
private theorem ug_w103_7045_row6_11 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 359 245205528 15180391068 = (265298029, 18566602221) := by decide +kernel
private theorem ug_w103_7045_row6_12 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 333 265298029 18566602221 = (282366782, 21884884162) := by decide +kernel
private theorem ug_w103_7045_row6_13 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 307 282366782 21884884162 = (296411787, 24978001995) := by decide +kernel
private theorem ug_w103_7045_row6_14 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 281 296411787 24978001995 = (307433044, 27688720824) := by decide +kernel
private theorem ug_w103_7045_row6_15 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 255 307433044 27688720824 = (315436904, 29861620852) := by decide +kernel
private theorem ug_w103_7045_row6_16 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 229 315436904 29861620852 = (320579665, 31388132625) := by decide +kernel
private theorem ug_w103_7045_row6_17 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 203 320579665 31388132625 = (323297107, 32264352871) := by decide +kernel
private theorem ug_w103_7045_row6_18 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 177 323297107 32264352871 = (324257118, 32599714126) := by decide +kernel
private theorem ug_w103_7045_row6_19 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 151 324257118 32599714126 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w103_7045_row6_20 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 125 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w103_7045_row6_21 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 99 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w103_7045_row6_22 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 73 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w103_7045_row6_23 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 47 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w103_7045_row6_24 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 26 21 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w103_7045_row6_25 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w103_7045_row6 rIL_ug_w103_7045_row6 4473 21 0 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w103_7045_row6 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_row6 root_ug_w103_7045_row6 cm_ug_w103_7045_row6 rl_ug_w103_7045_row6
  rw [show 132 + 539 = 26 + 645 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_0]
  rw [show 645 = 26 + 619 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_1]
  rw [show 619 = 26 + 593 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_2]
  rw [show 593 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_3]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_4]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_5]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_6]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_7]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_8]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_9]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_10]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_11]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_12]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_13]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_14]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_15]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_16]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_17]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_18]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_19]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_20]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_21]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_22]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_23]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row6_24]
  exact ug_w103_7045_row6_25
private theorem w103_7045_row6 : rowCheck 1051 1080 1 ⟨299,407,132,132,62,9,857⟩ = true :=
  rowCheck_of_vals stats_w103_7045_row6 rank_w103_7045_row6 ug_w103_7045_row6 (by decide +kernel)

private theorem stats_w103_7045_row7 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w103_7045_row7_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w103_7045_row7_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w103_7045_row7_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w103_7045_row7_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w103_7045_row7_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w103_7045_row7_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w103_7045_row7 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row7_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row7_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row7_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row7_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row7_4]
  exact rank_w103_7045_row7_5
private def cML_ug_w103_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w103_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w103_7045_row7 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w103_7045_row7 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w103_7045_row7 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w103_7045_row7 := by decide +kernel
private theorem rl_ug_w103_7045_row7 : buildRInf 9 4473 200 1 = rIL_ug_w103_7045_row7 := by decide +kernel
private theorem ug_w103_7045_row7_0 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w103_7045_row7_1 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w103_7045_row7_2 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w103_7045_row7_3 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w103_7045_row7_4 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w103_7045_row7_5 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem ug_w103_7045_row7_6 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem ug_w103_7045_row7_7 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem ug_w103_7045_row7_8 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem ug_w103_7045_row7_9 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem ug_w103_7045_row7_10 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem ug_w103_7045_row7_11 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem ug_w103_7045_row7_12 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem ug_w103_7045_row7_13 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem ug_w103_7045_row7_14 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem ug_w103_7045_row7_15 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem ug_w103_7045_row7_16 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem ug_w103_7045_row7_17 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem ug_w103_7045_row7_18 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem ug_w103_7045_row7_19 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w103_7045_row7_20 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w103_7045_row7_21 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w103_7045_row7_22 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w103_7045_row7_23 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w103_7045_row7_24 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w103_7045_row7_25 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w103_7045_row7 rIL_ug_w103_7045_row7 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w103_7045_row7 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_row7 root_ug_w103_7045_row7 cm_ug_w103_7045_row7 rl_ug_w103_7045_row7
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row7_24]
  exact ug_w103_7045_row7_25
private theorem w103_7045_row7 : rowCheck 1051 1080 1 ⟨300,408,132,132,62,9,857⟩ = true :=
  rowCheck_of_vals stats_w103_7045_row7 rank_w103_7045_row7 ug_w103_7045_row7 (by decide +kernel)

private theorem stats_w103_7045_row8 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w103_7045_row8_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w103_7045_row8_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w103_7045_row8_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w103_7045_row8_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w103_7045_row8_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w103_7045_row8_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w103_7045_row8 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row8_4]
  exact rank_w103_7045_row8_5
private def cML_ug_w103_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w103_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459]
private theorem cMF_ug_w103_7045_row8 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w103_7045_row8 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w103_7045_row8 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w103_7045_row8 := by decide +kernel
private theorem rl_ug_w103_7045_row8 : buildRInf 10 4473 200 1 = rIL_ug_w103_7045_row8 := by decide +kernel
private theorem ug_w103_7045_row8_0 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 646 0 0 = (668899, 8575965) := by decide +kernel
private theorem ug_w103_7045_row8_1 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 620 668899 8575965 = (4781943, 71725551) := by decide +kernel
private theorem ug_w103_7045_row8_2 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 594 4781943 71725551 = (15197429, 261405789) := by decide +kernel
private theorem ug_w103_7045_row8_3 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 568 15197429 261405789 = (34354759, 667226593) := by decide +kernel
private theorem ug_w103_7045_row8_4 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 542 34354759 667226593 = (64269957, 1392375839) := by decide +kernel
private theorem ug_w103_7045_row8_5 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 516 64269957 1392375839 = (100476004, 2540312618) := by decide +kernel
private theorem ug_w103_7045_row8_6 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 490 100476004 2540312618 = (134780510, 4193316778) := by decide +kernel
private theorem ug_w103_7045_row8_7 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 464 134780510 4193316778 = (166608818, 6393982474) := by decide +kernel
private theorem ug_w103_7045_row8_8 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 438 166608818 6393982474 = (195603776, 9098471576) := by decide +kernel
private theorem ug_w103_7045_row8_9 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 412 195603776 9098471576 = (221597726, 12191462021) := by decide +kernel
private theorem ug_w103_7045_row8_10 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 386 221597726 12191462021 = (244567933, 15520374257) := by decide +kernel
private theorem ug_w103_7045_row8_11 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 360 244567933 15520374257 = (264514392, 18927974245) := by decide +kernel
private theorem ug_w103_7045_row8_12 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 334 264514392 18927974245 = (281437103, 22257027089) := by decide +kernel
private theorem ug_w103_7045_row8_13 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 308 281437103 22257027089 = (295336066, 25350297893) := by decide +kernel
private theorem ug_w103_7045_row8_14 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 282 295336066 25350297893 = (306211281, 28050551761) := by decide +kernel
private theorem ug_w103_7045_row8_15 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 256 306211281 28050551761 = (314069183, 30202405075) := by decide +kernel
private theorem ug_w103_7045_row8_16 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 230 314069183 30202405075 = (319072363, 31699518019) := by decide +kernel
private theorem ug_w103_7045_row8_17 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 204 319072363 31699518019 = (321673208, 32544598876) := by decide +kernel
private theorem ug_w103_7045_row8_18 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 178 321673208 32544598876 = (322557182, 32855711289) := by decide +kernel
private theorem ug_w103_7045_row8_19 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 152 322557182 32855711289 = (322634677, 32885128200) := by decide +kernel
private theorem ug_w103_7045_row8_20 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 126 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem ug_w103_7045_row8_21 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 100 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem ug_w103_7045_row8_22 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 74 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem ug_w103_7045_row8_23 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 48 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem ug_w103_7045_row8_24 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 26 22 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem ug_w103_7045_row8_25 : pluckerChunk 408 132 132 62 540 10 66 cML_ug_w103_7045_row8 rIL_ug_w103_7045_row8 4473 22 0 322634677 32885128200 = (322634677, 32885128200) := by decide +kernel
private theorem ug_w103_7045_row8 : pluckerUGFast 408 132 132 62 540 10 = (322634677, 32885128200) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_row8 root_ug_w103_7045_row8 cm_ug_w103_7045_row8 rl_ug_w103_7045_row8
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row8_24]
  exact ug_w103_7045_row8_25
private theorem w103_7045_row8 : rowCheck 1051 1080 1 ⟨300,408,132,132,62,10,941⟩ = true :=
  rowCheck_of_vals stats_w103_7045_row8 rank_w103_7045_row8 ug_w103_7045_row8 (by decide +kernel)

private theorem stats_w103_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w103_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w103_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w103_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w103_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w103_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w103_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w103_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row9_4]
  exact rank_w103_7045_row9_5
private def cML_ug_w103_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w103_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w103_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w103_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w103_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w103_7045_row9 := by decide +kernel
private theorem rl_ug_w103_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w103_7045_row9 := by decide +kernel
private theorem ug_w103_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w103_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w103_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w103_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w103_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w103_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w103_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w103_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w103_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w103_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w103_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w103_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w103_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w103_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w103_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w103_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w103_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w103_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w103_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w103_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w103_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w103_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w103_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w103_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w103_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w103_7045_row9 rIL_ug_w103_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w103_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_row9 root_ug_w103_7045_row9 cm_ug_w103_7045_row9 rl_ug_w103_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row9_23]
  exact ug_w103_7045_row9_24
private theorem w103_7045_row9 : rowCheck 1051 1080 1 ⟨285,387,127,127,59,2,517⟩ = true :=
  rowCheck_of_vals stats_w103_7045_row9 rank_w103_7045_row9 ug_w103_7045_row9 (by decide +kernel)

private theorem stats_w103_7045_row10 : triStatsFast 144 45 45 21 = (67375, 5583600, 1955690) := by decide +kernel
private theorem rank_w103_7045_row10_0 : triRankChunk 106 45 45 21 70 75 0 = 398223 := by decide +kernel
private theorem rank_w103_7045_row10_1 : triRankChunk 106 45 45 21 70 5 398223 = 2088298 := by decide +kernel
private theorem rank_w103_7045_row10_2 : triRankChunk 106 45 45 21 5 0 2088298 = 2091903 := by decide +kernel
private theorem rank_w103_7045_row10 : triRankFastB 106 144 45 45 21 = 2091903 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row10_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_row10_1]
  exact rank_w103_7045_row10_2
private def cML_ug_w103_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 340, 360, 379, 397, 414, 430, 445, 459, 472, 484, 495, 505, 514, 522, 529, 535, 540, 544, 547, 549]
private def rIL_ug_w103_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531]
private theorem cMF_ug_w103_7045_row10 : cFastB 45 45 21 189 45 45 = 550 := by decide +kernel
private theorem root_ug_w103_7045_row10 : Nat.sqrt 550 = 23 := by decide +kernel
private theorem cm_ug_w103_7045_row10 : buildCMid 45 45 21 189 (nmin (144 + 1) 45) 0 = cML_ug_w103_7045_row10 := by decide +kernel
private theorem rl_ug_w103_7045_row10 : buildRInf 5 550 200 1 = rIL_ug_w103_7045_row10 := by decide +kernel
private theorem ug_w103_7045_row10_0 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 208 0 0 = (221088, 1732380) := by decide +kernel
private theorem ug_w103_7045_row10_1 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 182 221088 1732380 = (1420668, 14845581) := by decide +kernel
private theorem ug_w103_7045_row10_2 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 156 1420668 14845581 = (2803264, 49961732) := by decide +kernel
private theorem ug_w103_7045_row10_3 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 130 2803264 49961732 = (3824934, 101306337) := by decide +kernel
private theorem ug_w103_7045_row10_4 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 104 3824934 101306337 = (4474804, 150565482) := by decide +kernel
private theorem ug_w103_7045_row10_5 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 78 4474804 150565482 = (4757379, 178916519) := by decide +kernel
private theorem ug_w103_7045_row10_6 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 52 4757379 178916519 = (4789989, 182898024) := by decide +kernel
private theorem ug_w103_7045_row10_7 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 26 4789989 182898024 = (4789989, 182898024) := by decide +kernel
private theorem ug_w103_7045_row10_8 : pluckerChunk 144 45 45 21 189 5 23 cML_ug_w103_7045_row10 rIL_ug_w103_7045_row10 550 26 0 4789989 182898024 = (4789989, 182898024) := by decide +kernel
private theorem ug_w103_7045_row10 : pluckerUGFast 144 45 45 21 189 5 = (4789989, 182898024) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_row10 root_ug_w103_7045_row10 cm_ug_w103_7045_row10 rl_ug_w103_7045_row10
  rw [show 45 + 189 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_row10_7]
  exact ug_w103_7045_row10_8
private theorem w103_7045_row10 : rowCheck 1051 1080 2 ⟨106,144,45,45,21,5,162⟩ = true :=
  rowCheck_of_vals stats_w103_7045_row10 rank_w103_7045_row10 ug_w103_7045_row10 (by decide +kernel)

private theorem stats_w103_7045_stage0 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w103_7045_stage0_0 : triRankChunk 146 63 63 30 70 130 0 = 530788 := by decide +kernel
private theorem rank_w103_7045_stage0_1 : triRankChunk 146 63 63 30 70 60 530788 = 4405223 := by decide +kernel
private theorem rank_w103_7045_stage0_2 : triRankChunk 146 63 63 30 60 0 4405223 = 7525391 := by decide +kernel
private theorem rank_w103_7045_stage0 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage0_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage0_1]
  exact rank_w103_7045_stage0_2
private def cML_ug_w103_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_ug_w103_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w103_7045_stage0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_ug_w103_7045_stage0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_ug_w103_7045_stage0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_ug_w103_7045_stage0 := by decide +kernel
private theorem rl_ug_w103_7045_stage0 : buildRInf 36 1054 200 1 = rIL_ug_w103_7045_stage0 := by decide +kernel
private theorem ug_w103_7045_stage0_0 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 299 0 0 = (262584, 10196724) := by decide +kernel
private theorem ug_w103_7045_stage0_1 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 273 262584 10196724 = (1784988, 73271859) := by decide +kernel
private theorem ug_w103_7045_stage0_2 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 247 1784988 73271859 = (4873903, 221848881) := by decide +kernel
private theorem ug_w103_7045_stage0_3 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 221 4873903 221848881 = (7531805, 411717560) := by decide +kernel
private theorem ug_w103_7045_stage0_4 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 195 7531805 411717560 = (9477203, 601215115) := by decide +kernel
private theorem ug_w103_7045_stage0_5 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 169 9477203 601215115 = (10710097, 753291338) := by decide +kernel
private theorem ug_w103_7045_stage0_6 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 143 10710097 753291338 = (11238632, 832102615) := by decide +kernel
private theorem ug_w103_7045_stage0_7 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 117 11238632 832102615 = (11290508, 841115469) := by decide +kernel
private theorem ug_w103_7045_stage0_8 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 91 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem ug_w103_7045_stage0_9 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 65 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem ug_w103_7045_stage0_10 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 39 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem ug_w103_7045_stage0_11 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 26 13 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem ug_w103_7045_stage0_12 : pluckerChunk 199 63 63 30 262 36 32 cML_ug_w103_7045_stage0 rIL_ug_w103_7045_stage0 1054 13 0 11290508 841115469 = (11290508, 841115469) := by decide +kernel
private theorem ug_w103_7045_stage0 : pluckerUGFast 199 63 63 30 262 36 = (11290508, 841115469) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_stage0 root_ug_w103_7045_stage0 cm_ug_w103_7045_stage0 rl_ug_w103_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage0_11]
  exact ug_w103_7045_stage0_12
private def cML_other_w103_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_other_w103_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036]
private theorem cMF_other_w103_7045_stage0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_other_w103_7045_stage0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_other_w103_7045_stage0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_other_w103_7045_stage0 := by decide +kernel
private theorem rl_other_w103_7045_stage0 : buildRInf 16 1054 200 1 = rIL_other_w103_7045_stage0 := by decide +kernel
private theorem other_w103_7045_stage0_0 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 299 0 0 = (297164, 5595624) := by decide +kernel
private theorem other_w103_7045_stage0_1 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 273 297164 5595624 = (2040048, 42920619) := by decide +kernel
private theorem other_w103_7045_stage0_2 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 247 2040048 42920619 = (5655037, 141952547) := by decide +kernel
private theorem other_w103_7045_stage0_3 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 221 5655037 141952547 = (8917518, 302624512) := by decide +kernel
private theorem other_w103_7045_stage0_4 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 195 8917518 302624512 = (11468326, 494320263) := by decide +kernel
private theorem other_w103_7045_stage0_5 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 169 11468326 494320263 = (13306630, 680076002) := by decide +kernel
private theorem other_w103_7045_stage0_6 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 143 13306630 680076002 = (14432430, 822841515) := by decide +kernel
private theorem other_w103_7045_stage0_7 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 117 14432430 822841515 = (14869930, 889372896) := by decide +kernel
private theorem other_w103_7045_stage0_8 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 91 14869930 889372896 = (14907670, 896014143) := by decide +kernel
private theorem other_w103_7045_stage0_9 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 65 14907670 896014143 = (14907670, 896014143) := by decide +kernel
private theorem other_w103_7045_stage0_10 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 39 14907670 896014143 = (14907670, 896014143) := by decide +kernel
private theorem other_w103_7045_stage0_11 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 26 13 14907670 896014143 = (14907670, 896014143) := by decide +kernel
private theorem other_w103_7045_stage0_12 : pluckerChunk 199 63 63 30 262 16 32 cML_other_w103_7045_stage0 rIL_other_w103_7045_stage0 1054 13 0 14907670 896014143 = (14907670, 896014143) := by decide +kernel
private theorem other_w103_7045_stage0 : pluckerUGFast 199 63 63 30 262 16 = (14907670, 896014143) := by
  apply pluckerUGFast_of_chunk cMF_other_w103_7045_stage0 root_other_w103_7045_stage0 cm_other_w103_7045_stage0 rl_other_w103_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage0_11]
  exact other_w103_7045_stage0_12
theorem w103_7045_stage0 : skewCheck 1051 1080 25000 16 ⟨146,199,63,63,30,36,212⟩ = true :=
  skewCheck_of_vals stats_w103_7045_stage0 rank_w103_7045_stage0 other_w103_7045_stage0 ug_w103_7045_stage0 (by decide +kernel)

private theorem stats_w103_7045_stage1 : triStatsFast 195 62 62 28 = (167475, 18837385, 6691895) := by decide +kernel
private theorem rank_w103_7045_stage1_0 : triRankChunk 143 62 62 28 70 126 0 = 523676 := by decide +kernel
private theorem rank_w103_7045_stage1_1 : triRankChunk 143 62 62 28 70 56 523676 = 4312777 := by decide +kernel
private theorem rank_w103_7045_stage1_2 : triRankChunk 143 62 62 28 56 0 4312777 = 6942369 := by decide +kernel
private theorem rank_w103_7045_stage1 : triRankFastB 143 195 62 62 28 = 6942369 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage1_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage1_1]
  exact rank_w103_7045_stage1_2
private def cML_ug_w103_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_ug_w103_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891, 936, 982]
private theorem cMF_ug_w103_7045_stage1 : cFastB 62 62 28 257 62 62 = 1015 := by decide +kernel
private theorem root_ug_w103_7045_stage1 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem cm_ug_w103_7045_stage1 : buildCMid 62 62 28 257 (nmin (195 + 1) 62) 0 = cML_ug_w103_7045_stage1 := by decide +kernel
private theorem rl_ug_w103_7045_stage1 : buildRInf 27 1015 200 1 = rIL_ug_w103_7045_stage1 := by decide +kernel
private theorem ug_w103_7045_stage1_0 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 293 0 0 = (271229, 8091208) := by decide +kernel
private theorem ug_w103_7045_stage1_1 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 267 271229 8091208 = (1848753, 59245512) := by decide +kernel
private theorem ug_w103_7045_stage1_2 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 241 1848753 59245512 = (4984624, 183224313) := by decide +kernel
private theorem ug_w103_7045_stage1_3 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 215 4984624 183224313 = (7667733, 352890329) := by decide +kernel
private theorem ug_w103_7045_stage1_4 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 189 7667733 352890329 = (9664702, 531025273) := by decide +kernel
private theorem ug_w103_7045_stage1_5 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 163 9664702 531025273 = (10975531, 681949865) := by decide +kernel
private theorem ug_w103_7045_stage1_6 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 137 10975531 681949865 = (11602621, 770316880) := by decide +kernel
private theorem ug_w103_7045_stage1_7 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 111 11602621 770316880 = (11697682, 786051752) := by decide +kernel
private theorem ug_w103_7045_stage1_8 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 85 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w103_7045_stage1_9 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 59 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w103_7045_stage1_10 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 33 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w103_7045_stage1_11 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 26 7 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w103_7045_stage1_12 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w103_7045_stage1 rIL_ug_w103_7045_stage1 1015 7 0 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w103_7045_stage1 : pluckerUGFast 195 62 62 28 257 27 = (11697682, 786051752) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_stage1 root_ug_w103_7045_stage1 cm_ug_w103_7045_stage1 rl_ug_w103_7045_stage1
  rw [show 62 + 257 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_0]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_1]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_2]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_3]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_4]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_5]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_6]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_7]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_8]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_9]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_10]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage1_11]
  exact ug_w103_7045_stage1_12
private def cML_other_w103_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_other_w103_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912, 951, 990]
private theorem cMF_other_w103_7045_stage1 : cFastB 62 62 28 257 62 62 = 1015 := by decide +kernel
private theorem root_other_w103_7045_stage1 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem cm_other_w103_7045_stage1 : buildCMid 62 62 28 257 (nmin (195 + 1) 62) 0 = cML_other_w103_7045_stage1 := by decide +kernel
private theorem rl_other_w103_7045_stage1 : buildRInf 19 1015 200 1 = rIL_other_w103_7045_stage1 := by decide +kernel
private theorem other_w103_7045_stage1_0 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 293 0 0 = (285061, 6223104) := by decide +kernel
private theorem other_w103_7045_stage1_1 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 267 285061 6223104 = (1950777, 46900968) := by decide +kernel
private theorem other_w103_7045_stage1_2 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 241 1950777 46900968 = (5294893, 151047038) := by decide +kernel
private theorem other_w103_7045_stage1_3 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 215 5294893 151047038 = (8214983, 309277625) := by decide +kernel
private theorem other_w103_7045_stage1_4 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 189 8214983 309277625 = (10448968, 488298675) := by decide +kernel
private theorem other_w103_7045_stage1_5 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 163 10448968 488298675 = (11996813, 652434205) := by decide +kernel
private theorem other_w103_7045_stage1_6 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 137 11996813 652434205 = (12858599, 766014547) := by decide +kernel
private theorem other_w103_7045_stage1_7 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 111 12858599 766014547 = (13098618, 803673878) := by decide +kernel
private theorem other_w103_7045_stage1_8 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 85 13098618 803673878 = (13102748, 804426478) := by decide +kernel
private theorem other_w103_7045_stage1_9 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 59 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w103_7045_stage1_10 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 33 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w103_7045_stage1_11 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 26 7 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w103_7045_stage1_12 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w103_7045_stage1 rIL_other_w103_7045_stage1 1015 7 0 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w103_7045_stage1 : pluckerUGFast 195 62 62 28 257 19 = (13102748, 804426478) := by
  apply pluckerUGFast_of_chunk cMF_other_w103_7045_stage1 root_other_w103_7045_stage1 cm_other_w103_7045_stage1 rl_other_w103_7045_stage1
  rw [show 62 + 257 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_0]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_1]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_2]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_3]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_4]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_5]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_6]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_7]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_8]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_9]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_10]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage1_11]
  exact other_w103_7045_stage1_12
theorem w103_7045_stage1 : skewCheck 1051 1080 25000 19 ⟨143,195,62,62,28,27,196⟩ = true :=
  skewCheck_of_vals stats_w103_7045_stage1 rank_w103_7045_stage1 other_w103_7045_stage1 ug_w103_7045_stage1 (by decide +kernel)

private theorem stats_w103_7045_stage2 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem rank_w103_7045_stage2_0 : triRankChunk 139 60 60 28 70 120 0 = 519413 := by decide +kernel
private theorem rank_w103_7045_stage2_1 : triRankChunk 139 60 60 28 70 50 519413 = 4196095 := by decide +kernel
private theorem rank_w103_7045_stage2_2 : triRankChunk 139 60 60 28 50 0 4196095 = 6196489 := by decide +kernel
private theorem rank_w103_7045_stage2 : triRankFastB 139 189 60 60 28 = 6196489 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage2_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage2_1]
  exact rank_w103_7045_stage2_2
private def cML_ug_w103_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_ug_w103_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936]
private theorem cMF_ug_w103_7045_stage2 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_ug_w103_7045_stage2 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_ug_w103_7045_stage2 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_ug_w103_7045_stage2 := by decide +kernel
private theorem rl_ug_w103_7045_stage2 : buildRInf 23 957 200 1 = rIL_ug_w103_7045_stage2 := by decide +kernel
private theorem ug_w103_7045_stage2_0 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 283 0 0 = (267771, 6917028) := by decide +kernel
private theorem ug_w103_7045_stage2_1 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 257 267771 6917028 = (1823247, 51137106) := by decide +kernel
private theorem ug_w103_7045_stage2_2 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 231 1823247 51137106 = (4785525, 158892235) := by decide +kernel
private theorem ug_w103_7045_stage2_3 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 205 4785525 158892235 = (7253744, 308590212) := by decide +kernel
private theorem ug_w103_7045_stage2_4 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 179 7253744 308590212 = (9075031, 466306225) := by decide +kernel
private theorem ug_w103_7045_stage2_5 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 153 9075031 466306225 = (10249386, 598399810) := by decide +kernel
private theorem ug_w103_7045_stage2_6 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 127 10249386 598399810 = (10780905, 671798664) := by decide +kernel
private theorem ug_w103_7045_stage2_7 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 101 10780905 671798664 = (10846295, 682413166) := by decide +kernel
private theorem ug_w103_7045_stage2_8 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 75 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w103_7045_stage2_9 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 49 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w103_7045_stage2_10 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 26 23 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w103_7045_stage2_11 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w103_7045_stage2 rIL_ug_w103_7045_stage2 957 23 0 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w103_7045_stage2 : pluckerUGFast 189 60 60 28 249 23 = (10846295, 682413166) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_stage2 root_ug_w103_7045_stage2 cm_ug_w103_7045_stage2 rl_ug_w103_7045_stage2
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage2_10]
  exact ug_w103_7045_stage2_11
private def cML_other_w103_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_other_w103_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947]
private theorem cMF_other_w103_7045_stage2 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_other_w103_7045_stage2 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_other_w103_7045_stage2 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_other_w103_7045_stage2 := by decide +kernel
private theorem rl_other_w103_7045_stage2 : buildRInf 21 957 200 1 = rIL_other_w103_7045_stage2 := by decide +kernel
private theorem other_w103_7045_stage2_0 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 283 0 0 = (271229, 6463834) := by decide +kernel
private theorem other_w103_7045_stage2_1 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 257 271229 6463834 = (1848753, 48152994) := by decide +kernel
private theorem other_w103_7045_stage2_2 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 231 1848753 48152994 = (4861611, 151363473) := by decide +kernel
private theorem other_w103_7045_stage2_3 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 205 4861611 151363473 = (7385704, 298741366) := by decide +kernel
private theorem other_w103_7045_stage2_4 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 179 7385704 298741366 = (9262865, 457042743) := by decide +kernel
private theorem other_w103_7045_stage2_5 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 153 9262865 457042743 = (10493094, 592627140) := by decide +kernel
private theorem other_w103_7045_stage2_6 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 127 10493094 592627140 = (11078792, 672180572) := by decide +kernel
private theorem other_w103_7045_stage2_7 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 101 11078792 672180572 = (11167880, 686444721) := by decide +kernel
private theorem other_w103_7045_stage2_8 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 75 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w103_7045_stage2_9 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 49 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w103_7045_stage2_10 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 26 23 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w103_7045_stage2_11 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w103_7045_stage2 rIL_other_w103_7045_stage2 957 23 0 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w103_7045_stage2 : pluckerUGFast 189 60 60 28 249 21 = (11167880, 686444721) := by
  apply pluckerUGFast_of_chunk cMF_other_w103_7045_stage2 root_other_w103_7045_stage2 cm_other_w103_7045_stage2 rl_other_w103_7045_stage2
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage2_10]
  exact other_w103_7045_stage2_11
theorem w103_7045_stage2 : skewCheck 1051 1080 25000 21 ⟨139,189,60,60,28,23,206⟩ = true :=
  skewCheck_of_vals stats_w103_7045_stage2 rank_w103_7045_stage2 other_w103_7045_stage2 ug_w103_7045_stage2 (by decide +kernel)

private theorem stats_w103_7045_stage3 : triStatsFast 204 65 65 30 = (192510, 22659450, 8078910) := by decide +kernel
private theorem rank_w103_7045_stage3_0 : triRankChunk 150 65 65 30 70 135 0 = 559098 := by decide +kernel
private theorem rank_w103_7045_stage3_1 : triRankChunk 150 65 65 30 70 65 559098 = 4599765 := by decide +kernel
private theorem rank_w103_7045_stage3_2 : triRankChunk 150 65 65 30 65 0 4599765 = 8395095 := by decide +kernel
private theorem rank_w103_7045_stage3 : triRankFastB 150 204 65 65 30 = 8395095 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage3_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage3_1]
  exact rank_w103_7045_stage3_2
private def cML_ug_w103_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_ug_w103_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090]
private theorem cMF_ug_w103_7045_stage3 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem root_ug_w103_7045_stage3 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_ug_w103_7045_stage3 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_ug_w103_7045_stage3 := by decide +kernel
private theorem rl_ug_w103_7045_stage3 : buildRInf 22 1116 200 1 = rIL_ug_w103_7045_stage3 := by decide +kernel
private theorem ug_w103_7045_stage3_0 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 308 0 0 = (295435, 7335705) := by decide +kernel
private theorem ug_w103_7045_stage3_1 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 282 295435 7335705 = (2027295, 54816963) := by decide +kernel
private theorem ug_w103_7045_stage3_2 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 256 2027295 54816963 = (5731280, 176961631) := by decide +kernel
private theorem ug_w103_7045_stage3_3 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 230 5731280 176961631 = (9140828, 364137387) := by decide +kernel
private theorem ug_w103_7045_stage3_4 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 204 9140828 364137387 = (11796026, 578854929) := by decide +kernel
private theorem ug_w103_7045_stage3_5 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 178 11796026 578854929 = (13696808, 781891191) := by decide +kernel
private theorem ug_w103_7045_stage3_6 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 152 13696808 781891191 = (14843174, 934016415) := by decide +kernel
private theorem ug_w103_7045_stage3_7 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 126 14843174 934016415 = (15263680, 1000573614) := by decide +kernel
private theorem ug_w103_7045_stage3_8 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 100 15263680 1000573614 = (15289844, 1005361261) := by decide +kernel
private theorem ug_w103_7045_stage3_9 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 74 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
private theorem ug_w103_7045_stage3_10 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 48 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
private theorem ug_w103_7045_stage3_11 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 26 22 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
private theorem ug_w103_7045_stage3_12 : pluckerChunk 204 65 65 30 269 22 33 cML_ug_w103_7045_stage3 rIL_ug_w103_7045_stage3 1116 22 0 15289844 1005361261 = (15289844, 1005361261) := by decide +kernel
private theorem ug_w103_7045_stage3 : pluckerUGFast 204 65 65 30 269 22 = (15289844, 1005361261) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_stage3 root_ug_w103_7045_stage3 cm_ug_w103_7045_stage3 rl_ug_w103_7045_stage3
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage3_11]
  exact ug_w103_7045_stage3_12
private def cML_other_w103_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_other_w103_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909, 957, 1006, 1055, 1105]
private theorem cMF_other_w103_7045_stage3 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem root_other_w103_7045_stage3 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_other_w103_7045_stage3 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_other_w103_7045_stage3 := by decide +kernel
private theorem rl_other_w103_7045_stage3 : buildRInf 30 1116 200 1 = rIL_other_w103_7045_stage3 := by decide +kernel
private theorem other_w103_7045_stage3_0 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 308 0 0 = (281603, 9245305) := by decide +kernel
private theorem other_w103_7045_stage3_1 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 282 281603 9245305 = (1925271, 67467579) := by decide +kernel
private theorem other_w103_7045_stage3_2 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 256 1925271 67467579 = (5413209, 211218377) := by decide +kernel
private theorem other_w103_7045_stage3_3 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 230 5413209 211218377 = (8570129, 412178903) := by decide +kernel
private theorem other_w103_7045_stage3_4 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 204 8570129 412178903 = (10972633, 627547693) := by decide +kernel
private theorem other_w103_7045_stage3_5 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 178 10972633 627547693 = (12620721, 818095115) := by decide +kernel
private theorem other_w103_7045_stage3_6 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 152 12620721 818095115 = (13514649, 944622649) := by decide +kernel
private theorem other_w103_7045_stage3_7 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 126 13514649 944622649 = (13737165, 981778906) := by decide +kernel
private theorem other_w103_7045_stage3_8 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 100 13737165 981778906 = (13738319, 982003836) := by decide +kernel
private theorem other_w103_7045_stage3_9 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 74 13738319 982003836 = (13738319, 982003836) := by decide +kernel
private theorem other_w103_7045_stage3_10 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 48 13738319 982003836 = (13738319, 982003836) := by decide +kernel
private theorem other_w103_7045_stage3_11 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 26 22 13738319 982003836 = (13738319, 982003836) := by decide +kernel
private theorem other_w103_7045_stage3_12 : pluckerChunk 204 65 65 30 269 30 33 cML_other_w103_7045_stage3 rIL_other_w103_7045_stage3 1116 22 0 13738319 982003836 = (13738319, 982003836) := by decide +kernel
private theorem other_w103_7045_stage3 : pluckerUGFast 204 65 65 30 269 30 = (13738319, 982003836) := by
  apply pluckerUGFast_of_chunk cMF_other_w103_7045_stage3 root_other_w103_7045_stage3 cm_other_w103_7045_stage3 rl_other_w103_7045_stage3
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage3_11]
  exact other_w103_7045_stage3_12
theorem w103_7045_stage3 : skewCheck 1051 1080 25000 30 ⟨150,204,65,65,30,22,216⟩ = true :=
  skewCheck_of_vals stats_w103_7045_stage3 rank_w103_7045_stage3 other_w103_7045_stage3 ug_w103_7045_stage3 (by decide +kernel)

private theorem stats_w103_7045_stage4 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem rank_w103_7045_stage4_0 : triRankChunk 135 58 58 26 70 115 0 = 487084 := by decide +kernel
private theorem rank_w103_7045_stage4_1 : triRankChunk 135 58 58 26 70 45 487084 = 3942459 := by decide +kernel
private theorem rank_w103_7045_stage4_2 : triRankChunk 135 58 58 26 45 0 3942459 = 5453679 := by decide +kernel
private theorem rank_w103_7045_stage4 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage4_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w103_7045_stage4_1]
  exact rank_w103_7045_stage4_2
private def cML_ug_w103_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_ug_w103_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883]
private theorem cMF_ug_w103_7045_stage4 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_ug_w103_7045_stage4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_ug_w103_7045_stage4 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_ug_w103_7045_stage4 := by decide +kernel
private theorem rl_ug_w103_7045_stage4 : buildRInf 13 891 200 1 = rIL_ug_w103_7045_stage4 := by decide +kernel
private theorem ug_w103_7045_stage4_0 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 274 0 0 = (276416, 4376028) := by decide +kernel
private theorem ug_w103_7045_stage4_1 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 248 276416 4376028 = (1887012, 34050471) := by decide +kernel
private theorem ug_w103_7045_stage4_2 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 222 1887012 34050471 = (4819700, 111963541) := by decide +kernel
private theorem ug_w103_7045_stage4_3 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 196 4819700 111963541 = (7264559, 234585005) := by decide +kernel
private theorem ug_w103_7045_stage4_4 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 170 7264559 234585005 = (9107270, 374710952) := by decide +kernel
private theorem ug_w103_7045_stage4_5 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 144 9107270 374710952 = (10347665, 501036359) := by decide +kernel
private theorem ug_w103_7045_stage4_6 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 118 10347665 501036359 = (10986659, 582362576) := by decide +kernel
private theorem ug_w103_7045_stage4_7 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 92 10986659 582362576 = (11125992, 603470179) := by decide +kernel
private theorem ug_w103_7045_stage4_8 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 66 11125992 603470179 = (11126408, 603543998) := by decide +kernel
private theorem ug_w103_7045_stage4_9 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 40 11126408 603543998 = (11126408, 603543998) := by decide +kernel
private theorem ug_w103_7045_stage4_10 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 26 14 11126408 603543998 = (11126408, 603543998) := by decide +kernel
private theorem ug_w103_7045_stage4_11 : pluckerChunk 184 58 58 26 242 13 29 cML_ug_w103_7045_stage4 rIL_ug_w103_7045_stage4 891 14 0 11126408 603543998 = (11126408, 603543998) := by decide +kernel
private theorem ug_w103_7045_stage4 : pluckerUGFast 184 58 58 26 242 13 = (11126408, 603543998) := by
  apply pluckerUGFast_of_chunk cMF_ug_w103_7045_stage4 root_ug_w103_7045_stage4 cm_ug_w103_7045_stage4 rl_ug_w103_7045_stage4
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w103_7045_stage4_10]
  exact ug_w103_7045_stage4_11
private def cML_other_w103_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_other_w103_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864]
private theorem cMF_other_w103_7045_stage4 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_other_w103_7045_stage4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_other_w103_7045_stage4 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_other_w103_7045_stage4 := by decide +kernel
private theorem rl_other_w103_7045_stage4 : buildRInf 31 891 200 1 = rIL_other_w103_7045_stage4 := by decide +kernel
private theorem other_w103_7045_stage4_0 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 274 0 0 = (245294, 8299164) := by decide +kernel
private theorem other_w103_7045_stage4_1 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 248 245294 8299164 = (1657458, 59759709) := by decide +kernel
private theorem other_w103_7045_stage4_2 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 222 1657458 59759709 = (4154922, 174124552) := by decide +kernel
private theorem other_w103_7045_stage4_3 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 196 4154922 174124552 = (6123577, 313616775) := by decide +kernel
private theorem other_w103_7045_stage4_4 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 170 6123577 313616775 = (7489916, 445857546) := by decide +kernel
private theorem other_w103_7045_stage4_5 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 144 7489916 445857546 = (8253944, 539526321) := by decide +kernel
private theorem other_w103_7045_stage4_6 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 118 8253944 539526321 = (8459851, 569925548) := by decide +kernel
private theorem other_w103_7045_stage4_7 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 92 8459851 569925548 = (8461211, 570162868) := by decide +kernel
private theorem other_w103_7045_stage4_8 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 66 8461211 570162868 = (8461211, 570162868) := by decide +kernel
private theorem other_w103_7045_stage4_9 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 40 8461211 570162868 = (8461211, 570162868) := by decide +kernel
private theorem other_w103_7045_stage4_10 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 26 14 8461211 570162868 = (8461211, 570162868) := by decide +kernel
private theorem other_w103_7045_stage4_11 : pluckerChunk 184 58 58 26 242 31 29 cML_other_w103_7045_stage4 rIL_other_w103_7045_stage4 891 14 0 8461211 570162868 = (8461211, 570162868) := by decide +kernel
private theorem other_w103_7045_stage4 : pluckerUGFast 184 58 58 26 242 31 = (8461211, 570162868) := by
  apply pluckerUGFast_of_chunk cMF_other_w103_7045_stage4 root_other_w103_7045_stage4 cm_other_w103_7045_stage4 rl_other_w103_7045_stage4
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w103_7045_stage4_10]
  exact other_w103_7045_stage4_11
theorem w103_7045_stage4 : skewCheck 1051 1080 25000 31 ⟨135,184,58,58,26,13,219⟩ = true :=
  skewCheck_of_vals stats_w103_7045_stage4 rank_w103_7045_stage4 other_w103_7045_stage4 ug_w103_7045_stage4 (by decide +kernel)

theorem w103_7045_window_dimensions : windowCheck win704603 = true :=
  windowCheck_of_rows (W := win704603) (by decide) (by decide) (by decide) w103_7045_row0 w103_7045_row0 w103_7045_row0 w103_7045_row0 w103_7045_row0 w103_7045_row0 w103_7045_row6 w103_7045_row7 w103_7045_row8 w103_7045_row9 w103_7045_row10 w103_7045_row10

#print axioms w103_7045_window_dimensions

end Koala7000.MiddleBanks
