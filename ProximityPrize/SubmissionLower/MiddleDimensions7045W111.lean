import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704611 : WindowCert :=
  { lo := 1181, hi := 1260
    ones := ![
    ⟨216,294,94,93,44,5,24552⟩,
    ⟨216,294,94,93,44,5,24552⟩,
    ⟨216,294,94,93,44,5,24552⟩,
    ⟨216,294,94,93,44,5,24552⟩,
    ⟨216,294,94,93,44,5,24552⟩,
    ⟨216,294,94,93,44,5,24552⟩,
    ⟨299,407,132,132,62,9,1186⟩,
    ⟨300,408,132,132,62,9,1185⟩,
    ⟨300,408,132,132,62,9,1185⟩,
    ⟨285,387,127,127,59,2,619⟩]
    h0 := ⟨97,132,42,42,19,5,165⟩
    h1 := ⟨97,132,42,42,19,5,165⟩
    mI := 0
    skI := ⟨97,199,63,63,30,4,4⟩
    mT := 0
    skT := ⟨97,278,94,94,44,6,4⟩
    mU := 0
    skU := ⟨97,278,94,94,44,6,4⟩
  }

private theorem stats_w111_7045_row0 : triStatsFast 294 94 93 44 = (568959, 96560616, 34604166) := by decide +kernel
private theorem rank_w111_7045_row0_0 : triRankChunk 216 94 93 44 70 225 0 = 774118 := by decide +kernel
private theorem rank_w111_7045_row0_1 : triRankChunk 216 94 93 44 70 155 774118 = 6516200 := by decide +kernel
private theorem rank_w111_7045_row0_2 : triRankChunk 216 94 93 44 70 85 6516200 = 22011597 := by decide +kernel
private theorem rank_w111_7045_row0_3 : triRankChunk 216 94 93 44 70 15 22011597 = 35460417 := by decide +kernel
private theorem rank_w111_7045_row0_4 : triRankChunk 216 94 93 44 15 0 35460417 = 35600157 := by decide +kernel
private theorem rank_w111_7045_row0 : triRankFastB 216 294 94 93 44 = 35600157 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 70 + 225 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row0_0]
  rw [show 225 = 70 + 155 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row0_1]
  rw [show 155 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row0_2]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row0_3]
  exact rank_w111_7045_row0_4
private def cML_ug_w111_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292]
private def rIL_ug_w111_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259]
private theorem cMF_ug_w111_7045_row0 : cFastB 94 93 44 388 93 94 = 2294 := by decide +kernel
private theorem root_ug_w111_7045_row0 : Nat.sqrt 2294 = 47 := by decide +kernel
private theorem cm_ug_w111_7045_row0 : buildCMid 94 93 44 388 (nmin (294 + 1) 93) 0 = cML_ug_w111_7045_row0 := by decide +kernel
private theorem rl_ug_w111_7045_row0 : buildRInf 5 2294 200 1 = rIL_ug_w111_7045_row0 := by decide +kernel
private theorem ug_w111_7045_row0_0 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 456 0 0 = (480438, 3758880) := by decide +kernel
private theorem ug_w111_7045_row0_1 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 430 480438 3758880 = (3391866, 33957249) := by decide +kernel
private theorem ug_w111_7045_row0_2 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 404 3391866 33957249 = (10634689, 130060705) := by decide +kernel
private theorem ug_w111_7045_row0_3 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 378 10634689 130060705 = (23168741, 342600179) := by decide +kernel
private theorem ug_w111_7045_row0_4 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 352 23168741 342600179 = (36241345, 721242100) := by decide +kernel
private theorem ug_w111_7045_row0_5 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 326 36241345 721242100 = (48115278, 1298942406) := by decide +kernel
private theorem ug_w111_7045_row0_6 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 300 48115278 1298942406 = (58524015, 2058350081) := by decide +kernel
private theorem ug_w111_7045_row0_7 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 274 58524015 2058350081 = (67385621, 2933737646) := by decide +kernel
private theorem ug_w111_7045_row0_8 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 248 67385621 2933737646 = (74696483, 3844993095) := by decide +kernel
private theorem ug_w111_7045_row0_9 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 222 74696483 3844993095 = (80456601, 4711477740) := by decide +kernel
private theorem ug_w111_7045_row0_10 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 196 80456601 4711477740 = (84665975, 5452552893) := by decide +kernel
private theorem ug_w111_7045_row0_11 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 170 84665975 5452552893 = (87338219, 5990512482) := by decide +kernel
private theorem ug_w111_7045_row0_12 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 144 87338219 5990512482 = (88643796, 6285958283) := by decide +kernel
private theorem ug_w111_7045_row0_13 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 118 88643796 6285958283 = (88995537, 6374482870) := by decide +kernel
private theorem ug_w111_7045_row0_14 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 92 88995537 6374482870 = (89005182, 6377161957) := by decide +kernel
private theorem ug_w111_7045_row0_15 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 66 89005182 6377161957 = (89005182, 6377161957) := by decide +kernel
private theorem ug_w111_7045_row0_16 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 40 89005182 6377161957 = (89005182, 6377161957) := by decide +kernel
private theorem ug_w111_7045_row0_17 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 26 14 89005182 6377161957 = (89005182, 6377161957) := by decide +kernel
private theorem ug_w111_7045_row0_18 : pluckerChunk 294 94 93 44 388 5 47 cML_ug_w111_7045_row0 rIL_ug_w111_7045_row0 2294 14 0 89005182 6377161957 = (89005182, 6377161957) := by decide +kernel
private theorem ug_w111_7045_row0 : pluckerUGFast 294 94 93 44 388 5 = (89005182, 6377161957) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_row0 root_ug_w111_7045_row0 cm_ug_w111_7045_row0 rl_ug_w111_7045_row0
  rw [show 94 + 388 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_0]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_1]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_2]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_3]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_4]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_5]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_6]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_7]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_8]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_9]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_10]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_11]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_12]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_13]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_14]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_15]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_16]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row0_17]
  exact ug_w111_7045_row0_18
private theorem w111_7045_row0 : rowCheck 1181 1260 1 ⟨216,294,94,93,44,5,24552⟩ = true :=
  rowCheck_of_vals stats_w111_7045_row0 rank_w111_7045_row0 ug_w111_7045_row0 (by decide +kernel)

private theorem stats_w111_7045_row6 : triStatsFast 407 132 132 62 = (1529766, 360110793, 130780482) := by decide +kernel
private theorem rank_w111_7045_row6_0 : triRankChunk 299 132 132 62 70 338 0 = 1136817 := by decide +kernel
private theorem rank_w111_7045_row6_1 : triRankChunk 299 132 132 62 70 268 1136817 = 9068171 := by decide +kernel
private theorem rank_w111_7045_row6_2 : triRankChunk 299 132 132 62 70 198 9068171 = 31380401 := by decide +kernel
private theorem rank_w111_7045_row6_3 : triRankChunk 299 132 132 62 70 128 31380401 = 74131911 := by decide +kernel
private theorem rank_w111_7045_row6_4 : triRankChunk 299 132 132 62 70 58 74131911 = 123203822 := by decide +kernel
private theorem rank_w111_7045_row6_5 : triRankChunk 299 132 132 62 58 0 123203822 = 131972697 := by decide +kernel
private theorem rank_w111_7045_row6 : triRankFastB 299 407 132 132 62 = 131972697 := by
  apply triRankFastB_of_chunk
  rw [show 407 + 1 = 70 + 338 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row6_0]
  rw [show 338 = 70 + 268 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row6_1]
  rw [show 268 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row6_2]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row6_3]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row6_4]
  exact rank_w111_7045_row6_5
private def cML_ug_w111_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w111_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w111_7045_row6 : cFastB 132 132 62 539 132 132 = 4473 := by decide +kernel
private theorem root_ug_w111_7045_row6 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w111_7045_row6 : buildCMid 132 132 62 539 (nmin (407 + 1) 132) 0 = cML_ug_w111_7045_row6 := by decide +kernel
private theorem rl_ug_w111_7045_row6 : buildRInf 9 4473 200 1 = rIL_ug_w111_7045_row6 := by decide +kernel
private theorem ug_w111_7045_row6_0 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 645 0 0 = (668899, 7907066) := by decide +kernel
private theorem ug_w111_7045_row6_1 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 619 668899 7907066 = (4781943, 66943608) := by decide +kernel
private theorem ug_w111_7045_row6_2 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 593 4781943 66943608 = (15197429, 246208360) := by decide +kernel
private theorem ug_w111_7045_row6_3 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 567 15197429 246208360 = (34354759, 632871834) := by decide +kernel
private theorem ug_w111_7045_row6_4 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 541 34354759 632871834 = (64269970, 1328101716) := by decide +kernel
private theorem ug_w111_7045_row6_5 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 515 64269970 1328101716 = (100495992, 2434423087) := by decide +kernel
private theorem ug_w111_7045_row6_6 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 489 100495992 2434423087 = (134872239, 4035498066) := by decide +kernel
private theorem ug_w111_7045_row6_7 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 463 134872239 4035498066 = (166815988, 6180230112) := by decide +kernel
private theorem ug_w111_7045_row6_8 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 437 166815988 6180230112 = (195949317, 8833114648) := by decide +kernel
private theorem ug_w111_7045_row6_9 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 411 195949317 8833114648 = (222089279, 11883485599) := by decide +kernel
private theorem ug_w111_7045_row6_10 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 385 222089279 11883485599 = (245205528, 15180391068) := by decide +kernel
private theorem ug_w111_7045_row6_11 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 359 245205528 15180391068 = (265298029, 18566602221) := by decide +kernel
private theorem ug_w111_7045_row6_12 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 333 265298029 18566602221 = (282366782, 21884884162) := by decide +kernel
private theorem ug_w111_7045_row6_13 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 307 282366782 21884884162 = (296411787, 24978001995) := by decide +kernel
private theorem ug_w111_7045_row6_14 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 281 296411787 24978001995 = (307433044, 27688720824) := by decide +kernel
private theorem ug_w111_7045_row6_15 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 255 307433044 27688720824 = (315436904, 29861620852) := by decide +kernel
private theorem ug_w111_7045_row6_16 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 229 315436904 29861620852 = (320579665, 31388132625) := by decide +kernel
private theorem ug_w111_7045_row6_17 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 203 320579665 31388132625 = (323297107, 32264352871) := by decide +kernel
private theorem ug_w111_7045_row6_18 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 177 323297107 32264352871 = (324257118, 32599714126) := by decide +kernel
private theorem ug_w111_7045_row6_19 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 151 324257118 32599714126 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w111_7045_row6_20 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 125 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w111_7045_row6_21 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 99 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w111_7045_row6_22 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 73 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w111_7045_row6_23 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 47 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w111_7045_row6_24 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 26 21 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w111_7045_row6_25 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w111_7045_row6 rIL_ug_w111_7045_row6 4473 21 0 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w111_7045_row6 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_row6 root_ug_w111_7045_row6 cm_ug_w111_7045_row6 rl_ug_w111_7045_row6
  rw [show 132 + 539 = 26 + 645 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_0]
  rw [show 645 = 26 + 619 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_1]
  rw [show 619 = 26 + 593 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_2]
  rw [show 593 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_3]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_4]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_5]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_6]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_7]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_8]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_9]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_10]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_11]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_12]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_13]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_14]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_15]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_16]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_17]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_18]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_19]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_20]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_21]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_22]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_23]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row6_24]
  exact ug_w111_7045_row6_25
private theorem w111_7045_row6 : rowCheck 1181 1260 1 ⟨299,407,132,132,62,9,1186⟩ = true :=
  rowCheck_of_vals stats_w111_7045_row6 rank_w111_7045_row6 ug_w111_7045_row6 (by decide +kernel)

private theorem stats_w111_7045_row7 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w111_7045_row7_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w111_7045_row7_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w111_7045_row7_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w111_7045_row7_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w111_7045_row7_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w111_7045_row7_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w111_7045_row7 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row7_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row7_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row7_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row7_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row7_4]
  exact rank_w111_7045_row7_5
private def cML_ug_w111_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w111_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w111_7045_row7 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w111_7045_row7 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w111_7045_row7 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w111_7045_row7 := by decide +kernel
private theorem rl_ug_w111_7045_row7 : buildRInf 9 4473 200 1 = rIL_ug_w111_7045_row7 := by decide +kernel
private theorem ug_w111_7045_row7_0 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w111_7045_row7_1 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w111_7045_row7_2 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w111_7045_row7_3 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w111_7045_row7_4 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w111_7045_row7_5 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem ug_w111_7045_row7_6 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem ug_w111_7045_row7_7 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem ug_w111_7045_row7_8 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem ug_w111_7045_row7_9 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem ug_w111_7045_row7_10 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem ug_w111_7045_row7_11 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem ug_w111_7045_row7_12 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem ug_w111_7045_row7_13 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem ug_w111_7045_row7_14 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem ug_w111_7045_row7_15 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem ug_w111_7045_row7_16 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem ug_w111_7045_row7_17 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem ug_w111_7045_row7_18 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem ug_w111_7045_row7_19 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w111_7045_row7_20 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w111_7045_row7_21 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w111_7045_row7_22 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w111_7045_row7_23 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w111_7045_row7_24 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w111_7045_row7_25 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w111_7045_row7 rIL_ug_w111_7045_row7 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w111_7045_row7 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_row7 root_ug_w111_7045_row7 cm_ug_w111_7045_row7 rl_ug_w111_7045_row7
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row7_24]
  exact ug_w111_7045_row7_25
private theorem w111_7045_row7 : rowCheck 1181 1260 1 ⟨300,408,132,132,62,9,1185⟩ = true :=
  rowCheck_of_vals stats_w111_7045_row7 rank_w111_7045_row7 ug_w111_7045_row7 (by decide +kernel)

private theorem stats_w111_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w111_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w111_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w111_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w111_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w111_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w111_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w111_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row9_4]
  exact rank_w111_7045_row9_5
private def cML_ug_w111_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w111_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w111_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w111_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w111_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w111_7045_row9 := by decide +kernel
private theorem rl_ug_w111_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w111_7045_row9 := by decide +kernel
private theorem ug_w111_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w111_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w111_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w111_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w111_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w111_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w111_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w111_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w111_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w111_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w111_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w111_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w111_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w111_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w111_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w111_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w111_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w111_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w111_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w111_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w111_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w111_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w111_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w111_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w111_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w111_7045_row9 rIL_ug_w111_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w111_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_row9 root_ug_w111_7045_row9 cm_ug_w111_7045_row9 rl_ug_w111_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row9_23]
  exact ug_w111_7045_row9_24
private theorem w111_7045_row9 : rowCheck 1181 1260 1 ⟨285,387,127,127,59,2,619⟩ = true :=
  rowCheck_of_vals stats_w111_7045_row9 rank_w111_7045_row9 ug_w111_7045_row9 (by decide +kernel)

private theorem stats_w111_7045_row10 : triStatsFast 132 42 42 19 = (53760, 4093160, 1451760) := by decide +kernel
private theorem rank_w111_7045_row10_0 : triRankChunk 97 42 42 19 70 63 0 = 381969 := by decide +kernel
private theorem rank_w111_7045_row10_1 : triRankChunk 97 42 42 19 63 0 381969 = 1520434 := by decide +kernel
private theorem rank_w111_7045_row10 : triRankFastB 97 132 42 42 19 = 1520434 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_row10_0]
  exact rank_w111_7045_row10_1
private def cML_ug_w111_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_ug_w111_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461]
private theorem cMF_ug_w111_7045_row10 : cFastB 42 42 19 174 42 42 = 480 := by decide +kernel
private theorem root_ug_w111_7045_row10 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_ug_w111_7045_row10 : buildCMid 42 42 19 174 (nmin (132 + 1) 42) 0 = cML_ug_w111_7045_row10 := by decide +kernel
private theorem rl_ug_w111_7045_row10 : buildRInf 5 480 200 1 = rIL_ug_w111_7045_row10 := by decide +kernel
private theorem ug_w111_7045_row10_0 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 190 0 0 = (200340, 1570260) := by decide +kernel
private theorem ug_w111_7045_row10_1 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 164 200340 1570260 = (1216671, 13264990) := by decide +kernel
private theorem ug_w111_7045_row10_2 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 138 1216671 13264990 = (2255504, 42553349) := by decide +kernel
private theorem ug_w111_7045_row10_3 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 112 2255504 42553349 = (2973936, 80968141) := by decide +kernel
private theorem ug_w111_7045_row10_4 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 86 2973936 80968141 = (3367893, 111963621) := by decide +kernel
private theorem ug_w111_7045_row10_5 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 60 3367893 111963621 = (3468915, 122250695) := by decide +kernel
private theorem ug_w111_7045_row10_6 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 34 3468915 122250695 = (3469636, 122340429) := by decide +kernel
private theorem ug_w111_7045_row10_7 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 26 8 3469636 122340429 = (3469636, 122340429) := by decide +kernel
private theorem ug_w111_7045_row10_8 : pluckerChunk 132 42 42 19 174 5 21 cML_ug_w111_7045_row10 rIL_ug_w111_7045_row10 480 8 0 3469636 122340429 = (3469636, 122340429) := by decide +kernel
private theorem ug_w111_7045_row10 : pluckerUGFast 132 42 42 19 174 5 = (3469636, 122340429) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_row10 root_ug_w111_7045_row10 cm_ug_w111_7045_row10 rl_ug_w111_7045_row10
  rw [show 42 + 174 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_0]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_1]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_2]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_3]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_4]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_5]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_6]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_row10_7]
  exact ug_w111_7045_row10_8
private theorem w111_7045_row10 : rowCheck 1181 1260 2 ⟨97,132,42,42,19,5,165⟩ = true :=
  rowCheck_of_vals stats_w111_7045_row10 rank_w111_7045_row10 ug_w111_7045_row10 (by decide +kernel)

private theorem stats_w111_7045_stage0 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w111_7045_stage0_0 : triRankChunk 146 63 63 30 70 130 0 = 530788 := by decide +kernel
private theorem rank_w111_7045_stage0_1 : triRankChunk 146 63 63 30 70 60 530788 = 4405223 := by decide +kernel
private theorem rank_w111_7045_stage0_2 : triRankChunk 146 63 63 30 60 0 4405223 = 7525391 := by decide +kernel
private theorem rank_w111_7045_stage0 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage0_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage0_1]
  exact rank_w111_7045_stage0_2
private def cML_ug_w111_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_ug_w111_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w111_7045_stage0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_ug_w111_7045_stage0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_ug_w111_7045_stage0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_ug_w111_7045_stage0 := by decide +kernel
private theorem rl_ug_w111_7045_stage0 : buildRInf 37 1054 200 1 = rIL_ug_w111_7045_stage0 := by decide +kernel
private theorem ug_w111_7045_stage0_0 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 299 0 0 = (260855, 10390470) := by decide +kernel
private theorem ug_w111_7045_stage0_1 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 273 260855 10390470 = (1772235, 74521608) := by decide +kernel
private theorem ug_w111_7045_stage0_2 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 247 1772235 74521608 = (4835734, 224943339) := by decide +kernel
private theorem ug_w111_7045_stage0_3 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 221 4835734 224943339 = (7466232, 415482844) := by decide +kernel
private theorem ug_w111_7045_stage0_4 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 195 7466232 415482844 = (9384226, 604226217) := by decide +kernel
private theorem ug_w111_7045_stage0_5 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 169 9384226 604226217 = (10589716, 754123250) := by decide +kernel
private theorem ug_w111_7045_stage0_6 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 143 10589716 754123250 = (11092702, 829618079) := by decide +kernel
private theorem ug_w111_7045_stage0_7 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 117 11092702 829618079 = (11136937, 837348373) := by decide +kernel
private theorem ug_w111_7045_stage0_8 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 91 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w111_7045_stage0_9 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 65 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w111_7045_stage0_10 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 39 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w111_7045_stage0_11 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 26 13 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w111_7045_stage0_12 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w111_7045_stage0 rIL_ug_w111_7045_stage0 1054 13 0 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w111_7045_stage0 : pluckerUGFast 199 63 63 30 262 37 = (11136937, 837348373) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_stage0 root_ug_w111_7045_stage0 cm_ug_w111_7045_stage0 rl_ug_w111_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage0_11]
  exact ug_w111_7045_stage0_12
private def cML_other_w111_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_other_w111_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem cMF_other_w111_7045_stage0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_other_w111_7045_stage0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_other_w111_7045_stage0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_other_w111_7045_stage0 := by decide +kernel
private theorem rl_other_w111_7045_stage0 : buildRInf 14 1054 200 1 = rIL_other_w111_7045_stage0 := by decide +kernel
private theorem other_w111_7045_stage0_0 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 299 0 0 = (300622, 5059438) := by decide +kernel
private theorem other_w111_7045_stage0_1 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 273 300622 5059438 = (2065554, 39324363) := by decide +kernel
private theorem other_w111_7045_stage0_2 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 247 2065554 39324363 = (5735969, 131889466) := by decide +kernel
private theorem other_w111_7045_stage0_3 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 221 5735969 131889466 = (9073373, 287027054) := by decide +kernel
private theorem other_w111_7045_stage0_4 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 195 9073373 287027054 = (11700335, 477013175) := by decide +kernel
private theorem other_w111_7045_stage0_5 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 169 11700335 477013175 = (13614793, 665019292) := by decide +kernel
private theorem other_w111_7045_stage0_6 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 143 13614793 665019292 = (14816747, 813995197) := by decide +kernel
private theorem other_w111_7045_stage0_7 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 117 14816747 813995197 = (15323477, 889582096) := by decide +kernel
private theorem other_w111_7045_stage0_8 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 91 15323477 889582096 = (15384164, 900077569) := by decide +kernel
private theorem other_w111_7045_stage0_9 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 65 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w111_7045_stage0_10 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 39 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w111_7045_stage0_11 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 26 13 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w111_7045_stage0_12 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w111_7045_stage0 rIL_other_w111_7045_stage0 1054 13 0 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w111_7045_stage0 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := by
  apply pluckerUGFast_of_chunk cMF_other_w111_7045_stage0 root_other_w111_7045_stage0 cm_other_w111_7045_stage0 rl_other_w111_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage0_11]
  exact other_w111_7045_stage0_12
theorem w111_7045_stage0 : skewCheck 1181 1260 25000 14 ⟨146,199,63,63,30,37,187⟩ = true :=
  skewCheck_of_vals stats_w111_7045_stage0 rank_w111_7045_stage0 other_w111_7045_stage0 ug_w111_7045_stage0 (by decide +kernel)

private theorem stats_w111_7045_stage1 : triStatsFast 195 62 62 28 = (167475, 18837385, 6691895) := by decide +kernel
private theorem rank_w111_7045_stage1_0 : triRankChunk 143 62 62 28 70 126 0 = 523676 := by decide +kernel
private theorem rank_w111_7045_stage1_1 : triRankChunk 143 62 62 28 70 56 523676 = 4312777 := by decide +kernel
private theorem rank_w111_7045_stage1_2 : triRankChunk 143 62 62 28 56 0 4312777 = 6942369 := by decide +kernel
private theorem rank_w111_7045_stage1 : triRankFastB 143 195 62 62 28 = 6942369 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage1_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage1_1]
  exact rank_w111_7045_stage1_2
private def cML_ug_w111_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_ug_w111_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891, 936, 982]
private theorem cMF_ug_w111_7045_stage1 : cFastB 62 62 28 257 62 62 = 1015 := by decide +kernel
private theorem root_ug_w111_7045_stage1 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem cm_ug_w111_7045_stage1 : buildCMid 62 62 28 257 (nmin (195 + 1) 62) 0 = cML_ug_w111_7045_stage1 := by decide +kernel
private theorem rl_ug_w111_7045_stage1 : buildRInf 27 1015 200 1 = rIL_ug_w111_7045_stage1 := by decide +kernel
private theorem ug_w111_7045_stage1_0 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 293 0 0 = (271229, 8091208) := by decide +kernel
private theorem ug_w111_7045_stage1_1 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 267 271229 8091208 = (1848753, 59245512) := by decide +kernel
private theorem ug_w111_7045_stage1_2 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 241 1848753 59245512 = (4984624, 183224313) := by decide +kernel
private theorem ug_w111_7045_stage1_3 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 215 4984624 183224313 = (7667733, 352890329) := by decide +kernel
private theorem ug_w111_7045_stage1_4 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 189 7667733 352890329 = (9664702, 531025273) := by decide +kernel
private theorem ug_w111_7045_stage1_5 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 163 9664702 531025273 = (10975531, 681949865) := by decide +kernel
private theorem ug_w111_7045_stage1_6 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 137 10975531 681949865 = (11602621, 770316880) := by decide +kernel
private theorem ug_w111_7045_stage1_7 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 111 11602621 770316880 = (11697682, 786051752) := by decide +kernel
private theorem ug_w111_7045_stage1_8 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 85 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w111_7045_stage1_9 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 59 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w111_7045_stage1_10 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 33 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w111_7045_stage1_11 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 26 7 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w111_7045_stage1_12 : pluckerChunk 195 62 62 28 257 27 31 cML_ug_w111_7045_stage1 rIL_ug_w111_7045_stage1 1015 7 0 11697682 786051752 = (11697682, 786051752) := by decide +kernel
private theorem ug_w111_7045_stage1 : pluckerUGFast 195 62 62 28 257 27 = (11697682, 786051752) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_stage1 root_ug_w111_7045_stage1 cm_ug_w111_7045_stage1 rl_ug_w111_7045_stage1
  rw [show 62 + 257 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_0]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_1]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_2]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_3]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_4]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_5]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_6]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_7]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_8]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_9]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_10]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage1_11]
  exact ug_w111_7045_stage1_12
private def cML_other_w111_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_other_w111_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912, 951, 990]
private theorem cMF_other_w111_7045_stage1 : cFastB 62 62 28 257 62 62 = 1015 := by decide +kernel
private theorem root_other_w111_7045_stage1 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem cm_other_w111_7045_stage1 : buildCMid 62 62 28 257 (nmin (195 + 1) 62) 0 = cML_other_w111_7045_stage1 := by decide +kernel
private theorem rl_other_w111_7045_stage1 : buildRInf 19 1015 200 1 = rIL_other_w111_7045_stage1 := by decide +kernel
private theorem other_w111_7045_stage1_0 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 293 0 0 = (285061, 6223104) := by decide +kernel
private theorem other_w111_7045_stage1_1 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 267 285061 6223104 = (1950777, 46900968) := by decide +kernel
private theorem other_w111_7045_stage1_2 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 241 1950777 46900968 = (5294893, 151047038) := by decide +kernel
private theorem other_w111_7045_stage1_3 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 215 5294893 151047038 = (8214983, 309277625) := by decide +kernel
private theorem other_w111_7045_stage1_4 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 189 8214983 309277625 = (10448968, 488298675) := by decide +kernel
private theorem other_w111_7045_stage1_5 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 163 10448968 488298675 = (11996813, 652434205) := by decide +kernel
private theorem other_w111_7045_stage1_6 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 137 11996813 652434205 = (12858599, 766014547) := by decide +kernel
private theorem other_w111_7045_stage1_7 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 111 12858599 766014547 = (13098618, 803673878) := by decide +kernel
private theorem other_w111_7045_stage1_8 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 85 13098618 803673878 = (13102748, 804426478) := by decide +kernel
private theorem other_w111_7045_stage1_9 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 59 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w111_7045_stage1_10 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 33 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w111_7045_stage1_11 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 26 7 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w111_7045_stage1_12 : pluckerChunk 195 62 62 28 257 19 31 cML_other_w111_7045_stage1 rIL_other_w111_7045_stage1 1015 7 0 13102748 804426478 = (13102748, 804426478) := by decide +kernel
private theorem other_w111_7045_stage1 : pluckerUGFast 195 62 62 28 257 19 = (13102748, 804426478) := by
  apply pluckerUGFast_of_chunk cMF_other_w111_7045_stage1 root_other_w111_7045_stage1 cm_other_w111_7045_stage1 rl_other_w111_7045_stage1
  rw [show 62 + 257 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_0]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_1]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_2]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_3]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_4]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_5]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_6]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_7]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_8]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_9]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_10]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage1_11]
  exact other_w111_7045_stage1_12
theorem w111_7045_stage1 : skewCheck 1181 1260 25000 19 ⟨143,195,62,62,28,27,186⟩ = true :=
  skewCheck_of_vals stats_w111_7045_stage1 rank_w111_7045_stage1 other_w111_7045_stage1 ug_w111_7045_stage1 (by decide +kernel)

private theorem stats_w111_7045_stage2 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem rank_w111_7045_stage2_0 : triRankChunk 139 60 60 28 70 120 0 = 519413 := by decide +kernel
private theorem rank_w111_7045_stage2_1 : triRankChunk 139 60 60 28 70 50 519413 = 4196095 := by decide +kernel
private theorem rank_w111_7045_stage2_2 : triRankChunk 139 60 60 28 50 0 4196095 = 6196489 := by decide +kernel
private theorem rank_w111_7045_stage2 : triRankFastB 139 189 60 60 28 = 6196489 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage2_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage2_1]
  exact rank_w111_7045_stage2_2
private def cML_ug_w111_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_ug_w111_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936]
private theorem cMF_ug_w111_7045_stage2 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_ug_w111_7045_stage2 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_ug_w111_7045_stage2 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_ug_w111_7045_stage2 := by decide +kernel
private theorem rl_ug_w111_7045_stage2 : buildRInf 23 957 200 1 = rIL_ug_w111_7045_stage2 := by decide +kernel
private theorem ug_w111_7045_stage2_0 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 283 0 0 = (267771, 6917028) := by decide +kernel
private theorem ug_w111_7045_stage2_1 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 257 267771 6917028 = (1823247, 51137106) := by decide +kernel
private theorem ug_w111_7045_stage2_2 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 231 1823247 51137106 = (4785525, 158892235) := by decide +kernel
private theorem ug_w111_7045_stage2_3 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 205 4785525 158892235 = (7253744, 308590212) := by decide +kernel
private theorem ug_w111_7045_stage2_4 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 179 7253744 308590212 = (9075031, 466306225) := by decide +kernel
private theorem ug_w111_7045_stage2_5 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 153 9075031 466306225 = (10249386, 598399810) := by decide +kernel
private theorem ug_w111_7045_stage2_6 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 127 10249386 598399810 = (10780905, 671798664) := by decide +kernel
private theorem ug_w111_7045_stage2_7 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 101 10780905 671798664 = (10846295, 682413166) := by decide +kernel
private theorem ug_w111_7045_stage2_8 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 75 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w111_7045_stage2_9 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 49 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w111_7045_stage2_10 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 26 23 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w111_7045_stage2_11 : pluckerChunk 189 60 60 28 249 23 30 cML_ug_w111_7045_stage2 rIL_ug_w111_7045_stage2 957 23 0 10846295 682413166 = (10846295, 682413166) := by decide +kernel
private theorem ug_w111_7045_stage2 : pluckerUGFast 189 60 60 28 249 23 = (10846295, 682413166) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_stage2 root_ug_w111_7045_stage2 cm_ug_w111_7045_stage2 rl_ug_w111_7045_stage2
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage2_10]
  exact ug_w111_7045_stage2_11
private def cML_other_w111_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_other_w111_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947]
private theorem cMF_other_w111_7045_stage2 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem root_other_w111_7045_stage2 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_other_w111_7045_stage2 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_other_w111_7045_stage2 := by decide +kernel
private theorem rl_other_w111_7045_stage2 : buildRInf 21 957 200 1 = rIL_other_w111_7045_stage2 := by decide +kernel
private theorem other_w111_7045_stage2_0 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 283 0 0 = (271229, 6463834) := by decide +kernel
private theorem other_w111_7045_stage2_1 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 257 271229 6463834 = (1848753, 48152994) := by decide +kernel
private theorem other_w111_7045_stage2_2 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 231 1848753 48152994 = (4861611, 151363473) := by decide +kernel
private theorem other_w111_7045_stage2_3 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 205 4861611 151363473 = (7385704, 298741366) := by decide +kernel
private theorem other_w111_7045_stage2_4 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 179 7385704 298741366 = (9262865, 457042743) := by decide +kernel
private theorem other_w111_7045_stage2_5 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 153 9262865 457042743 = (10493094, 592627140) := by decide +kernel
private theorem other_w111_7045_stage2_6 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 127 10493094 592627140 = (11078792, 672180572) := by decide +kernel
private theorem other_w111_7045_stage2_7 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 101 11078792 672180572 = (11167880, 686444721) := by decide +kernel
private theorem other_w111_7045_stage2_8 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 75 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w111_7045_stage2_9 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 49 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w111_7045_stage2_10 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 26 23 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w111_7045_stage2_11 : pluckerChunk 189 60 60 28 249 21 30 cML_other_w111_7045_stage2 rIL_other_w111_7045_stage2 957 23 0 11167880 686444721 = (11167880, 686444721) := by decide +kernel
private theorem other_w111_7045_stage2 : pluckerUGFast 189 60 60 28 249 21 = (11167880, 686444721) := by
  apply pluckerUGFast_of_chunk cMF_other_w111_7045_stage2 root_other_w111_7045_stage2 cm_other_w111_7045_stage2 rl_other_w111_7045_stage2
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage2_10]
  exact other_w111_7045_stage2_11
theorem w111_7045_stage2 : skewCheck 1181 1260 25000 21 ⟨139,189,60,60,28,23,193⟩ = true :=
  skewCheck_of_vals stats_w111_7045_stage2 rank_w111_7045_stage2 other_w111_7045_stage2 ug_w111_7045_stage2 (by decide +kernel)

private theorem stats_w111_7045_stage3 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w111_7045_stage3_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem rank_w111_7045_stage3_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem rank_w111_7045_stage3_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
private theorem rank_w111_7045_stage3 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage3_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage3_1]
  exact rank_w111_7045_stage3_2
private def cML_ug_w111_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w111_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841]
private theorem cMF_ug_w111_7045_stage3 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_ug_w111_7045_stage3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w111_7045_stage3 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_ug_w111_7045_stage3 := by decide +kernel
private theorem rl_ug_w111_7045_stage3 : buildRInf 22 864 200 1 = rIL_ug_w111_7045_stage3 := by decide +kernel
private theorem ug_w111_7045_stage3_0 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 272 0 0 = (260855, 6477645) := by decide +kernel
private theorem ug_w111_7045_stage3_1 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 246 260855 6477645 = (1772235, 47938083) := by decide +kernel
private theorem ug_w111_7045_stage3_2 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 220 1772235 47938083 = (4408937, 145878740) := by decide +kernel
private theorem ug_w111_7045_stage3_3 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 194 4408937 145878740 = (6519955, 277457902) := by decide +kernel
private theorem ug_w111_7045_stage3_4 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 168 6519955 277457902 = (8046909, 412218320) := by decide +kernel
private theorem ug_w111_7045_stage3_5 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 142 8046909 412218320 = (8989799, 519788666) := by decide +kernel
private theorem ug_w111_7045_stage3_6 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 116 8989799 519788666 = (9358625, 571216429) := by decide +kernel
private theorem ug_w111_7045_stage3_7 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 90 9358625 571216429 = (9382748, 575160309) := by decide +kernel
private theorem ug_w111_7045_stage3_8 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 64 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w111_7045_stage3_9 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 38 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w111_7045_stage3_10 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 26 12 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w111_7045_stage3_11 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w111_7045_stage3 rIL_ug_w111_7045_stage3 864 12 0 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w111_7045_stage3 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_stage3 root_ug_w111_7045_stage3 cm_ug_w111_7045_stage3 rl_ug_w111_7045_stage3
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage3_10]
  exact ug_w111_7045_stage3_11
private def cML_other_w111_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w111_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_other_w111_7045_stage3 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_other_w111_7045_stage3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w111_7045_stage3 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_other_w111_7045_stage3 := by decide +kernel
private theorem rl_other_w111_7045_stage3 : buildRInf 21 864 200 1 = rIL_other_w111_7045_stage3 := by decide +kernel
private theorem other_w111_7045_stage3_0 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem other_w111_7045_stage3_1 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem other_w111_7045_stage3_2 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem other_w111_7045_stage3_3 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem other_w111_7045_stage3_4 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem other_w111_7045_stage3_5 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem other_w111_7045_stage3_6 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem other_w111_7045_stage3_7 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem other_w111_7045_stage3_8 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w111_7045_stage3_9 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w111_7045_stage3_10 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w111_7045_stage3_11 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w111_7045_stage3 rIL_other_w111_7045_stage3 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w111_7045_stage3 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_other_w111_7045_stage3 root_other_w111_7045_stage3 cm_other_w111_7045_stage3 rl_other_w111_7045_stage3
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage3_10]
  exact other_w111_7045_stage3_11
theorem w111_7045_stage3 : skewCheck 1181 1260 25000 21 ⟨135,184,57,57,26,22,216⟩ = true :=
  skewCheck_of_vals stats_w111_7045_stage3 rank_w111_7045_stage3 other_w111_7045_stage3 ug_w111_7045_stage3 (by decide +kernel)

private theorem stats_w111_7045_stage4 : triStatsFast 188 59 59 25 = (145145, 15712515, 5485545) := by decide +kernel
private theorem rank_w111_7045_stage4_0 : triRankChunk 138 59 59 25 70 119 0 = 484653 := by decide +kernel
private theorem rank_w111_7045_stage4_1 : triRankChunk 138 59 59 25 70 49 484653 = 3977671 := by decide +kernel
private theorem rank_w111_7045_stage4_2 : triRankChunk 138 59 59 25 49 0 3977671 = 5829951 := by decide +kernel
private theorem rank_w111_7045_stage4 : triRankFastB 138 188 59 59 25 = 5829951 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage4_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage4_1]
  exact rank_w111_7045_stage4_2
private def cML_ug_w111_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_ug_w111_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874]
private theorem cMF_ug_w111_7045_stage4 : cFastB 59 59 25 247 59 59 = 910 := by decide +kernel
private theorem root_ug_w111_7045_stage4 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem cm_ug_w111_7045_stage4 : buildCMid 59 59 25 247 (nmin (188 + 1) 59) 0 = cML_ug_w111_7045_stage4 := by decide +kernel
private theorem rl_ug_w111_7045_stage4 : buildRInf 19 910 200 1 = rIL_ug_w111_7045_stage4 := by decide +kernel
private theorem ug_w111_7045_stage4_0 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 280 0 0 = (272958, 5959092) := by decide +kernel
private theorem ug_w111_7045_stage4_1 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 254 272958 5959092 = (1861506, 44761173) := by decide +kernel
private theorem ug_w111_7045_stage4_2 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 228 1861506 44761173 = (4776139, 140565973) := by decide +kernel
private theorem ug_w111_7045_stage4_3 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 202 4776139 140565973 = (7191227, 278822130) := by decide +kernel
private theorem ug_w111_7045_stage4_4 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 176 7191227 278822130 = (8991155, 428550683) := by decide +kernel
private theorem ug_w111_7045_stage4_5 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 150 8991155 428550683 = (10175923, 557763312) := by decide +kernel
private theorem ug_w111_7045_stage4_6 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 124 10175923 557763312 = (10747316, 634712270) := by decide +kernel
private theorem ug_w111_7045_stage4_7 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 98 10747316 634712270 = (10838582, 649217940) := by decide +kernel
private theorem ug_w111_7045_stage4_8 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 72 10838582 649217940 = (10838582, 649217940) := by decide +kernel
private theorem ug_w111_7045_stage4_9 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 46 10838582 649217940 = (10838582, 649217940) := by decide +kernel
private theorem ug_w111_7045_stage4_10 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 26 20 10838582 649217940 = (10838582, 649217940) := by decide +kernel
private theorem ug_w111_7045_stage4_11 : pluckerChunk 188 59 59 25 247 19 30 cML_ug_w111_7045_stage4 rIL_ug_w111_7045_stage4 910 20 0 10838582 649217940 = (10838582, 649217940) := by decide +kernel
private theorem ug_w111_7045_stage4 : pluckerUGFast 188 59 59 25 247 19 = (10838582, 649217940) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_stage4 root_ug_w111_7045_stage4 cm_ug_w111_7045_stage4 rl_ug_w111_7045_stage4
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage4_10]
  exact ug_w111_7045_stage4_11
private def cML_other_w111_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_other_w111_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874]
private theorem cMF_other_w111_7045_stage4 : cFastB 59 59 25 247 59 59 = 910 := by decide +kernel
private theorem root_other_w111_7045_stage4 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem cm_other_w111_7045_stage4 : buildCMid 59 59 25 247 (nmin (188 + 1) 59) 0 = cML_other_w111_7045_stage4 := by decide +kernel
private theorem rl_other_w111_7045_stage4 : buildRInf 25 910 200 1 = rIL_other_w111_7045_stage4 := by decide +kernel
private theorem other_w111_7045_stage4_0 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 280 0 0 = (262584, 7308300) := by decide +kernel
private theorem other_w111_7045_stage4_1 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 254 262584 7308300 = (1784988, 53636991) := by decide +kernel
private theorem other_w111_7045_stage4_2 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 228 1784988 53636991 = (4553618, 162253335) := by decide +kernel
private theorem other_w111_7045_stage4_3 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 202 4553618 162253335 = (6810496, 306647182) := by decide +kernel
private theorem other_w111_7045_stage4_4 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 176 6810496 306647182 = (8452214, 454286505) := by decide +kernel
private theorem other_w111_7045_stage4_5 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 150 8452214 454286505 = (9478772, 573182984) := by decide +kernel
private theorem other_w111_7045_stage4_6 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 124 9478772 573182984 = (9898315, 632504969) := by decide +kernel
private theorem other_w111_7045_stage4_7 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 98 9898315 632504969 = (9931037, 637927474) := by decide +kernel
private theorem other_w111_7045_stage4_8 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 72 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem other_w111_7045_stage4_9 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 46 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem other_w111_7045_stage4_10 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 26 20 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem other_w111_7045_stage4_11 : pluckerChunk 188 59 59 25 247 25 30 cML_other_w111_7045_stage4 rIL_other_w111_7045_stage4 910 20 0 9931037 637927474 = (9931037, 637927474) := by decide +kernel
private theorem other_w111_7045_stage4 : pluckerUGFast 188 59 59 25 247 25 = (9931037, 637927474) := by
  apply pluckerUGFast_of_chunk cMF_other_w111_7045_stage4 root_other_w111_7045_stage4 cm_other_w111_7045_stage4 rl_other_w111_7045_stage4
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage4_10]
  exact other_w111_7045_stage4_11
theorem w111_7045_stage4 : skewCheck 1181 1260 25000 25 ⟨138,188,59,59,25,19,211⟩ = true :=
  skewCheck_of_vals stats_w111_7045_stage4 rank_w111_7045_stage4 other_w111_7045_stage4 ug_w111_7045_stage4 (by decide +kernel)

private theorem stats_w111_7045_stage5 : triStatsFast 162 50 50 24 = (93150, 8671500, 3011700) := by decide +kernel
private theorem rank_w111_7045_stage5_0 : triRankChunk 119 50 50 24 70 93 0 = 420845 := by decide +kernel
private theorem rank_w111_7045_stage5_1 : triRankChunk 119 50 50 24 70 23 420845 = 3005884 := by decide +kernel
private theorem rank_w111_7045_stage5_2 : triRankChunk 119 50 50 24 23 0 3005884 = 3241634 := by decide +kernel
private theorem rank_w111_7045_stage5 : triRankFastB 119 162 50 50 24 = 3241634 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 70 + 93 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage5_0]
  rw [show 93 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage5_1]
  exact rank_w111_7045_stage5_2
private def cML_ug_w111_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 399, 422, 444, 465, 485, 504, 522, 539, 555, 570, 584, 597, 609, 620, 630, 639, 647, 654, 660, 665, 669, 672, 674]
private def rIL_ug_w111_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647]
private theorem cMF_ug_w111_7045_stage5 : cFastB 50 50 24 212 50 50 = 675 := by decide +kernel
private theorem root_ug_w111_7045_stage5 : Nat.sqrt 675 = 25 := by decide +kernel
private theorem cm_ug_w111_7045_stage5 : buildCMid 50 50 24 212 (nmin (162 + 1) 50) 0 = cML_ug_w111_7045_stage5 := by decide +kernel
private theorem rl_ug_w111_7045_stage5 : buildRInf 10 675 200 1 = rIL_ug_w111_7045_stage5 := by decide +kernel
private theorem ug_w111_7045_stage5_0 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 236 0 0 = (243565, 3125835) := by decide +kernel
private theorem ug_w111_7045_stage5_1 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 210 243565 3125835 = (1641200, 24757386) := by decide +kernel
private theorem ug_w111_7045_stage5_2 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 184 1641200 24757386 = (3558326, 79379195) := by decide +kernel
private theorem ug_w111_7045_stage5_3 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 158 3558326 79379195 = (5029367, 158328806) := by decide +kernel
private theorem ug_w111_7045_stage5_4 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 132 5029367 158328806 = (6044108, 238939349) := by decide +kernel
private theorem ug_w111_7045_stage5_5 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 106 6044108 238939349 = (6602565, 297485002) := by decide +kernel
private theorem ug_w111_7045_stage5_6 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 80 6602565 297485002 = (6749330, 316378252) := by decide +kernel
private theorem ug_w111_7045_stage5_7 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 54 6749330 316378252 = (6750887, 316615591) := by decide +kernel
private theorem ug_w111_7045_stage5_8 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 28 6750887 316615591 = (6750887, 316615591) := by decide +kernel
private theorem ug_w111_7045_stage5_9 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 26 2 6750887 316615591 = (6750887, 316615591) := by decide +kernel
private theorem ug_w111_7045_stage5_10 : pluckerChunk 162 50 50 24 212 10 25 cML_ug_w111_7045_stage5 rIL_ug_w111_7045_stage5 675 2 0 6750887 316615591 = (6750887, 316615591) := by decide +kernel
private theorem ug_w111_7045_stage5 : pluckerUGFast 162 50 50 24 212 10 = (6750887, 316615591) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_stage5 root_ug_w111_7045_stage5 cm_ug_w111_7045_stage5 rl_ug_w111_7045_stage5
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage5_9]
  exact ug_w111_7045_stage5_10
private def cML_other_w111_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 399, 422, 444, 465, 485, 504, 522, 539, 555, 570, 584, 597, 609, 620, 630, 639, 647, 654, 660, 665, 669, 672, 674]
private def rIL_other_w111_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669]
private theorem cMF_other_w111_7045_stage5 : cFastB 50 50 24 212 50 50 = 675 := by decide +kernel
private theorem root_other_w111_7045_stage5 : Nat.sqrt 675 = 25 := by decide +kernel
private theorem cm_other_w111_7045_stage5 : buildCMid 50 50 24 212 (nmin (162 + 1) 50) 0 = cML_other_w111_7045_stage5 := by decide +kernel
private theorem rl_other_w111_7045_stage5 : buildRInf 26 675 200 1 = rIL_other_w111_7045_stage5 := by decide +kernel
private theorem other_w111_7045_stage5_0 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 236 0 0 = (215901, 6225771) := by decide +kernel
private theorem other_w111_7045_stage5_1 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 210 215901 6225771 = (1437377, 44721582) := by decide +kernel
private theorem other_w111_7045_stage5_2 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 184 1437377 44721582 = (3034596, 119329879) := by decide +kernel
private theorem other_w111_7045_stage5_3 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 158 3034596 119329879 = (4175411, 202162954) := by decide +kernel
private theorem other_w111_7045_stage5_4 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 132 4175411 202162954 = (4859926, 269485209) := by decide +kernel
private theorem other_w111_7045_stage5_5 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 106 4859926 269485209 = (5098141, 298844605) := by decide +kernel
private theorem other_w111_7045_stage5_6 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 80 5098141 298844605 = (5105036, 299860231) := by decide +kernel
private theorem other_w111_7045_stage5_7 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 54 5105036 299860231 = (5105036, 299860231) := by decide +kernel
private theorem other_w111_7045_stage5_8 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 28 5105036 299860231 = (5105036, 299860231) := by decide +kernel
private theorem other_w111_7045_stage5_9 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 26 2 5105036 299860231 = (5105036, 299860231) := by decide +kernel
private theorem other_w111_7045_stage5_10 : pluckerChunk 162 50 50 24 212 26 25 cML_other_w111_7045_stage5 rIL_other_w111_7045_stage5 675 2 0 5105036 299860231 = (5105036, 299860231) := by decide +kernel
private theorem other_w111_7045_stage5 : pluckerUGFast 162 50 50 24 212 26 = (5105036, 299860231) := by
  apply pluckerUGFast_of_chunk cMF_other_w111_7045_stage5 root_other_w111_7045_stage5 cm_other_w111_7045_stage5 rl_other_w111_7045_stage5
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage5_9]
  exact other_w111_7045_stage5_10
theorem w111_7045_stage5 : skewCheck 1181 1260 25000 26 ⟨119,162,50,50,24,10,233⟩ = true :=
  skewCheck_of_vals stats_w111_7045_stage5 rank_w111_7045_stage5 other_w111_7045_stage5 ug_w111_7045_stage5 (by decide +kernel)

private theorem stats_w111_7045_stage6 : triStatsFast 159 50 50 23 = (90720, 8308216, 2924732) := by decide +kernel
private theorem rank_w111_7045_stage6_0 : triRankChunk 117 50 50 23 70 90 0 = 437857 := by decide +kernel
private theorem rank_w111_7045_stage6_1 : triRankChunk 117 50 50 23 70 20 437857 = 2943396 := by decide +kernel
private theorem rank_w111_7045_stage6_2 : triRankChunk 117 50 50 23 20 0 2943396 = 3101631 := by decide +kernel
private theorem rank_w111_7045_stage6 : triRankFastB 117 159 50 50 23 = 3101631 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage6_0]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w111_7045_stage6_1]
  exact rank_w111_7045_stage6_2
private def cML_ug_w111_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_ug_w111_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648]
private theorem cMF_ug_w111_7045_stage6 : cFastB 50 50 23 209 50 50 = 672 := by decide +kernel
private theorem root_ug_w111_7045_stage6 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_ug_w111_7045_stage6 : buildCMid 50 50 23 209 (nmin (159 + 1) 50) 0 = cML_ug_w111_7045_stage6 := by decide +kernel
private theorem rl_ug_w111_7045_stage6 : buildRInf 8 672 200 1 = rIL_ug_w111_7045_stage6 := by decide +kernel
private theorem ug_w111_7045_stage6_0 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 233 0 0 = (241836, 2620008) := by decide +kernel
private theorem ug_w111_7045_stage6_1 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 207 241836 2620008 = (1627316, 21302261) := by decide +kernel
private theorem ug_w111_7045_stage6_2 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 181 1627316 21302261 = (3530961, 70401300) := by decide +kernel
private theorem ug_w111_7045_stage6_3 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 155 3530961 70401300 = (4997828, 144431536) := by decide +kernel
private theorem ug_w111_7045_stage6_4 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 129 4997828 144431536 = (6010424, 221601044) := by decide +kernel
private theorem ug_w111_7045_stage6_5 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 103 6010424 221601044 = (6568787, 278292150) := by decide +kernel
private theorem ug_w111_7045_stage6_6 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 77 6568787 278292150 = (6719894, 297231999) := by decide +kernel
private theorem ug_w111_7045_stage6_7 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 51 6719894 297231999 = (6722054, 297552812) := by decide +kernel
private theorem ug_w111_7045_stage6_8 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 26 25 6722054 297552812 = (6722054, 297552812) := by decide +kernel
private theorem ug_w111_7045_stage6_9 : pluckerChunk 159 50 50 23 209 8 25 cML_ug_w111_7045_stage6 rIL_ug_w111_7045_stage6 672 25 0 6722054 297552812 = (6722054, 297552812) := by decide +kernel
private theorem ug_w111_7045_stage6 : pluckerUGFast 159 50 50 23 209 8 = (6722054, 297552812) := by
  apply pluckerUGFast_of_chunk cMF_ug_w111_7045_stage6 root_ug_w111_7045_stage6 cm_ug_w111_7045_stage6 rl_ug_w111_7045_stage6
  rw [show 50 + 209 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w111_7045_stage6_8]
  exact ug_w111_7045_stage6_9
private def cML_other_w111_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_other_w111_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_other_w111_7045_stage6 : cFastB 50 50 23 209 50 50 = 672 := by decide +kernel
private theorem root_other_w111_7045_stage6 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_other_w111_7045_stage6 : buildCMid 50 50 23 209 (nmin (159 + 1) 50) 0 = cML_other_w111_7045_stage6 := by decide +kernel
private theorem rl_other_w111_7045_stage6 : buildRInf 28 672 200 1 = rIL_other_w111_7045_stage6 := by decide +kernel
private theorem other_w111_7045_stage6_0 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 233 0 0 = (207256, 6391188) := by decide +kernel
private theorem other_w111_7045_stage6_1 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 207 207256 6391188 = (1372722, 45473151) := by decide +kernel
private theorem other_w111_7045_stage6_2 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 181 1372722 45473151 = (2874465, 118696868) := by decide +kernel
private theorem other_w111_7045_stage6_3 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 155 2874465 118696868 = (3921849, 196874994) := by decide +kernel
private theorem other_w111_7045_stage6_4 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 129 3921849 196874994 = (4514961, 256379275) := by decide +kernel
private theorem other_w111_7045_stage6_5 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 103 4514961 256379275 = (4678215, 276750564) := by decide +kernel
private theorem other_w111_7045_stage6_6 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 77 4678215 276750564 = (4679046, 276875865) := by decide +kernel
private theorem other_w111_7045_stage6_7 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 51 4679046 276875865 = (4679046, 276875865) := by decide +kernel
private theorem other_w111_7045_stage6_8 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 26 25 4679046 276875865 = (4679046, 276875865) := by decide +kernel
private theorem other_w111_7045_stage6_9 : pluckerChunk 159 50 50 23 209 28 25 cML_other_w111_7045_stage6 rIL_other_w111_7045_stage6 672 25 0 4679046 276875865 = (4679046, 276875865) := by decide +kernel
private theorem other_w111_7045_stage6 : pluckerUGFast 159 50 50 23 209 28 = (4679046, 276875865) := by
  apply pluckerUGFast_of_chunk cMF_other_w111_7045_stage6 root_other_w111_7045_stage6 cm_other_w111_7045_stage6 rl_other_w111_7045_stage6
  rw [show 50 + 209 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w111_7045_stage6_8]
  exact other_w111_7045_stage6_9
theorem w111_7045_stage6 : skewCheck 1181 1260 25000 28 ⟨117,159,50,50,23,8,223⟩ = true :=
  skewCheck_of_vals stats_w111_7045_stage6 rank_w111_7045_stage6 other_w111_7045_stage6 ug_w111_7045_stage6 (by decide +kernel)

theorem w111_7045_window_dimensions : windowCheck win704611 = true :=
  windowCheck_of_rows (W := win704611) (by decide) (by decide) (by decide) w111_7045_row0 w111_7045_row0 w111_7045_row0 w111_7045_row0 w111_7045_row0 w111_7045_row0 w111_7045_row6 w111_7045_row7 w111_7045_row7 w111_7045_row9 w111_7045_row10 w111_7045_row10

#print axioms w111_7045_window_dimensions

end Koala7000.MiddleBanks
