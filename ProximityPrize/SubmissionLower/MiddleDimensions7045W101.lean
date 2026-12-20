import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704601 : WindowCert :=
  { lo := 876, hi := 1000
    ones := ![
    ⟨212,289,93,93,44,6,13623⟩,
    ⟨212,289,93,93,44,6,13623⟩,
    ⟨212,289,93,93,44,6,13623⟩,
    ⟨212,289,93,93,44,6,13623⟩,
    ⟨212,289,93,93,44,6,13623⟩,
    ⟨212,289,93,93,44,6,13623⟩,
    ⟨299,407,132,132,62,9,742⟩,
    ⟨300,408,132,132,62,9,742⟩,
    ⟨300,408,132,132,62,11,875⟩,
    ⟨285,387,126,126,59,2,477⟩]
    h0 := ⟨106,144,46,46,21,5,185⟩
    h1 := ⟨106,144,46,46,21,5,185⟩
    mI := 0
    skI := ⟨106,216,69,69,32,5,5⟩
    mT := 0
    skT := ⟨106,278,94,94,44,6,5⟩
    mU := 0
    skU := ⟨106,278,94,94,44,6,5⟩
  }

private theorem stats_w101_7045_row0 : triStatsFast 289 93 93 44 = (547875, 91482000, 32985045) := by decide +kernel
private theorem rank_w101_7045_row0_0 : triRankChunk 212 93 93 44 70 220 0 = 774455 := by decide +kernel
private theorem rank_w101_7045_row0_1 : triRankChunk 212 93 93 44 70 150 774455 = 6491150 := by decide +kernel
private theorem rank_w101_7045_row0_2 : triRankChunk 212 93 93 44 70 80 6491150 = 21804105 := by decide +kernel
private theorem rank_w101_7045_row0_3 : triRankChunk 212 93 93 44 70 10 21804105 = 33491395 := by decide +kernel
private theorem rank_w101_7045_row0_4 : triRankChunk 212 93 93 44 10 0 33491395 = 33536550 := by decide +kernel
private theorem rank_w101_7045_row0 : triRankFastB 212 289 93 93 44 = 33536550 := by
  apply triRankFastB_of_chunk
  rw [show 289 + 1 = 70 + 220 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row0_0]
  rw [show 220 = 70 + 150 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row0_1]
  rw [show 150 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row0_2]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row0_3]
  exact rank_w101_7045_row0_4
private def cML_ug_w101_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_ug_w101_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241]
private theorem cMF_ug_w101_7045_row0 : cFastB 93 93 44 382 93 93 = 2250 := by decide +kernel
private theorem root_ug_w101_7045_row0 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem cm_ug_w101_7045_row0 : buildCMid 93 93 44 382 (nmin (289 + 1) 93) 0 = cML_ug_w101_7045_row0 := by decide +kernel
private theorem rl_ug_w101_7045_row0 : buildRInf 6 2250 200 1 = rIL_ug_w101_7045_row0 := by decide +kernel
private theorem ug_w101_7045_row0_0 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 449 0 0 = (470064, 4147884) := by decide +kernel
private theorem ug_w101_7045_row0_1 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 423 470064 4147884 = (3315348, 36509739) := by decide +kernel
private theorem ug_w101_7045_row0_2 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 397 3315348 36509739 = (10383529, 137397008) := by decide +kernel
private theorem ug_w101_7045_row0_3 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 371 10383529 137397008 = (22497288, 357178644) := by decide +kernel
private theorem ug_w101_7045_row0_4 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 345 22497288 357178644 = (34930331, 743269295) := by decide +kernel
private theorem ug_w101_7045_row0_5 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 319 34930331 743269295 = (46136122, 1321901118) := by decide +kernel
private theorem ug_w101_7045_row0_6 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 293 46136122 1321901118 = (55882153, 2066126457) := by decide +kernel
private theorem ug_w101_7045_row0_7 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 267 55882153 2066126457 = (64108553, 2907119662) := by decide +kernel
private theorem ug_w101_7045_row0_8 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 241 64108553 2907119662 = (70813953, 3765976167) := by decide +kernel
private theorem ug_w101_7045_row0_9 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 215 70813953 3765976167 = (75998353, 4563603972) := by decide +kernel
private theorem ug_w101_7045_row0_10 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 189 75998353 4563603972 = (79661758, 5220912047) := by decide +kernel
private theorem ug_w101_7045_row0_11 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 163 79661758 5220912047 = (81837732, 5666120348) := by decide +kernel
private theorem ug_w101_7045_row0_12 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 137 81837732 5666120348 = (82767167, 5879567485) := by decide +kernel
private theorem ug_w101_7045_row0_13 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 111 82767167 5879567485 = (82933398, 5921938702) := by decide +kernel
private theorem ug_w101_7045_row0_14 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 85 82933398 5921938702 = (82933473, 5921960085) := by decide +kernel
private theorem ug_w101_7045_row0_15 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 59 82933473 5921960085 = (82933473, 5921960085) := by decide +kernel
private theorem ug_w101_7045_row0_16 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 33 82933473 5921960085 = (82933473, 5921960085) := by decide +kernel
private theorem ug_w101_7045_row0_17 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 26 7 82933473 5921960085 = (82933473, 5921960085) := by decide +kernel
private theorem ug_w101_7045_row0_18 : pluckerChunk 289 93 93 44 382 6 47 cML_ug_w101_7045_row0 rIL_ug_w101_7045_row0 2250 7 0 82933473 5921960085 = (82933473, 5921960085) := by decide +kernel
private theorem ug_w101_7045_row0 : pluckerUGFast 289 93 93 44 382 6 = (82933473, 5921960085) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_row0 root_ug_w101_7045_row0 cm_ug_w101_7045_row0 rl_ug_w101_7045_row0
  rw [show 93 + 382 = 26 + 449 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_0]
  rw [show 449 = 26 + 423 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_1]
  rw [show 423 = 26 + 397 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_2]
  rw [show 397 = 26 + 371 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_3]
  rw [show 371 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_4]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_5]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_6]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_7]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_8]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_9]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_10]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_11]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_12]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_13]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_14]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_15]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_16]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row0_17]
  exact ug_w101_7045_row0_18
private theorem w101_7045_row0 : rowCheck 876 1000 1 ⟨212,289,93,93,44,6,13623⟩ = true :=
  rowCheck_of_vals stats_w101_7045_row0 rank_w101_7045_row0 ug_w101_7045_row0 (by decide +kernel)

private theorem stats_w101_7045_row6 : triStatsFast 407 132 132 62 = (1529766, 360110793, 130780482) := by decide +kernel
private theorem rank_w101_7045_row6_0 : triRankChunk 299 132 132 62 70 338 0 = 1136817 := by decide +kernel
private theorem rank_w101_7045_row6_1 : triRankChunk 299 132 132 62 70 268 1136817 = 9068171 := by decide +kernel
private theorem rank_w101_7045_row6_2 : triRankChunk 299 132 132 62 70 198 9068171 = 31380401 := by decide +kernel
private theorem rank_w101_7045_row6_3 : triRankChunk 299 132 132 62 70 128 31380401 = 74131911 := by decide +kernel
private theorem rank_w101_7045_row6_4 : triRankChunk 299 132 132 62 70 58 74131911 = 123203822 := by decide +kernel
private theorem rank_w101_7045_row6_5 : triRankChunk 299 132 132 62 58 0 123203822 = 131972697 := by decide +kernel
private theorem rank_w101_7045_row6 : triRankFastB 299 407 132 132 62 = 131972697 := by
  apply triRankFastB_of_chunk
  rw [show 407 + 1 = 70 + 338 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row6_0]
  rw [show 338 = 70 + 268 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row6_1]
  rw [show 268 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row6_2]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row6_3]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row6_4]
  exact rank_w101_7045_row6_5
private def cML_ug_w101_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w101_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w101_7045_row6 : cFastB 132 132 62 539 132 132 = 4473 := by decide +kernel
private theorem root_ug_w101_7045_row6 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w101_7045_row6 : buildCMid 132 132 62 539 (nmin (407 + 1) 132) 0 = cML_ug_w101_7045_row6 := by decide +kernel
private theorem rl_ug_w101_7045_row6 : buildRInf 9 4473 200 1 = rIL_ug_w101_7045_row6 := by decide +kernel
private theorem ug_w101_7045_row6_0 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 645 0 0 = (668899, 7907066) := by decide +kernel
private theorem ug_w101_7045_row6_1 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 619 668899 7907066 = (4781943, 66943608) := by decide +kernel
private theorem ug_w101_7045_row6_2 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 593 4781943 66943608 = (15197429, 246208360) := by decide +kernel
private theorem ug_w101_7045_row6_3 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 567 15197429 246208360 = (34354759, 632871834) := by decide +kernel
private theorem ug_w101_7045_row6_4 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 541 34354759 632871834 = (64269970, 1328101716) := by decide +kernel
private theorem ug_w101_7045_row6_5 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 515 64269970 1328101716 = (100495992, 2434423087) := by decide +kernel
private theorem ug_w101_7045_row6_6 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 489 100495992 2434423087 = (134872239, 4035498066) := by decide +kernel
private theorem ug_w101_7045_row6_7 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 463 134872239 4035498066 = (166815988, 6180230112) := by decide +kernel
private theorem ug_w101_7045_row6_8 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 437 166815988 6180230112 = (195949317, 8833114648) := by decide +kernel
private theorem ug_w101_7045_row6_9 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 411 195949317 8833114648 = (222089279, 11883485599) := by decide +kernel
private theorem ug_w101_7045_row6_10 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 385 222089279 11883485599 = (245205528, 15180391068) := by decide +kernel
private theorem ug_w101_7045_row6_11 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 359 245205528 15180391068 = (265298029, 18566602221) := by decide +kernel
private theorem ug_w101_7045_row6_12 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 333 265298029 18566602221 = (282366782, 21884884162) := by decide +kernel
private theorem ug_w101_7045_row6_13 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 307 282366782 21884884162 = (296411787, 24978001995) := by decide +kernel
private theorem ug_w101_7045_row6_14 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 281 296411787 24978001995 = (307433044, 27688720824) := by decide +kernel
private theorem ug_w101_7045_row6_15 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 255 307433044 27688720824 = (315436904, 29861620852) := by decide +kernel
private theorem ug_w101_7045_row6_16 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 229 315436904 29861620852 = (320579665, 31388132625) := by decide +kernel
private theorem ug_w101_7045_row6_17 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 203 320579665 31388132625 = (323297107, 32264352871) := by decide +kernel
private theorem ug_w101_7045_row6_18 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 177 323297107 32264352871 = (324257118, 32599714126) := by decide +kernel
private theorem ug_w101_7045_row6_19 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 151 324257118 32599714126 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w101_7045_row6_20 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 125 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w101_7045_row6_21 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 99 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w101_7045_row6_22 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 73 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w101_7045_row6_23 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 47 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w101_7045_row6_24 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 26 21 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w101_7045_row6_25 : pluckerChunk 407 132 132 62 539 9 66 cML_ug_w101_7045_row6 rIL_ug_w101_7045_row6 4473 21 0 324354463 32636403367 = (324354463, 32636403367) := by decide +kernel
private theorem ug_w101_7045_row6 : pluckerUGFast 407 132 132 62 539 9 = (324354463, 32636403367) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_row6 root_ug_w101_7045_row6 cm_ug_w101_7045_row6 rl_ug_w101_7045_row6
  rw [show 132 + 539 = 26 + 645 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_0]
  rw [show 645 = 26 + 619 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_1]
  rw [show 619 = 26 + 593 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_2]
  rw [show 593 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_3]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_4]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_5]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_6]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_7]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_8]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_9]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_10]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_11]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_12]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_13]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_14]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_15]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_16]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_17]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_18]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_19]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_20]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_21]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_22]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_23]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row6_24]
  exact ug_w101_7045_row6_25
private theorem w101_7045_row6 : rowCheck 876 1000 1 ⟨299,407,132,132,62,9,742⟩ = true :=
  rowCheck_of_vals stats_w101_7045_row6 rank_w101_7045_row6 ug_w101_7045_row6 (by decide +kernel)

private theorem stats_w101_7045_row7 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w101_7045_row7_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w101_7045_row7_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w101_7045_row7_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w101_7045_row7_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w101_7045_row7_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w101_7045_row7_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w101_7045_row7 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row7_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row7_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row7_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row7_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row7_4]
  exact rank_w101_7045_row7_5
private def cML_ug_w101_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w101_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w101_7045_row7 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w101_7045_row7 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w101_7045_row7 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w101_7045_row7 := by decide +kernel
private theorem rl_ug_w101_7045_row7 : buildRInf 9 4473 200 1 = rIL_ug_w101_7045_row7 := by decide +kernel
private theorem ug_w101_7045_row7_0 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w101_7045_row7_1 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w101_7045_row7_2 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w101_7045_row7_3 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w101_7045_row7_4 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w101_7045_row7_5 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem ug_w101_7045_row7_6 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem ug_w101_7045_row7_7 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem ug_w101_7045_row7_8 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem ug_w101_7045_row7_9 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem ug_w101_7045_row7_10 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem ug_w101_7045_row7_11 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem ug_w101_7045_row7_12 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem ug_w101_7045_row7_13 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem ug_w101_7045_row7_14 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem ug_w101_7045_row7_15 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem ug_w101_7045_row7_16 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem ug_w101_7045_row7_17 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem ug_w101_7045_row7_18 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem ug_w101_7045_row7_19 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w101_7045_row7_20 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w101_7045_row7_21 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w101_7045_row7_22 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w101_7045_row7_23 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w101_7045_row7_24 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w101_7045_row7_25 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w101_7045_row7 rIL_ug_w101_7045_row7 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w101_7045_row7 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_row7 root_ug_w101_7045_row7 cm_ug_w101_7045_row7 rl_ug_w101_7045_row7
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row7_24]
  exact ug_w101_7045_row7_25
private theorem w101_7045_row7 : rowCheck 876 1000 1 ⟨300,408,132,132,62,9,742⟩ = true :=
  rowCheck_of_vals stats_w101_7045_row7 rank_w101_7045_row7 ug_w101_7045_row7 (by decide +kernel)

private theorem stats_w101_7045_row8 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w101_7045_row8_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w101_7045_row8_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w101_7045_row8_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w101_7045_row8_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w101_7045_row8_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w101_7045_row8_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w101_7045_row8 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row8_4]
  exact rank_w101_7045_row8_5
private def cML_ug_w101_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w101_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584, 3646, 3708, 3771, 3834, 3898, 3962, 4027, 4092, 4158, 4224, 4291, 4358, 4426]
private theorem cMF_ug_w101_7045_row8 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w101_7045_row8 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w101_7045_row8 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w101_7045_row8 := by decide +kernel
private theorem rl_ug_w101_7045_row8 : buildRInf 11 4473 200 1 = rIL_ug_w101_7045_row8 := by decide +kernel
private theorem ug_w101_7045_row8_0 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 646 0 0 = (667170, 9220980) := by decide +kernel
private theorem ug_w101_7045_row8_1 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 620 667170 9220980 = (4769190, 76303833) := by decide +kernel
private theorem ug_w101_7045_row8_2 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 594 4769190 76303833 = (15155569, 275844187) := by decide +kernel
private theorem ug_w101_7045_row8_3 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 568 15155569 275844187 = (34256921, 699595495) := by decide +kernel
private theorem ug_w101_7045_row8_4 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 542 34256921 699595495 = (64080482, 1452393785) := by decide +kernel
private theorem ug_w101_7045_row8_5 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 516 64080482 1452393785 = (100150445, 2638158972) := by decide +kernel
private theorem ug_w101_7045_row8_6 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 490 100150445 2638158972 = (134267640, 4336997360) := by decide +kernel
private theorem ug_w101_7045_row8_7 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 464 134267640 4336997360 = (165868281, 6584093771) := by decide +kernel
private theorem ug_w101_7045_row8_8 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 438 165868281 6584093771 = (194614107, 9327654865) := by decide +kernel
private theorem ug_w101_7045_row8_9 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 412 194614107 9327654865 = (220352690, 12447759021) := by decide +kernel
private theorem ug_w101_7045_row8_10 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 386 220352690 12447759021 = (243067525, 15790506481) := by decide +kernel
private theorem ug_w101_7045_row8_11 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 360 243067525 15790506481 = (262758612, 19198662349) := by decide +kernel
private theorem ug_w101_7045_row8_12 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 334 262758612 19198662349 = (279425951, 22514991729) := by decide +kernel
private theorem ug_w101_7045_row8_13 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 308 279425951 22514991729 = (293069542, 25582259725) := by decide +kernel
private theorem ug_w101_7045_row8_14 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 282 293069542 25582259725 = (303689385, 28243231441) := by decide +kernel
private theorem ug_w101_7045_row8_15 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 256 303689385 28243231441 = (311293499, 30342998955) := by decide +kernel
private theorem ug_w101_7045_row8_16 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 230 311293499 30342998955 = (316061756, 31780962117) := by decide +kernel
private theorem ug_w101_7045_row8_17 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 204 316061756 31780962117 = (318472801, 32570282609) := by decide +kernel
private theorem ug_w101_7045_row8_18 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 178 318472801 32570282609 = (319238462, 32841784947) := by decide +kernel
private theorem ug_w101_7045_row8_19 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 152 319238462 32841784947 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w101_7045_row8_20 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 126 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w101_7045_row8_21 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 100 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w101_7045_row8_22 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 74 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w101_7045_row8_23 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 48 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w101_7045_row8_24 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 26 22 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w101_7045_row8_25 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w101_7045_row8 rIL_ug_w101_7045_row8 4473 22 0 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w101_7045_row8 : pluckerUGFast 408 132 132 62 540 11 = (319289750, 32861399672) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_row8 root_ug_w101_7045_row8 cm_ug_w101_7045_row8 rl_ug_w101_7045_row8
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row8_24]
  exact ug_w101_7045_row8_25
private theorem w101_7045_row8 : rowCheck 876 1000 1 ⟨300,408,132,132,62,11,875⟩ = true :=
  rowCheck_of_vals stats_w101_7045_row8 rank_w101_7045_row8 ug_w101_7045_row8 (by decide +kernel)

private theorem stats_w101_7045_row9 : triStatsFast 387 126 126 59 = (1326000, 296952260, 108162770) := by decide +kernel
private theorem rank_w101_7045_row9_0 : triRankChunk 285 126 126 59 70 318 0 = 1131664 := by decide +kernel
private theorem rank_w101_7045_row9_1 : triRankChunk 285 126 126 59 70 248 1131664 = 8899183 := by decide +kernel
private theorem rank_w101_7045_row9_2 : triRankChunk 285 126 126 59 70 178 8899183 = 30524591 := by decide +kernel
private theorem rank_w101_7045_row9_3 : triRankChunk 285 126 126 59 70 108 30524591 = 71028071 := by decide +kernel
private theorem rank_w101_7045_row9_4 : triRankChunk 285 126 126 59 70 38 71028071 = 106801116 := by decide +kernel
private theorem rank_w101_7045_row9_5 : triRankChunk 285 126 126 59 38 0 106801116 = 109342746 := by decide +kernel
private theorem rank_w101_7045_row9 : triRankFastB 285 387 126 126 59 = 109342746 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row9_4]
  exact rank_w101_7045_row9_5
private def cML_ug_w101_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2369, 2427, 2484, 2540, 2595, 2649, 2702, 2754, 2805, 2855, 2904, 2952, 2999, 3045, 3090, 3134, 3177, 3219, 3260, 3300, 3339, 3377, 3414, 3450, 3485, 3519, 3552, 3584, 3615, 3645, 3674, 3702, 3729, 3755, 3780, 3804, 3827, 3849, 3870, 3890, 3909, 3927, 3944, 3960, 3975, 3989, 4002, 4014, 4025, 4035, 4044, 4052, 4059, 4065, 4070, 4074, 4077, 4079]
private def rIL_ug_w101_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023]
private theorem cMF_ug_w101_7045_row9 : cFastB 126 126 59 513 126 126 = 4080 := by decide +kernel
private theorem root_ug_w101_7045_row9 : Nat.sqrt 4080 = 63 := by decide +kernel
private theorem cm_ug_w101_7045_row9 : buildCMid 126 126 59 513 (nmin (387 + 1) 126) 0 = cML_ug_w101_7045_row9 := by decide +kernel
private theorem rl_ug_w101_7045_row9 : buildRInf 2 4080 200 1 = rIL_ug_w101_7045_row9 := by decide +kernel
private theorem ug_w101_7045_row9_0 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 613 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w101_7045_row9_1 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 587 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w101_7045_row9_2 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 561 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w101_7045_row9_3 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 535 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w101_7045_row9_4 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 509 33082865 378019426 = (61666341, 844950352) := by decide +kernel
private theorem ug_w101_7045_row9_5 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 483 61666341 844950352 = (93605121, 1623582571) := by decide +kernel
private theorem ug_w101_7045_row9_6 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 457 93605121 1623582571 = (124007074, 2795750791) := by decide +kernel
private theorem ug_w101_7045_row9_7 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 431 124007074 2795750791 = (152366758, 4423419914) := by decide +kernel
private theorem ug_w101_7045_row9_8 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 405 152366758 4423419914 = (178247210, 6505415550) := by decide +kernel
private theorem ug_w101_7045_row9_9 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 379 178247210 6505415550 = (201418852, 8957581475) := by decide +kernel
private theorem ug_w101_7045_row9_10 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 353 201418852 8957581475 = (221833168, 11646496873) := by decide +kernel
private theorem ug_w101_7045_row9_11 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 327 221833168 11646496873 = (239489404, 14428870623) := by decide +kernel
private theorem ug_w101_7045_row9_12 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 301 239489404 14428870623 = (254387560, 17161282565) := by decide +kernel
private theorem ug_w101_7045_row9_13 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 275 254387560 17161282565 = (266527636, 19700312539) := by decide +kernel
private theorem ug_w101_7045_row9_14 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 249 266527636 19700312539 = (275909670, 21902549885) := by decide +kernel
private theorem ug_w101_7045_row9_15 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 223 275909670 21902549885 = (282563863, 23632883585) := by decide +kernel
private theorem ug_w101_7045_row9_16 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 197 282563863 23632883585 = (286691844, 24810042932) := by decide +kernel
private theorem ug_w101_7045_row9_17 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 171 286691844 24810042932 = (288724225, 25441494406) := by decide +kernel
private theorem ug_w101_7045_row9_18 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 145 288724225 25441494406 = (289320106, 25642674649) := by decide +kernel
private theorem ug_w101_7045_row9_19 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 119 289320106 25642674649 = (289347805, 25652792174) := by decide +kernel
private theorem ug_w101_7045_row9_20 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 93 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem ug_w101_7045_row9_21 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 67 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem ug_w101_7045_row9_22 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 41 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem ug_w101_7045_row9_23 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 26 15 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem ug_w101_7045_row9_24 : pluckerChunk 387 126 126 59 513 2 63 cML_ug_w101_7045_row9 rIL_ug_w101_7045_row9 4080 15 0 289347805 25652792174 = (289347805, 25652792174) := by decide +kernel
private theorem ug_w101_7045_row9 : pluckerUGFast 387 126 126 59 513 2 = (289347805, 25652792174) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_row9 root_ug_w101_7045_row9 cm_ug_w101_7045_row9 rl_ug_w101_7045_row9
  rw [show 126 + 513 = 26 + 613 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_0]
  rw [show 613 = 26 + 587 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_1]
  rw [show 587 = 26 + 561 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_2]
  rw [show 561 = 26 + 535 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_3]
  rw [show 535 = 26 + 509 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_4]
  rw [show 509 = 26 + 483 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_5]
  rw [show 483 = 26 + 457 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_6]
  rw [show 457 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_7]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_8]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_9]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_10]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_11]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_12]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_13]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_14]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_15]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_16]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_17]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_18]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_19]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_20]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_21]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_22]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row9_23]
  exact ug_w101_7045_row9_24
private theorem w101_7045_row9 : rowCheck 876 1000 1 ⟨285,387,126,126,59,2,477⟩ = true :=
  rowCheck_of_vals stats_w101_7045_row9 rank_w101_7045_row9 ug_w101_7045_row9 (by decide +kernel)

private theorem stats_w101_7045_row10 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem rank_w101_7045_row10_0 : triRankChunk 106 46 46 21 70 75 0 = 419563 := by decide +kernel
private theorem rank_w101_7045_row10_1 : triRankChunk 106 46 46 21 70 5 419563 = 2154842 := by decide +kernel
private theorem rank_w101_7045_row10_2 : triRankChunk 106 46 46 21 5 0 2154842 = 2158447 := by decide +kernel
private theorem rank_w101_7045_row10 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row10_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_row10_1]
  exact rank_w101_7045_row10_2
private def cML_ug_w101_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_ug_w101_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555]
private theorem cMF_ug_w101_7045_row10 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem root_ug_w101_7045_row10 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem cm_ug_w101_7045_row10 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_ug_w101_7045_row10 := by decide +kernel
private theorem rl_ug_w101_7045_row10 : buildRInf 5 572 200 1 = rIL_ug_w101_7045_row10 := by decide +kernel
private theorem ug_w101_7045_row10_0 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 210 0 0 = (221088, 1732380) := by decide +kernel
private theorem ug_w101_7045_row10_1 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 184 221088 1732380 = (1435122, 14856287) := by decide +kernel
private theorem ug_w101_7045_row10_2 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 158 1435122 14856287 = (2878542, 50310913) := by decide +kernel
private theorem ug_w101_7045_row10_3 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 132 2878542 50310913 = (3949560, 102993881) := by decide +kernel
private theorem ug_w101_7045_row10_4 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 106 3949560 102993881 = (4633906, 154142329) := by decide +kernel
private theorem ug_w101_7045_row10_5 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 80 4633906 154142329 = (4936085, 184155760) := by decide +kernel
private theorem ug_w101_7045_row10_6 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 54 4936085 184155760 = (4973672, 188712672) := by decide +kernel
private theorem ug_w101_7045_row10_7 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 28 4973672 188712672 = (4973672, 188712672) := by decide +kernel
private theorem ug_w101_7045_row10_8 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 26 2 4973672 188712672 = (4973672, 188712672) := by decide +kernel
private theorem ug_w101_7045_row10_9 : pluckerChunk 144 46 46 21 190 5 23 cML_ug_w101_7045_row10 rIL_ug_w101_7045_row10 572 2 0 4973672 188712672 = (4973672, 188712672) := by decide +kernel
private theorem ug_w101_7045_row10 : pluckerUGFast 144 46 46 21 190 5 = (4973672, 188712672) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_row10 root_ug_w101_7045_row10 cm_ug_w101_7045_row10 rl_ug_w101_7045_row10
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_row10_8]
  exact ug_w101_7045_row10_9
private theorem w101_7045_row10 : rowCheck 876 1000 2 ⟨106,144,46,46,21,5,185⟩ = true :=
  rowCheck_of_vals stats_w101_7045_row10 rank_w101_7045_row10 ug_w101_7045_row10 (by decide +kernel)

private theorem stats_w101_7045_stage0 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w101_7045_stage0_0 : triRankChunk 146 63 63 30 70 130 0 = 530788 := by decide +kernel
private theorem rank_w101_7045_stage0_1 : triRankChunk 146 63 63 30 70 60 530788 = 4405223 := by decide +kernel
private theorem rank_w101_7045_stage0_2 : triRankChunk 146 63 63 30 60 0 4405223 = 7525391 := by decide +kernel
private theorem rank_w101_7045_stage0 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage0_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage0_1]
  exact rank_w101_7045_stage0_2
private def cML_ug_w101_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_ug_w101_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w101_7045_stage0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_ug_w101_7045_stage0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_ug_w101_7045_stage0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_ug_w101_7045_stage0 := by decide +kernel
private theorem rl_ug_w101_7045_stage0 : buildRInf 37 1054 200 1 = rIL_ug_w101_7045_stage0 := by decide +kernel
private theorem ug_w101_7045_stage0_0 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 299 0 0 = (260855, 10390470) := by decide +kernel
private theorem ug_w101_7045_stage0_1 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 273 260855 10390470 = (1772235, 74521608) := by decide +kernel
private theorem ug_w101_7045_stage0_2 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 247 1772235 74521608 = (4835734, 224943339) := by decide +kernel
private theorem ug_w101_7045_stage0_3 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 221 4835734 224943339 = (7466232, 415482844) := by decide +kernel
private theorem ug_w101_7045_stage0_4 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 195 7466232 415482844 = (9384226, 604226217) := by decide +kernel
private theorem ug_w101_7045_stage0_5 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 169 9384226 604226217 = (10589716, 754123250) := by decide +kernel
private theorem ug_w101_7045_stage0_6 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 143 10589716 754123250 = (11092702, 829618079) := by decide +kernel
private theorem ug_w101_7045_stage0_7 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 117 11092702 829618079 = (11136937, 837348373) := by decide +kernel
private theorem ug_w101_7045_stage0_8 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 91 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w101_7045_stage0_9 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 65 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w101_7045_stage0_10 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 39 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w101_7045_stage0_11 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 26 13 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w101_7045_stage0_12 : pluckerChunk 199 63 63 30 262 37 32 cML_ug_w101_7045_stage0 rIL_ug_w101_7045_stage0 1054 13 0 11136937 837348373 = (11136937, 837348373) := by decide +kernel
private theorem ug_w101_7045_stage0 : pluckerUGFast 199 63 63 30 262 37 = (11136937, 837348373) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_stage0 root_ug_w101_7045_stage0 cm_ug_w101_7045_stage0 rl_ug_w101_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage0_11]
  exact ug_w101_7045_stage0_12
private def cML_other_w101_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_other_w101_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem cMF_other_w101_7045_stage0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_other_w101_7045_stage0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_other_w101_7045_stage0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_other_w101_7045_stage0 := by decide +kernel
private theorem rl_other_w101_7045_stage0 : buildRInf 14 1054 200 1 = rIL_other_w101_7045_stage0 := by decide +kernel
private theorem other_w101_7045_stage0_0 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 299 0 0 = (300622, 5059438) := by decide +kernel
private theorem other_w101_7045_stage0_1 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 273 300622 5059438 = (2065554, 39324363) := by decide +kernel
private theorem other_w101_7045_stage0_2 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 247 2065554 39324363 = (5735969, 131889466) := by decide +kernel
private theorem other_w101_7045_stage0_3 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 221 5735969 131889466 = (9073373, 287027054) := by decide +kernel
private theorem other_w101_7045_stage0_4 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 195 9073373 287027054 = (11700335, 477013175) := by decide +kernel
private theorem other_w101_7045_stage0_5 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 169 11700335 477013175 = (13614793, 665019292) := by decide +kernel
private theorem other_w101_7045_stage0_6 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 143 13614793 665019292 = (14816747, 813995197) := by decide +kernel
private theorem other_w101_7045_stage0_7 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 117 14816747 813995197 = (15323477, 889582096) := by decide +kernel
private theorem other_w101_7045_stage0_8 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 91 15323477 889582096 = (15384164, 900077569) := by decide +kernel
private theorem other_w101_7045_stage0_9 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 65 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w101_7045_stage0_10 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 39 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w101_7045_stage0_11 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 26 13 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w101_7045_stage0_12 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w101_7045_stage0 rIL_other_w101_7045_stage0 1054 13 0 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w101_7045_stage0 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := by
  apply pluckerUGFast_of_chunk cMF_other_w101_7045_stage0 root_other_w101_7045_stage0 cm_other_w101_7045_stage0 rl_other_w101_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage0_11]
  exact other_w101_7045_stage0_12
theorem w101_7045_stage0 : skewCheck 876 1000 25000 14 ⟨146,199,63,63,30,37,214⟩ = true :=
  skewCheck_of_vals stats_w101_7045_stage0 rank_w101_7045_stage0 other_w101_7045_stage0 ug_w101_7045_stage0 (by decide +kernel)

private theorem stats_w101_7045_stage1 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem rank_w101_7045_stage1_0 : triRankChunk 159 69 69 32 70 147 0 = 597207 := by decide +kernel
private theorem rank_w101_7045_stage1_1 : triRankChunk 159 69 69 32 70 77 597207 = 4924552 := by decide +kernel
private theorem rank_w101_7045_stage1_2 : triRankChunk 159 69 69 32 70 7 4924552 = 10573175 := by decide +kernel
private theorem rank_w101_7045_stage1_3 : triRankChunk 159 69 69 32 7 0 10573175 = 10586153 := by decide +kernel
private theorem rank_w101_7045_stage1 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 70 + 147 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage1_0]
  rw [show 147 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage1_1]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage1_2]
  exact rank_w101_7045_stage1_3
private def cML_ug_w101_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_ug_w101_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852, 898, 944, 991, 1038, 1086, 1134, 1183, 1232]
private theorem cMF_ug_w101_7045_stage1 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem root_ug_w101_7045_stage1 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem cm_ug_w101_7045_stage1 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_ug_w101_7045_stage1 := by decide +kernel
private theorem rl_ug_w101_7045_stage1 : buildRInf 28 1254 200 1 = rIL_ug_w101_7045_stage1 := by decide +kernel
private theorem ug_w101_7045_stage1_0 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 328 0 0 = (305809, 9427977) := by decide +kernel
private theorem ug_w101_7045_stage1_1 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 302 305809 9427977 = (2103813, 69503505) := by decide +kernel
private theorem ug_w101_7045_stage1_2 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 276 2103813 69503505 = (6189809, 223720774) := by decide +kernel
private theorem ug_w101_7045_stage1_3 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 250 6189809 223720774 = (10250845, 459008272) := by decide +kernel
private theorem ug_w101_7045_stage1_4 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 224 10250845 459008272 = (13464185, 728722951) := by decide +kernel
private theorem ug_w101_7045_stage1_5 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 198 13464185 728722951 = (15829821, 988785026) := by decide +kernel
private theorem ug_w101_7045_stage1_6 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 172 15829821 988785026 = (17347753, 1195113889) := by decide +kernel
private theorem ug_w101_7045_stage1_7 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 146 17347753 1195113889 = (18027981, 1305229794) := by decide +kernel
private theorem ug_w101_7045_stage1_8 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 120 18027981 1305229794 = (18116101, 1321710568) := by decide +kernel
private theorem ug_w101_7045_stage1_9 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 94 18116101 1321710568 = (18116101, 1321710568) := by decide +kernel
private theorem ug_w101_7045_stage1_10 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 68 18116101 1321710568 = (18116101, 1321710568) := by decide +kernel
private theorem ug_w101_7045_stage1_11 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 42 18116101 1321710568 = (18116101, 1321710568) := by decide +kernel
private theorem ug_w101_7045_stage1_12 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 26 16 18116101 1321710568 = (18116101, 1321710568) := by decide +kernel
private theorem ug_w101_7045_stage1_13 : pluckerChunk 216 69 69 32 285 28 35 cML_ug_w101_7045_stage1 rIL_ug_w101_7045_stage1 1254 16 0 18116101 1321710568 = (18116101, 1321710568) := by decide +kernel
private theorem ug_w101_7045_stage1 : pluckerUGFast 216 69 69 32 285 28 = (18116101, 1321710568) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_stage1 root_ug_w101_7045_stage1 cm_ug_w101_7045_stage1 rl_ug_w101_7045_stage1
  rw [show 69 + 285 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_0]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_1]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_2]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_3]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_4]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_5]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_6]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_7]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_8]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_9]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_10]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_11]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage1_12]
  exact ug_w101_7045_stage1_13
private def cML_other_w101_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_other_w101_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906, 949, 992, 1036, 1080, 1125, 1170, 1216]
private theorem cMF_other_w101_7045_stage1 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem root_other_w101_7045_stage1 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem cm_other_w101_7045_stage1 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_other_w101_7045_stage1 := by decide +kernel
private theorem rl_other_w101_7045_stage1 : buildRInf 24 1254 200 1 = rIL_other_w101_7045_stage1 := by decide +kernel
private theorem other_w101_7045_stage1_0 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 328 0 0 = (312725, 8390185) := by decide +kernel
private theorem other_w101_7045_stage1_1 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 302 312725 8390185 = (2154825, 62566053) := by decide +kernel
private theorem other_w101_7045_stage1_2 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 276 2154825 62566053 = (6353717, 203920933) := by decide +kernel
private theorem other_w101_7045_stage1_3 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 250 6353717 203920933 = (10559130, 428829218) := by decide +kernel
private theorem other_w101_7045_stage1_4 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 224 10559130 428829218 = (13917238, 695649707) := by decide +kernel
private theorem other_w101_7045_stage1_5 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 198 13917238 695649707 = (16427642, 960345528) := by decide +kernel
private theorem other_w101_7045_stage1_6 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 172 16427642 960345528 = (18090342, 1178836073) := by decide +kernel
private theorem other_w101_7045_stage1_7 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 146 18090342 1178836073 = (18909434, 1307675241) := by decide +kernel
private theorem other_w101_7045_stage1_8 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 120 18909434 1307675241 = (19063235, 1335758117) := by decide +kernel
private theorem other_w101_7045_stage1_9 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 94 19063235 1335758117 = (19063273, 1335766205) := by decide +kernel
private theorem other_w101_7045_stage1_10 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 68 19063273 1335766205 = (19063273, 1335766205) := by decide +kernel
private theorem other_w101_7045_stage1_11 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 42 19063273 1335766205 = (19063273, 1335766205) := by decide +kernel
private theorem other_w101_7045_stage1_12 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 26 16 19063273 1335766205 = (19063273, 1335766205) := by decide +kernel
private theorem other_w101_7045_stage1_13 : pluckerChunk 216 69 69 32 285 24 35 cML_other_w101_7045_stage1 rIL_other_w101_7045_stage1 1254 16 0 19063273 1335766205 = (19063273, 1335766205) := by decide +kernel
private theorem other_w101_7045_stage1 : pluckerUGFast 216 69 69 32 285 24 = (19063273, 1335766205) := by
  apply pluckerUGFast_of_chunk cMF_other_w101_7045_stage1 root_other_w101_7045_stage1 cm_other_w101_7045_stage1 rl_other_w101_7045_stage1
  rw [show 69 + 285 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_0]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_1]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_2]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_3]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_4]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_5]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_6]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_7]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_8]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_9]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_10]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_11]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage1_12]
  exact other_w101_7045_stage1_13
theorem w101_7045_stage1 : skewCheck 876 1000 25000 24 ⟨159,216,69,69,32,28,185⟩ = true :=
  skewCheck_of_vals stats_w101_7045_stage1 rank_w101_7045_stage1 other_w101_7045_stage1 ug_w101_7045_stage1 (by decide +kernel)

private theorem stats_w101_7045_stage2 : triStatsFast 197 63 63 30 = (175491, 19956963, 7148724) := by decide +kernel
private theorem rank_w101_7045_stage2_0 : triRankChunk 145 63 63 30 70 128 0 = 554527 := by decide +kernel
private theorem rank_w101_7045_stage2_1 : triRankChunk 145 63 63 30 70 58 554527 = 4494672 := by decide +kernel
private theorem rank_w101_7045_stage2_2 : triRankChunk 145 63 63 30 58 0 4494672 = 7404614 := by decide +kernel
private theorem rank_w101_7045_stage2 : triRankFastB 145 197 63 63 30 = 7404614 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage2_0]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage2_1]
  exact rank_w101_7045_stage2_2
private def cML_ug_w101_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_ug_w101_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047]
private theorem cMF_ug_w101_7045_stage2 : cFastB 63 63 30 260 63 63 = 1054 := by decide +kernel
private theorem root_ug_w101_7045_stage2 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_ug_w101_7045_stage2 : buildCMid 63 63 30 260 (nmin (197 + 1) 63) 0 = cML_ug_w101_7045_stage2 := by decide +kernel
private theorem rl_ug_w101_7045_stage2 : buildRInf 18 1054 200 1 = rIL_ug_w101_7045_stage2 := by decide +kernel
private theorem ug_w101_7045_stage2_0 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 297 0 0 = (290248, 6046004) := by decide +kernel
private theorem ug_w101_7045_stage2_1 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 271 290248 6046004 = (1989036, 45828987) := by decide +kernel
private theorem ug_w101_7045_stage2_2 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 245 1989036 45828987 = (5498352, 149532914) := by decide +kernel
private theorem ug_w101_7045_stage2_3 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 219 5498352 149532914 = (8635079, 312212764) := by decide +kernel
private theorem ug_w101_7045_stage2_4 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 193 8635079 312212764 = (11059553, 500833807) := by decide +kernel
private theorem ug_w101_7045_stage2_5 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 167 11059553 500833807 = (12771523, 678370478) := by decide +kernel
private theorem ug_w101_7045_stage2_6 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 141 12771523 678370478 = (13770994, 807772822) := by decide +kernel
private theorem ug_w101_7045_stage2_7 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 115 13770994 807772822 = (14101661, 858927888) := by decide +kernel
private theorem ug_w101_7045_stage2_8 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 89 14101661 858927888 = (14116074, 861509501) := by decide +kernel
private theorem ug_w101_7045_stage2_9 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 63 14116074 861509501 = (14116074, 861509501) := by decide +kernel
private theorem ug_w101_7045_stage2_10 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 37 14116074 861509501 = (14116074, 861509501) := by decide +kernel
private theorem ug_w101_7045_stage2_11 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 26 11 14116074 861509501 = (14116074, 861509501) := by decide +kernel
private theorem ug_w101_7045_stage2_12 : pluckerChunk 197 63 63 30 260 18 32 cML_ug_w101_7045_stage2 rIL_ug_w101_7045_stage2 1054 11 0 14116074 861509501 = (14116074, 861509501) := by decide +kernel
private theorem ug_w101_7045_stage2 : pluckerUGFast 197 63 63 30 260 18 = (14116074, 861509501) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_stage2 root_ug_w101_7045_stage2 cm_ug_w101_7045_stage2 rl_ug_w101_7045_stage2
  rw [show 63 + 260 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage2_11]
  exact ug_w101_7045_stage2_12
private def cML_other_w101_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_other_w101_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909, 957, 1006]
private theorem cMF_other_w101_7045_stage2 : cFastB 63 63 30 260 63 63 = 1054 := by decide +kernel
private theorem root_other_w101_7045_stage2 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_other_w101_7045_stage2 : buildCMid 63 63 30 260 (nmin (197 + 1) 63) 0 = cML_other_w101_7045_stage2 := by decide +kernel
private theorem rl_other_w101_7045_stage2 : buildRInf 30 1054 200 1 = rIL_other_w101_7045_stage2 := by decide +kernel
private theorem other_w101_7045_stage2_0 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 297 0 0 = (269500, 8848160) := by decide +kernel
private theorem other_w101_7045_stage2_1 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 271 269500 8848160 = (1836000, 64345803) := by decide +kernel
private theorem other_w101_7045_stage2_2 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 245 1836000 64345803 = (5027409, 198582293) := by decide +kernel
private theorem other_w101_7045_stage2_3 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 219 5027409 198582293 = (7796383, 379616770) := by decide +kernel
private theorem other_w101_7045_stage2_4 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 193 7796383 379616770 = (9852853, 567480875) := by decide +kernel
private theorem other_w101_7045_stage2_5 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 167 9852853 567480875 = (11196819, 725124400) := by decide +kernel
private theorem other_w101_7045_stage2_6 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 141 11196819 725124400 = (11831445, 815941327) := by decide +kernel
private theorem other_w101_7045_stage2_7 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 115 11831445 815941327 = (11923148, 831325716) := by decide +kernel
private theorem other_w101_7045_stage2_8 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 89 11923148 831325716 = (11923148, 831325716) := by decide +kernel
private theorem other_w101_7045_stage2_9 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 63 11923148 831325716 = (11923148, 831325716) := by decide +kernel
private theorem other_w101_7045_stage2_10 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 37 11923148 831325716 = (11923148, 831325716) := by decide +kernel
private theorem other_w101_7045_stage2_11 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 26 11 11923148 831325716 = (11923148, 831325716) := by decide +kernel
private theorem other_w101_7045_stage2_12 : pluckerChunk 197 63 63 30 260 30 32 cML_other_w101_7045_stage2 rIL_other_w101_7045_stage2 1054 11 0 11923148 831325716 = (11923148, 831325716) := by decide +kernel
private theorem other_w101_7045_stage2 : pluckerUGFast 197 63 63 30 260 30 = (11923148, 831325716) := by
  apply pluckerUGFast_of_chunk cMF_other_w101_7045_stage2 root_other_w101_7045_stage2 cm_other_w101_7045_stage2 rl_other_w101_7045_stage2
  rw [show 63 + 260 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage2_11]
  exact other_w101_7045_stage2_12
theorem w101_7045_stage2 : skewCheck 876 1000 25000 30 ⟨145,197,63,63,30,18,223⟩ = true :=
  skewCheck_of_vals stats_w101_7045_stage2 rank_w101_7045_stage2 other_w101_7045_stage2 ug_w101_7045_stage2 (by decide +kernel)

private theorem stats_w101_7045_stage3 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem rank_w101_7045_stage3_0 : triRankChunk 138 59 59 28 70 119 0 = 494564 := by decide +kernel
private theorem rank_w101_7045_stage3_1 : triRankChunk 138 59 59 28 70 49 494564 = 4056590 := by decide +kernel
private theorem rank_w101_7045_stage3_2 : triRankChunk 138 59 59 28 49 0 4056590 = 5943739 := by decide +kernel
private theorem rank_w101_7045_stage3 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage3_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w101_7045_stage3_1]
  exact rank_w101_7045_stage3_2
private def cML_ug_w101_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_ug_w101_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900]
private theorem cMF_ug_w101_7045_stage3 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_ug_w101_7045_stage3 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_ug_w101_7045_stage3 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_ug_w101_7045_stage3 := by decide +kernel
private theorem rl_ug_w101_7045_stage3 : buildRInf 15 928 200 1 = rIL_ug_w101_7045_stage3 := by decide +kernel
private theorem ug_w101_7045_stage3_0 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 280 0 0 = (279874, 4990460) := by decide +kernel
private theorem ug_w101_7045_stage3_1 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 254 279874 4990460 = (1912518, 38333841) := by decide +kernel
private theorem ug_w101_7045_stage3_2 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 228 1912518 38333841 = (4985480, 125016217) := by decide +kernel
private theorem ug_w101_7045_stage3_3 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 202 4985480 125016217 = (7576830, 259336879) := by decide +kernel
private theorem ug_w101_7045_stage3_4 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 176 7576830 259336879 = (9540922, 412035555) := by decide +kernel
private theorem ug_w101_7045_stage3_5 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 150 9540922 412035555 = (10877686, 550497671) := by decide +kernel
private theorem ug_w101_7045_stage3_6 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 124 10877686 550497671 = (11587532, 642156433) := by decide +kernel
private theorem ug_w101_7045_stage3_7 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 98 11587532 642156433 = (11757034, 668198282) := by decide +kernel
private theorem ug_w101_7045_stage3_8 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 72 11757034 668198282 = (11758150, 668398255) := by decide +kernel
private theorem ug_w101_7045_stage3_9 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 46 11758150 668398255 = (11758150, 668398255) := by decide +kernel
private theorem ug_w101_7045_stage3_10 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 26 20 11758150 668398255 = (11758150, 668398255) := by decide +kernel
private theorem ug_w101_7045_stage3_11 : pluckerChunk 188 59 59 28 247 15 30 cML_ug_w101_7045_stage3 rIL_ug_w101_7045_stage3 928 20 0 11758150 668398255 = (11758150, 668398255) := by decide +kernel
private theorem ug_w101_7045_stage3 : pluckerUGFast 188 59 59 28 247 15 = (11758150, 668398255) := by
  apply pluckerUGFast_of_chunk cMF_ug_w101_7045_stage3 root_ug_w101_7045_stage3 cm_ug_w101_7045_stage3 rl_ug_w101_7045_stage3
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w101_7045_stage3_10]
  exact ug_w101_7045_stage3_11
private def cML_other_w101_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_other_w101_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852, 898]
private theorem cMF_other_w101_7045_stage3 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem root_other_w101_7045_stage3 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem cm_other_w101_7045_stage3 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_other_w101_7045_stage3 := by decide +kernel
private theorem rl_other_w101_7045_stage3 : buildRInf 28 928 200 1 = rIL_other_w101_7045_stage3 := by decide +kernel
private theorem other_w101_7045_stage3_0 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 280 0 0 = (257397, 7936221) := by decide +kernel
private theorem other_w101_7045_stage3_1 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 254 257397 7936221 = (1746729, 57730569) := by decide +kernel
private theorem other_w101_7045_stage3_2 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 228 1746729 57730569 = (4495306, 173435799) := by decide +kernel
private theorem other_w101_7045_stage3_3 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 202 4495306 173435799 = (6727276, 322632743) := by decide +kernel
private theorem other_w101_7045_stage3_4 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 176 6727276 322632743 = (8331918, 471522783) := by decide +kernel
private theorem other_w101_7045_stage3_5 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 150 8331918 471522783 = (9309232, 587484862) := by decide +kernel
private theorem other_w101_7045_stage3_6 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 124 9309232 587484862 = (9673859, 640030914) := by decide +kernel
private theorem other_w101_7045_stage3_7 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 98 9673859 640030914 = (9692682, 643205970) := by decide +kernel
private theorem other_w101_7045_stage3_8 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 72 9692682 643205970 = (9692682, 643205970) := by decide +kernel
private theorem other_w101_7045_stage3_9 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 46 9692682 643205970 = (9692682, 643205970) := by decide +kernel
private theorem other_w101_7045_stage3_10 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 26 20 9692682 643205970 = (9692682, 643205970) := by decide +kernel
private theorem other_w101_7045_stage3_11 : pluckerChunk 188 59 59 28 247 28 30 cML_other_w101_7045_stage3 rIL_other_w101_7045_stage3 928 20 0 9692682 643205970 = (9692682, 643205970) := by decide +kernel
private theorem other_w101_7045_stage3 : pluckerUGFast 188 59 59 28 247 28 = (9692682, 643205970) := by
  apply pluckerUGFast_of_chunk cMF_other_w101_7045_stage3 root_other_w101_7045_stage3 cm_other_w101_7045_stage3 rl_other_w101_7045_stage3
  rw [show 59 + 247 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_0]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_1]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_2]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_3]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_4]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_5]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_6]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_7]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_8]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_9]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w101_7045_stage3_10]
  exact other_w101_7045_stage3_11
theorem w101_7045_stage3 : skewCheck 876 1000 25000 28 ⟨138,188,59,59,28,15,227⟩ = true :=
  skewCheck_of_vals stats_w101_7045_stage3 rank_w101_7045_stage3 other_w101_7045_stage3 ug_w101_7045_stage3 (by decide +kernel)

theorem w101_7045_window_dimensions : windowCheck win704601 = true :=
  windowCheck_of_rows (W := win704601) (by decide) (by decide) (by decide) w101_7045_row0 w101_7045_row0 w101_7045_row0 w101_7045_row0 w101_7045_row0 w101_7045_row0 w101_7045_row6 w101_7045_row7 w101_7045_row8 w101_7045_row9 w101_7045_row10 w101_7045_row10

#print axioms w101_7045_window_dimensions

end Koala7000.MiddleBanks
