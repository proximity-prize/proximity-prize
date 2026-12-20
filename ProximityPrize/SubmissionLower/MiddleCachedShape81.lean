import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats426_138_138_64 : triStatsFast 426 138 138 64 = (1745250, 429949000, 155887420) := by decide +kernel

private theorem shapeRank313_426_138_138_64_0 : triRankChunk 313 138 138 64 70 357 0 = 1186534 := by decide +kernel
private theorem shapeRank313_426_138_138_64_1 : triRankChunk 313 138 138 64 70 287 1186534 = 9406673 := by decide +kernel
private theorem shapeRank313_426_138_138_64_2 : triRankChunk 313 138 138 64 70 217 9406673 = 32587954 := by decide +kernel
private theorem shapeRank313_426_138_138_64_3 : triRankChunk 313 138 138 64 70 147 32587954 = 77511889 := by decide +kernel
private theorem shapeRank313_426_138_138_64_4 : triRankChunk 313 138 138 64 70 77 77511889 = 137497633 := by decide +kernel
private theorem shapeRank313_426_138_138_64_5 : triRankChunk 313 138 138 64 70 7 137497633 = 157627725 := by decide +kernel
private theorem shapeRank313_426_138_138_64_6 : triRankChunk 313 138 138 64 7 0 157627725 = 157653639 := by decide +kernel
theorem shapeRank313_426_138_138_64 : triRankFastB 313 426 138 138 64 = 157653639 := by
  apply triRankFastB_of_chunk
  rw [show 426 + 1 = 70 + 357 by decide, triRankChunk_add, Nat.zero_add, shapeRank313_426_138_138_64_0]
  rw [show 357 = 70 + 287 by decide, triRankChunk_add, Nat.zero_add, shapeRank313_426_138_138_64_1]
  rw [show 287 = 70 + 217 by decide, triRankChunk_add, Nat.zero_add, shapeRank313_426_138_138_64_2]
  rw [show 217 = 70 + 147 by decide, triRankChunk_add, Nat.zero_add, shapeRank313_426_138_138_64_3]
  rw [show 147 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, shapeRank313_426_138_138_64_4]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, shapeRank313_426_138_138_64_5]
  exact shapeRank313_426_138_138_64_6

private def cML_shapeUG426_138_138_64_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2730, 2795, 2859, 2922, 2984, 3045, 3105, 3164, 3222, 3279, 3335, 3390, 3444, 3497, 3549, 3600, 3650, 3699, 3747, 3794, 3840, 3885, 3929, 3972, 4014, 4055, 4095, 4134, 4172, 4209, 4245, 4280, 4314, 4347, 4379, 4410, 4440, 4469, 4497, 4524, 4550, 4575, 4599, 4622, 4644, 4665, 4685, 4704, 4722, 4739, 4755, 4770, 4784, 4797, 4809, 4820, 4830, 4839, 4847, 4854, 4860, 4865, 4869, 4872, 4874]
private def rIL_shapeUG426_138_138_64_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522, 2575, 2628, 2682, 2736, 2791, 2846, 2902, 2958, 3015, 3072, 3130, 3188, 3247, 3306, 3366, 3426, 3487, 3548, 3610, 3672, 3735, 3798, 3862, 3926, 3991, 4056, 4122, 4188, 4255, 4322, 4390, 4458, 4527, 4596, 4666, 4736, 4807]
private theorem cMF_shapeUG426_138_138_64_12 : cFastB 138 138 64 564 138 138 = 4875 := by decide +kernel
private theorem root_shapeUG426_138_138_64_12 : Nat.sqrt 4875 = 69 := by decide +kernel
private theorem cm_shapeUG426_138_138_64_12 : buildCMid 138 138 64 564 (nmin (426 + 1) 138) 0 = cML_shapeUG426_138_138_64_12 := by decide +kernel
private theorem rl_shapeUG426_138_138_64_12 : buildRInf 12 4875 200 1 = rIL_shapeUG426_138_138_64_12 := by decide +kernel
private theorem shapeUG426_138_138_64_12_0 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 676 0 0 = (696563, 10323571) := by decide +kernel
private theorem shapeUG426_138_138_64_12_1 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 650 696563 10323571 = (4985991, 84752061) := by decide +kernel
private theorem shapeUG426_138_138_64_12_2 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 624 4985991 84752061 = (15867189, 304614903) := by decide +kernel
private theorem shapeUG426_138_138_64_12_3 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 598 15867189 304614903 = (35920167, 769275231) := by decide +kernel
private theorem shapeUG426_138_138_64_12_4 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 572 35920167 769275231 = (67306041, 1592058995) := by decide +kernel
private theorem shapeUG426_138_138_64_12_5 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 546 67306041 1592058995 = (108027881, 2890253614) := by decide +kernel
private theorem shapeUG426_138_138_64_12_6 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 520 108027881 2890253614 = (147439711, 4755781630) := by decide +kernel
private theorem shapeUG426_138_138_64_12_7 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 494 147439711 4755781630 = (184237815, 7244255018) := by decide +kernel
private theorem shapeUG426_138_138_64_12_8 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 468 184237815 7244255018 = (218014613, 10325049221) := by decide +kernel
private theorem shapeUG426_138_138_64_12_9 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 442 218014613 10325049221 = (248545862, 13888296522) := by decide +kernel
private theorem shapeUG426_138_138_64_12_10 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 416 248545862 13888296522 = (275781941, 17773651957) := by decide +kernel
private theorem shapeUG426_138_138_64_12_11 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 390 275781941 17773651957 = (299722520, 21809811500) := by decide +kernel
private theorem shapeUG426_138_138_64_12_12 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 364 299722520 21809811500 = (320367599, 25825409151) := by decide +kernel
private theorem shapeUG426_138_138_64_12_13 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 338 320367599 25825409151 = (337717178, 29649078910) := by decide +kernel
private theorem shapeUG426_138_138_64_12_14 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 312 337717178 29649078910 = (351771257, 33109454777) := by decide +kernel
private theorem shapeUG426_138_138_64_12_15 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 286 351771257 33109454777 = (362529837, 36035171038) := by decide +kernel
private theorem shapeUG426_138_138_64_12_16 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 260 362529837 36035171038 = (370028951, 38266038287) := by decide +kernel
private theorem shapeUG426_138_138_64_12_17 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 234 370028951 38266038287 = (374568525, 39732417143) := by decide +kernel
private theorem shapeUG426_138_138_64_12_18 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 208 374568525 39732417143 = (376728072, 40486557888) := by decide +kernel
private theorem shapeUG426_138_138_64_12_19 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 182 376728072 40486557888 = (377316088, 40708278090) := by decide +kernel
private theorem shapeUG426_138_138_64_12_20 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 156 377316088 40708278090 = (377335901, 40716321116) := by decide +kernel
private theorem shapeUG426_138_138_64_12_21 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 130 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem shapeUG426_138_138_64_12_22 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 104 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem shapeUG426_138_138_64_12_23 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 78 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem shapeUG426_138_138_64_12_24 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 52 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem shapeUG426_138_138_64_12_25 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 26 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem shapeUG426_138_138_64_12_26 : pluckerChunk 426 138 138 64 564 12 69 cML_shapeUG426_138_138_64_12 rIL_shapeUG426_138_138_64_12 4875 26 0 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
theorem shapeUG426_138_138_64_12 : pluckerUGFast 426 138 138 64 564 12 = (377335901, 40716321116) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG426_138_138_64_12 root_shapeUG426_138_138_64_12 cm_shapeUG426_138_138_64_12 rl_shapeUG426_138_138_64_12
  rw [show 138 + 564 = 26 + 676 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_0]
  rw [show 676 = 26 + 650 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_1]
  rw [show 650 = 26 + 624 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_2]
  rw [show 624 = 26 + 598 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_3]
  rw [show 598 = 26 + 572 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_4]
  rw [show 572 = 26 + 546 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_5]
  rw [show 546 = 26 + 520 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_6]
  rw [show 520 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_7]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_8]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_9]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_10]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_11]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_12]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_13]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_14]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_15]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_16]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_17]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_18]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_19]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_20]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_21]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_22]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_23]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_24]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG426_138_138_64_12_25]
  exact shapeUG426_138_138_64_12_26

end Koala7000.MiddleBanks
