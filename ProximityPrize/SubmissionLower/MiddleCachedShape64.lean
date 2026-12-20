import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats312_101_101_47 : triStatsFast 312 101 101 47 = (693000, 125020280, 45273760) := by decide +kernel

private theorem shapeRank230_312_101_101_47_0 : triRankChunk 230 101 101 47 70 243 0 = 892370 := by decide +kernel
private theorem shapeRank230_312_101_101_47_1 : triRankChunk 230 101 101 47 70 173 892370 = 7217189 := by decide +kernel
private theorem shapeRank230_312_101_101_47_2 : triRankChunk 230 101 101 47 70 103 7217189 = 24370529 := by decide +kernel
private theorem shapeRank230_312_101_101_47_3 : triRankChunk 230 101 101 47 70 33 24370529 = 44917979 := by decide +kernel
private theorem shapeRank230_312_101_101_47_4 : triRankChunk 230 101 101 47 33 0 44917979 = 46266249 := by decide +kernel
theorem shapeRank230_312_101_101_47 : triRankFastB 230 312 101 101 47 = 46266249 := by
  apply triRankFastB_of_chunk
  rw [show 312 + 1 = 70 + 243 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_101_101_47_0]
  rw [show 243 = 70 + 173 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_101_101_47_1]
  rw [show 173 = 70 + 103 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_101_101_47_2]
  rw [show 103 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_101_101_47_3]
  exact shapeRank230_312_101_101_47_4

private def cML_shapeUG312_101_101_47_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1559, 1605, 1650, 1694, 1737, 1779, 1820, 1860, 1899, 1937, 1974, 2010, 2045, 2079, 2112, 2144, 2175, 2205, 2234, 2262, 2289, 2315, 2340, 2364, 2387, 2409, 2430, 2450, 2469, 2487, 2504, 2520, 2535, 2549, 2562, 2574, 2585, 2595, 2604, 2612, 2619, 2625, 2630, 2634, 2637, 2639]
private def rIL_shapeUG312_101_101_47_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589]
private theorem cMF_shapeUG312_101_101_47_6 : cFastB 101 101 47 413 101 101 = 2640 := by decide +kernel
private theorem root_shapeUG312_101_101_47_6 : Nat.sqrt 2640 = 51 := by decide +kernel
private theorem cm_shapeUG312_101_101_47_6 : buildCMid 101 101 47 413 (nmin (312 + 1) 101) 0 = cML_shapeUG312_101_101_47_6 := by decide +kernel
private theorem rl_shapeUG312_101_101_47_6 : buildRInf 6 2640 200 1 = rIL_shapeUG312_101_101_47_6 := by decide +kernel
private theorem shapeUG312_101_101_47_6_0 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 488 0 0 = (509831, 4498381) := by decide +kernel
private theorem shapeUG312_101_101_47_6_1 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 462 509831 4498381 = (3608667, 39727347) := by decide +kernel
private theorem shapeUG312_101_101_47_6_2 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 436 3608667 39727347 = (11346309, 150040821) := by decide +kernel
private theorem shapeUG312_101_101_47_6_3 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 410 11346309 150040821 = (25301573, 392078131) := by decide +kernel
private theorem shapeUG312_101_101_47_6_4 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 384 25301573 392078131 = (41507463, 824190844) := by decide +kernel
private theorem shapeUG312_101_101_47_6_5 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 358 41507463 824190844 = (56454317, 1491051727) := by decide +kernel
private theorem shapeUG312_101_101_47_6_6 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 332 56454317 1491051727 = (69797971, 2393741814) := by decide +kernel
private theorem shapeUG312_101_101_47_6_7 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 306 69797971 2393741814 = (81378886, 3472953591) := by decide +kernel
private theorem shapeUG312_101_101_47_6_8 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 280 81378886 3472953591 = (91175166, 4639503911) := by decide +kernel
private theorem shapeUG312_101_101_47_6_9 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 254 91175166 4639503911 = (99186806, 5800592151) := by decide +kernel
private theorem shapeUG312_101_101_47_6_10 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 228 99186806 5800592151 = (105413806, 6863417031) := by decide +kernel
private theorem shapeUG312_101_101_47_6_11 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 202 105413806 6863417031 = (109856247, 7735194362) := by decide +kernel
private theorem shapeUG312_101_101_47_6_12 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 176 109856247 7735194362 = (112561872, 8334330833) := by decide +kernel
private theorem shapeUG312_101_101_47_6_13 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 150 112561872 8334330833 = (113801422, 8640027656) := by decide +kernel
private theorem shapeUG312_101_101_47_6_14 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 124 113801422 8640027656 = (114084601, 8717181272) := by decide +kernel
private theorem shapeUG312_101_101_47_6_15 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 98 114084601 8717181272 = (114087446, 8718035493) := by decide +kernel
private theorem shapeUG312_101_101_47_6_16 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 72 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
private theorem shapeUG312_101_101_47_6_17 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 46 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
private theorem shapeUG312_101_101_47_6_18 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 26 20 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
private theorem shapeUG312_101_101_47_6_19 : pluckerChunk 312 101 101 47 413 6 51 cML_shapeUG312_101_101_47_6 rIL_shapeUG312_101_101_47_6 2640 20 0 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
theorem shapeUG312_101_101_47_6 : pluckerUGFast 312 101 101 47 413 6 = (114087446, 8718035493) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG312_101_101_47_6 root_shapeUG312_101_101_47_6 cm_shapeUG312_101_101_47_6 rl_shapeUG312_101_101_47_6
  rw [show 101 + 413 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_0]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_1]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_2]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_3]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_4]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_5]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_6]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_7]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_8]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_9]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_10]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_11]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_12]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_13]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_14]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_15]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_16]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_17]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_101_101_47_6_18]
  exact shapeUG312_101_101_47_6_19

end Koala7000.MiddleBanks
