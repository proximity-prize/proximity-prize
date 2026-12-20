import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats339_109_109_52 : triStatsFast 339 109 109 52 = (877627, 171882710, 61986627) := by decide +kernel

private theorem shapeRank249_339_109_109_52_0 : triRankChunk 249 109 109 52 70 270 0 = 906035 := by decide +kernel
private theorem shapeRank249_339_109_109_52_1 : triRankChunk 249 109 109 52 70 200 906035 = 7507875 := by decide +kernel
private theorem shapeRank249_339_109_109_52_2 : triRankChunk 249 109 109 52 70 130 7507875 = 25888880 := by decide +kernel
private theorem shapeRank249_339_109_109_52_3 : triRankChunk 249 109 109 52 70 60 25888880 = 55448165 := by decide +kernel
private theorem shapeRank249_339_109_109_52_4 : triRankChunk 249 109 109 52 60 0 55448165 = 63174963 := by decide +kernel
theorem shapeRank249_339_109_109_52 : triRankFastB 249 339 109 109 52 = 63174963 := by
  apply triRankFastB_of_chunk
  rw [show 339 + 1 = 70 + 270 by decide, triRankChunk_add, Nat.zero_add, shapeRank249_339_109_109_52_0]
  rw [show 270 = 70 + 200 by decide, triRankChunk_add, Nat.zero_add, shapeRank249_339_109_109_52_1]
  rw [show 200 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, shapeRank249_339_109_109_52_2]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, shapeRank249_339_109_109_52_3]
  exact shapeRank249_339_109_109_52_4

private def cML_shapeUG339_109_109_52_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1696, 1748, 1799, 1849, 1898, 1946, 1993, 2039, 2084, 2128, 2171, 2213, 2254, 2294, 2333, 2371, 2408, 2444, 2479, 2513, 2546, 2578, 2609, 2639, 2668, 2696, 2723, 2749, 2774, 2798, 2821, 2843, 2864, 2884, 2903, 2921, 2938, 2954, 2969, 2983, 2996, 3008, 3019, 3029, 3038, 3046, 3053, 3059, 3064, 3068, 3071, 3073]
private def rIL_shapeUG339_109_109_52_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027]
private theorem cMF_shapeUG339_109_109_52_10 : cFastB 109 109 52 448 109 109 = 3074 := by decide +kernel
private theorem root_shapeUG339_109_109_52_10 : Nat.sqrt 3074 = 55 := by decide +kernel
private theorem cm_shapeUG339_109_109_52_10 : buildCMid 109 109 52 448 (nmin (339 + 1) 109) 0 = cML_shapeUG339_109_109_52_10 := by decide +kernel
private theorem rl_shapeUG339_109_109_52_10 : buildRInf 10 3074 200 1 = rIL_shapeUG339_109_109_52_10 := by decide +kernel
private theorem shapeUG339_109_109_52_10_0 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 531 0 0 = (549598, 7047270) := by decide +kernel
private theorem shapeUG339_109_109_52_10_1 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 505 549598 7047270 = (3901986, 58552899) := by decide +kernel
private theorem shapeUG339_109_109_52_10_2 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 479 3901986 58552899 = (12309089, 211920990) := by decide +kernel
private theorem shapeUG339_109_109_52_10_3 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 453 12309089 211920990 = (27603937, 536953282) := by decide +kernel
private theorem shapeUG339_109_109_52_10_4 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 427 27603937 536953282 = (48038195, 1107059126) := by decide +kernel
private theorem shapeUG339_109_109_52_10_5 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 401 48038195 1107059126 = (67239331, 1976727594) := by decide +kernel
private theorem shapeUG339_109_109_52_10_6 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 375 67239331 1976727594 = (84618156, 3154734696) := by decide +kernel
private theorem shapeUG339_109_109_52_10_7 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 349 84618156 3154734696 = (99964924, 4582961333) := by decide +kernel
private theorem shapeUG339_109_109_52_10_8 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 323 99964924 4582961333 = (113233998, 6161881910) := by decide +kernel
private theorem shapeUG339_109_109_52_10_9 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 297 113233998 6161881910 = (124425048, 7783489859) := by decide +kernel
private theorem shapeUG339_109_109_52_10_10 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 271 124425048 7783489859 = (133538074, 9339727932) := by decide +kernel
private theorem shapeUG339_109_109_52_10_11 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 245 133538074 9339727932 = (140573076, 10722538881) := by decide +kernel
private theorem shapeUG339_109_109_52_10_12 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 219 140573076 10722538881 = (145530464, 11823962162) := by decide +kernel
private theorem shapeUG339_109_109_52_10_13 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 193 145530464 11823962162 = (148487847, 12556027977) := by decide +kernel
private theorem shapeUG339_109_109_52_10_14 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 167 148487847 12556027977 = (149804578, 12915607957) := by decide +kernel
private theorem shapeUG339_109_109_52_10_15 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 141 149804578 12915607957 = (150087029, 13000205127) := by decide +kernel
private theorem shapeUG339_109_109_52_10_16 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 115 150087029 13000205127 = (150088850, 13000803435) := by decide +kernel
private theorem shapeUG339_109_109_52_10_17 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 89 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem shapeUG339_109_109_52_10_18 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 63 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem shapeUG339_109_109_52_10_19 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 37 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem shapeUG339_109_109_52_10_20 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 26 11 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
private theorem shapeUG339_109_109_52_10_21 : pluckerChunk 339 109 109 52 448 10 55 cML_shapeUG339_109_109_52_10 rIL_shapeUG339_109_109_52_10 3074 11 0 150088850 13000803435 = (150088850, 13000803435) := by decide +kernel
theorem shapeUG339_109_109_52_10 : pluckerUGFast 339 109 109 52 448 10 = (150088850, 13000803435) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG339_109_109_52_10 root_shapeUG339_109_109_52_10 cm_shapeUG339_109_109_52_10 rl_shapeUG339_109_109_52_10
  rw [show 109 + 448 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_0]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_1]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_2]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_3]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_4]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_5]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_6]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_7]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_8]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_9]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_10]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_11]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_12]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_13]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_14]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_15]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_16]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_17]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_18]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_19]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, shapeUG339_109_109_52_10_20]
  exact shapeUG339_109_109_52_10_21

end Koala7000.MiddleBanks
