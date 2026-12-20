import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats355_115_115_54 : triStatsFast 355 115 115 54 = (1017885, 208963095, 75785490) := by decide +kernel

private theorem shapeRank261_355_115_115_54_0 : triRankChunk 261 115 115 54 70 286 0 = 990951 := by decide +kernel
private theorem shapeRank261_355_115_115_54_1 : triRankChunk 261 115 115 54 70 216 990951 = 8023151 := by decide +kernel
private theorem shapeRank261_355_115_115_54_2 : triRankChunk 261 115 115 54 70 146 8023151 = 27600271 := by decide +kernel
private theorem shapeRank261_355_115_115_54_3 : triRankChunk 261 115 115 54 70 76 27600271 = 61653791 := by decide +kernel
private theorem shapeRank261_355_115_115_54_4 : triRankChunk 261 115 115 54 70 6 61653791 = 76771705 := by decide +kernel
private theorem shapeRank261_355_115_115_54_5 : triRankChunk 261 115 115 54 6 0 76771705 = 76786111 := by decide +kernel
theorem shapeRank261_355_115_115_54 : triRankFastB 261 355 115 115 54 = 76786111 := by
  apply triRankFastB_of_chunk
  rw [show 355 + 1 = 70 + 286 by decide, triRankChunk_add, Nat.zero_add, shapeRank261_355_115_115_54_0]
  rw [show 286 = 70 + 216 by decide, triRankChunk_add, Nat.zero_add, shapeRank261_355_115_115_54_1]
  rw [show 216 = 70 + 146 by decide, triRankChunk_add, Nat.zero_add, shapeRank261_355_115_115_54_2]
  rw [show 146 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, shapeRank261_355_115_115_54_3]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, shapeRank261_355_115_115_54_4]
  exact shapeRank261_355_115_115_54_5

private def cML_shapeUG355_115_115_54_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1979, 2032, 2084, 2135, 2185, 2234, 2282, 2329, 2375, 2420, 2464, 2507, 2549, 2590, 2630, 2669, 2707, 2744, 2780, 2815, 2849, 2882, 2914, 2945, 2975, 3004, 3032, 3059, 3085, 3110, 3134, 3157, 3179, 3200, 3220, 3239, 3257, 3274, 3290, 3305, 3319, 3332, 3344, 3355, 3365, 3374, 3382, 3389, 3395, 3400, 3404, 3407, 3409]
private def rIL_shapeUG355_115_115_54_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375]
private theorem cMF_shapeUG355_115_115_54_10 : cFastB 115 115 54 470 115 115 = 3410 := by decide +kernel
private theorem root_shapeUG355_115_115_54_10 : Nat.sqrt 3410 = 58 := by decide +kernel
private theorem cm_shapeUG355_115_115_54_10 : buildCMid 115 115 54 470 (nmin (355 + 1) 115) 0 = cML_shapeUG355_115_115_54_10 := by decide +kernel
private theorem rl_shapeUG355_115_115_54_10 : buildRInf 10 3410 200 1 = rIL_shapeUG355_115_115_54_10 := by decide +kernel
private theorem shapeUG355_115_115_54_10_0 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 559 0 0 = (577262, 7401750) := by decide +kernel
private theorem shapeUG355_115_115_54_10_1 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 533 577262 7401750 = (4106034, 61607427) := by decide +kernel
private theorem shapeUG355_115_115_54_10_2 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 507 4106034 61607427 = (12978849, 223395726) := by decide +kernel
private theorem shapeUG355_115_115_54_10_3 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 481 12978849 223395726 = (29169345, 567161586) := by decide +kernel
private theorem shapeUG355_115_115_54_10_4 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 455 29169345 567161586 = (52472871, 1174498047) := by decide +kernel
private theorem shapeUG355_115_115_54_10_5 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 429 52472871 1174498047 = (75314221, 2111834945) := by decide +kernel
private theorem shapeUG355_115_115_54_10_6 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 403 75314221 2111834945 = (96265389, 3411113090) := by decide +kernel
private theorem shapeUG355_115_115_54_10_7 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 377 96265389 3411113090 = (115030778, 5033384772) := by decide +kernel
private theorem shapeUG355_115_115_54_10_8 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 351 115030778 5033384772 = (131498268, 6882550467) := by decide +kernel
private theorem shapeUG355_115_115_54_10_9 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 325 131498268 6882550467 = (145660598, 8840001222) := by decide +kernel
private theorem shapeUG355_115_115_54_10_10 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 299 145660598 8840001222 = (157517768, 10785868717) := by decide +kernel
private theorem shapeUG355_115_115_54_10_11 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 273 157517768 10785868717 = (167069778, 12600284632) := by decide +kernel
private theorem shapeUG355_115_115_54_10_12 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 247 167069778 12600284632 = (174316628, 14163380647) := by decide +kernel
private theorem shapeUG355_115_115_54_10_13 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 221 174316628 14163380647 = (179266253, 15357311189) := by decide +kernel
private theorem shapeUG355_115_115_54_10_14 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 195 179266253 15357311189 = (182092232, 16110669344) := by decide +kernel
private theorem shapeUG355_115_115_54_10_15 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 169 182092232 16110669344 = (183256603, 16451188497) := by decide +kernel
private theorem shapeUG355_115_115_54_10_16 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 143 183256603 16451188497 = (183453618, 16514064518) := by decide +kernel
private theorem shapeUG355_115_115_54_10_17 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 117 183453618 16514064518 = (183453653, 16514076838) := by decide +kernel
private theorem shapeUG355_115_115_54_10_18 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 91 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem shapeUG355_115_115_54_10_19 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 65 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem shapeUG355_115_115_54_10_20 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 39 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem shapeUG355_115_115_54_10_21 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 26 13 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem shapeUG355_115_115_54_10_22 : pluckerChunk 355 115 115 54 470 10 58 cML_shapeUG355_115_115_54_10 rIL_shapeUG355_115_115_54_10 3410 13 0 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
theorem shapeUG355_115_115_54_10 : pluckerUGFast 355 115 115 54 470 10 = (183453653, 16514076838) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG355_115_115_54_10 root_shapeUG355_115_115_54_10 cm_shapeUG355_115_115_54_10 rl_shapeUG355_115_115_54_10
  rw [show 115 + 470 = 26 + 559 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_0]
  rw [show 559 = 26 + 533 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_1]
  rw [show 533 = 26 + 507 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_2]
  rw [show 507 = 26 + 481 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_3]
  rw [show 481 = 26 + 455 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_4]
  rw [show 455 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_5]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_6]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_7]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_8]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_9]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_10]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_11]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_12]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_13]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_14]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_15]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_16]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_17]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_18]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_19]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_20]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, shapeUG355_115_115_54_10_21]
  exact shapeUG355_115_115_54_10_22

end Koala7000.MiddleBanks
