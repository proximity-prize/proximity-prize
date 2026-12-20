import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats368_118_118_59 : triStatsFast 368 118 118 59 = (1116000, 237186300, 85449700) := by decide +kernel

private theorem shapeRank270_368_118_118_59_0 : triRankChunk 270 118 118 59 70 299 0 = 956269 := by decide +kernel
private theorem shapeRank270_368_118_118_59_1 : triRankChunk 270 118 118 59 70 229 956269 = 7969919 := by decide +kernel
private theorem shapeRank270_368_118_118_59_2 : triRankChunk 270 118 118 59 70 159 7969919 = 27773108 := by decide +kernel
private theorem shapeRank270_368_118_118_59_3 : triRankChunk 270 118 118 59 70 89 27773108 = 63909044 := by decide +kernel
private theorem shapeRank270_368_118_118_59_4 : triRankChunk 270 118 118 59 70 19 63909044 = 86651729 := by decide +kernel
private theorem shapeRank270_368_118_118_59_5 : triRankChunk 270 118 118 59 19 0 86651729 = 86992874 := by decide +kernel
theorem shapeRank270_368_118_118_59 : triRankFastB 270 368 118 118 59 = 86992874 := by
  apply triRankFastB_of_chunk
  rw [show 368 + 1 = 70 + 299 by decide, triRankChunk_add, Nat.zero_add, shapeRank270_368_118_118_59_0]
  rw [show 299 = 70 + 229 by decide, triRankChunk_add, Nat.zero_add, shapeRank270_368_118_118_59_1]
  rw [show 229 = 70 + 159 by decide, triRankChunk_add, Nat.zero_add, shapeRank270_368_118_118_59_2]
  rw [show 159 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, shapeRank270_368_118_118_59_3]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, shapeRank270_368_118_118_59_4]
  exact shapeRank270_368_118_118_59_5

private def cML_shapeUG368_118_118_59_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1889, 1947, 2004, 2060, 2115, 2169, 2222, 2274, 2325, 2375, 2424, 2472, 2519, 2565, 2610, 2654, 2697, 2739, 2780, 2820, 2859, 2897, 2934, 2970, 3005, 3039, 3072, 3104, 3135, 3165, 3194, 3222, 3249, 3275, 3300, 3324, 3347, 3369, 3390, 3410, 3429, 3447, 3464, 3480, 3495, 3509, 3522, 3534, 3545, 3555, 3564, 3572, 3579, 3585, 3590, 3594, 3597, 3599]
private def rIL_shapeUG368_118_118_59_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584]
private theorem cMF_shapeUG368_118_118_59_11 : cFastB 118 118 59 486 118 118 = 3600 := by decide +kernel
private theorem root_shapeUG368_118_118_59_11 : Nat.sqrt 3600 = 60 := by decide +kernel
private theorem cm_shapeUG368_118_118_59_11 : buildCMid 118 118 59 486 (nmin (368 + 1) 118) 0 = cML_shapeUG368_118_118_59_11 := by decide +kernel
private theorem rl_shapeUG368_118_118_59_11 : buildRInf 11 3600 200 1 = rIL_shapeUG368_118_118_59_11 := by decide +kernel
private theorem shapeUG368_118_118_59_11_0 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 578 0 0 = (598010, 8265620) := by decide +kernel
private theorem shapeUG368_118_118_59_11_1 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 552 598010 8265620 = (4259070, 68157393) := by decide +kernel
private theorem shapeUG368_118_118_59_11_2 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 526 4259070 68157393 = (13481169, 245482947) := by decide +kernel
private theorem shapeUG368_118_118_59_11_3 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 500 13481169 245482947 = (30343401, 620161215) := by decide +kernel
private theorem shapeUG368_118_118_59_11_4 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 474 30343401 620161215 = (55374136, 1280622704) := by decide +kernel
private theorem shapeUG368_118_118_59_11_5 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 448 55374136 1280622704 = (80628716, 2300813432) := by decide +kernel
private theorem shapeUG368_118_118_59_11_6 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 422 80628716 2300813432 = (103923709, 3721806827) := by decide +kernel
private theorem shapeUG368_118_118_59_11_7 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 396 103923709 3721806827 = (124936888, 5511101285) := by decide +kernel
private theorem shapeUG368_118_118_59_11_8 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 370 124936888 5511101285 = (143529618, 7573628375) := by decide +kernel
private theorem shapeUG368_118_118_59_11_9 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 344 143529618 7573628375 = (159688748, 9785287825) := by decide +kernel
private theorem shapeUG368_118_118_59_11_10 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 318 159688748 9785287825 = (173414278, 12019532435) := by decide +kernel
private theorem shapeUG368_118_118_59_11_11 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 292 173414278 12019532435 = (184706208, 14149815005) := by decide +kernel
private theorem shapeUG368_118_118_59_11_12 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 266 184706208 14149815005 = (193564538, 16049588335) := by decide +kernel
private theorem shapeUG368_118_118_59_11_13 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 240 193564538 16049588335 = (199989418, 17592343319) := by decide +kernel
private theorem shapeUG368_118_118_59_11_14 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 214 199989418 17592343319 = (204045663, 18669491299) := by decide +kernel
private theorem shapeUG368_118_118_59_11_15 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 188 204045663 18669491299 = (206083387, 19262673044) := by decide +kernel
private theorem shapeUG368_118_118_59_11_16 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 162 206083387 19262673044 = (206708947, 19461428926) := by decide +kernel
private theorem shapeUG368_118_118_59_11_17 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 136 206708947 19461428926 = (206744243, 19473602830) := by decide +kernel
private theorem shapeUG368_118_118_59_11_18 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 110 206744243 19473602830 = (206744243, 19473602830) := by decide +kernel
private theorem shapeUG368_118_118_59_11_19 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 84 206744243 19473602830 = (206744243, 19473602830) := by decide +kernel
private theorem shapeUG368_118_118_59_11_20 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 58 206744243 19473602830 = (206744243, 19473602830) := by decide +kernel
private theorem shapeUG368_118_118_59_11_21 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 32 206744243 19473602830 = (206744243, 19473602830) := by decide +kernel
private theorem shapeUG368_118_118_59_11_22 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 26 6 206744243 19473602830 = (206744243, 19473602830) := by decide +kernel
private theorem shapeUG368_118_118_59_11_23 : pluckerChunk 368 118 118 59 486 11 60 cML_shapeUG368_118_118_59_11 rIL_shapeUG368_118_118_59_11 3600 6 0 206744243 19473602830 = (206744243, 19473602830) := by decide +kernel
theorem shapeUG368_118_118_59_11 : pluckerUGFast 368 118 118 59 486 11 = (206744243, 19473602830) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG368_118_118_59_11 root_shapeUG368_118_118_59_11 cm_shapeUG368_118_118_59_11 rl_shapeUG368_118_118_59_11
  rw [show 118 + 486 = 26 + 578 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_0]
  rw [show 578 = 26 + 552 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_1]
  rw [show 552 = 26 + 526 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_2]
  rw [show 526 = 26 + 500 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_3]
  rw [show 500 = 26 + 474 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_4]
  rw [show 474 = 26 + 448 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_5]
  rw [show 448 = 26 + 422 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_6]
  rw [show 422 = 26 + 396 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_7]
  rw [show 396 = 26 + 370 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_8]
  rw [show 370 = 26 + 344 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_9]
  rw [show 344 = 26 + 318 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_10]
  rw [show 318 = 26 + 292 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_11]
  rw [show 292 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_12]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_13]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_14]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_15]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_16]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_17]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_18]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_19]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_20]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_21]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, shapeUG368_118_118_59_11_22]
  exact shapeUG368_118_118_59_11_23

end Koala7000.MiddleBanks
