import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats310_102_99_48 : triStatsFast 310 102 99 48 = (699438, 125608151, 46110479) := by decide +kernel

private theorem shapeRank229_310_102_99_48_0 : triRankChunk 229 102 99 48 70 241 0 = 964211 := by decide +kernel
private theorem shapeRank229_310_102_99_48_1 : triRankChunk 229 102 99 48 70 171 964211 = 7556946 := by decide +kernel
private theorem shapeRank229_310_102_99_48_2 : triRankChunk 229 102 99 48 70 101 7556946 = 25215791 := by decide +kernel
private theorem shapeRank229_310_102_99_48_3 : triRankChunk 229 102 99 48 70 31 25215791 = 45382063 := by decide +kernel
private theorem shapeRank229_310_102_99_48_4 : triRankChunk 229 102 99 48 31 0 45382063 = 46508727 := by decide +kernel
theorem shapeRank229_310_102_99_48 : triRankFastB 229 310 102 99 48 = 46508727 := by
  apply triRankFastB_of_chunk
  rw [show 310 + 1 = 70 + 241 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_102_99_48_0]
  rw [show 241 = 70 + 171 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_102_99_48_1]
  rw [show 171 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_102_99_48_2]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_102_99_48_3]
  exact shapeRank229_310_102_99_48_4

private def cML_shapeUG310_102_99_48_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1567, 1614, 1660, 1705, 1749, 1792, 1834, 1875, 1915, 1954, 1992, 2029, 2065, 2100, 2134, 2167, 2199, 2230, 2260, 2289, 2317, 2344, 2370, 2395, 2419, 2442, 2464, 2485, 2505, 2524, 2542, 2559, 2575, 2590, 2604, 2617, 2629, 2640, 2650, 2659, 2667, 2674, 2680, 2685]
private def rIL_shapeUG310_102_99_48_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672]
private theorem cMF_shapeUG310_102_99_48_7 : cFastB 102 99 48 412 99 102 = 2689 := by decide +kernel
private theorem root_shapeUG310_102_99_48_7 : Nat.sqrt 2689 = 51 := by decide +kernel
private theorem cm_shapeUG310_102_99_48_7 : buildCMid 102 99 48 412 (nmin (310 + 1) 99) 0 = cML_shapeUG310_102_99_48_7 := by decide +kernel
private theorem rl_shapeUG310_102_99_48_7 : buildRInf 7 2689 200 1 = rIL_shapeUG310_102_99_48_7 := by decide +kernel
private theorem shapeUG310_102_99_48_7_0 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 488 0 0 = (504644, 4957308) := by decide +kernel
private theorem shapeUG310_102_99_48_7_1 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 462 504644 4957308 = (3570408, 42878067) := by decide +kernel
private theorem shapeUG310_102_99_48_7_2 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 436 3570408 42878067 = (11220729, 159612357) := by decide +kernel
private theorem shapeUG310_102_99_48_7_3 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 410 11220729 159612357 = (25036568, 412665819) := by decide +kernel
private theorem shapeUG310_102_99_48_7_4 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 384 25036568 412665819 = (41318209, 860375731) := by decide +kernel
private theorem shapeUG310_102_99_48_7_5 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 358 41318209 860375731 = (56297847, 1545320277) := by decide +kernel
private theorem shapeUG310_102_99_48_7_6 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 332 56297847 1545320277 = (69633837, 2464363509) := by decide +kernel
private theorem shapeUG310_102_99_48_7_7 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 306 69633837 2464363509 = (81171090, 3554707426) := by decide +kernel
private theorem shapeUG310_102_99_48_7_8 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 280 81171090 3554707426 = (90890579, 4724906547) := by decide +kernel
private theorem shapeUG310_102_99_48_7_9 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 254 90890579 4724906547 = (98792304, 5880437144) := by decide +kernel
private theorem shapeUG310_102_99_48_7_10 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 228 98792304 5880437144 = (104876265, 6926775489) := by decide +kernel
private theorem shapeUG310_102_99_48_7_11 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 202 104876265 6926775489 = (109142872, 7769484774) := by decide +kernel
private theorem shapeUG310_102_99_48_7_12 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 176 109142872 7769484774 = (111660933, 8330259556) := by decide +kernel
private theorem shapeUG310_102_99_48_7_13 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 150 111660933 8330259556 = (112745874, 8599313314) := by decide +kernel
private theorem shapeUG310_102_99_48_7_14 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 124 112745874 8599313314 = (112951339, 8655580473) := by decide +kernel
private theorem shapeUG310_102_99_48_7_15 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 98 112951339 8655580473 = (112951649, 8655674657) := by decide +kernel
private theorem shapeUG310_102_99_48_7_16 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 72 112951649 8655674657 = (112951649, 8655674657) := by decide +kernel
private theorem shapeUG310_102_99_48_7_17 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 46 112951649 8655674657 = (112951649, 8655674657) := by decide +kernel
private theorem shapeUG310_102_99_48_7_18 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 26 20 112951649 8655674657 = (112951649, 8655674657) := by decide +kernel
private theorem shapeUG310_102_99_48_7_19 : pluckerChunk 310 102 99 48 412 7 51 cML_shapeUG310_102_99_48_7 rIL_shapeUG310_102_99_48_7 2689 20 0 112951649 8655674657 = (112951649, 8655674657) := by decide +kernel
theorem shapeUG310_102_99_48_7 : pluckerUGFast 310 102 99 48 412 7 = (112951649, 8655674657) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG310_102_99_48_7 root_shapeUG310_102_99_48_7 cm_shapeUG310_102_99_48_7 rl_shapeUG310_102_99_48_7
  rw [show 102 + 412 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_0]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_1]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_2]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_3]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_4]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_5]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_6]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_7]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_8]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_9]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_10]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_11]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_12]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_13]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_14]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_15]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_16]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_17]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_102_99_48_7_18]
  exact shapeUG310_102_99_48_7_19

end Koala7000.MiddleBanks
