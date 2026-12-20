import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats321_103_102_49 : triStatsFast 321 103 102 49 = (743656, 137867447, 49613093) := by decide +kernel

private theorem shapeRank236_321_103_102_49_0 : triRankChunk 236 103 102 49 70 252 0 = 859353 := by decide +kernel
private theorem shapeRank236_321_103_102_49_1 : triRankChunk 236 103 102 49 70 182 859353 = 7143663 := by decide +kernel
private theorem shapeRank236_321_103_102_49_2 : triRankChunk 236 103 102 49 70 112 7143663 = 24456248 := by decide +kernel
private theorem shapeRank236_321_103_102_49_3 : triRankChunk 236 103 102 49 70 42 24456248 = 48116131 := by decide +kernel
private theorem shapeRank236_321_103_102_49_4 : triRankChunk 236 103 102 49 42 0 48116131 = 50834462 := by decide +kernel
theorem shapeRank236_321_103_102_49 : triRankFastB 236 321 103 102 49 = 50834462 := by
  apply triRankFastB_of_chunk
  rw [show 321 + 1 = 70 + 252 by decide, triRankChunk_add, Nat.zero_add, shapeRank236_321_103_102_49_0]
  rw [show 252 = 70 + 182 by decide, triRankChunk_add, Nat.zero_add, shapeRank236_321_103_102_49_1]
  rw [show 182 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, shapeRank236_321_103_102_49_2]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, shapeRank236_321_103_102_49_3]
  exact shapeRank236_321_103_102_49_4

private def cML_shapeUG321_103_102_49_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1574, 1622, 1669, 1715, 1760, 1804, 1847, 1889, 1930, 1970, 2009, 2047, 2084, 2120, 2155, 2189, 2222, 2254, 2285, 2315, 2344, 2372, 2399, 2425, 2450, 2474, 2497, 2519, 2540, 2560, 2579, 2597, 2614, 2630, 2645, 2659, 2672, 2684, 2695, 2705, 2714, 2722, 2729, 2735, 2740, 2744, 2747]
private def rIL_shapeUG321_103_102_49_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725]
private theorem cMF_shapeUG321_103_102_49_7 : cFastB 103 102 49 424 102 103 = 2749 := by decide +kernel
private theorem root_shapeUG321_103_102_49_7 : Nat.sqrt 2749 = 52 := by decide +kernel
private theorem cm_shapeUG321_103_102_49_7 : buildCMid 103 102 49 424 (nmin (321 + 1) 102) 0 = cML_shapeUG321_103_102_49_7 := by decide +kernel
private theorem rl_shapeUG321_103_102_49_7 : buildRInf 7 2749 200 1 = rIL_shapeUG321_103_102_49_7 := by decide +kernel
private theorem shapeUG321_103_102_49_7_0 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 501 0 0 = (523663, 5143956) := by decide +kernel
private theorem shapeUG321_103_102_49_7_1 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 475 523663 5143956 = (3710691, 44557206) := by decide +kernel
private theorem shapeUG321_103_102_49_7_2 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 449 3710691 44557206 = (11681189, 166119858) := by decide +kernel
private theorem shapeUG321_103_102_49_7_3 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 423 11681189 166119858 = (26132626, 430221293) := by decide +kernel
private theorem shapeUG321_103_102_49_7_4 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 397 26132626 430221293 = (43563924, 899456129) := by decide +kernel
private theorem shapeUG321_103_102_49_7_5 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 371 43563924 899456129 = (59690066, 1621963816) := by decide +kernel
private theorem shapeUG321_103_102_49_7_6 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 345 59690066 1621963816 = (74155534, 2601604624) := by decide +kernel
private theorem shapeUG321_103_102_49_7_7 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 319 74155534 2601604624 = (86789260, 3779210269) := by decide +kernel
private theorem shapeUG321_103_102_49_7_8 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 293 86789260 3779210269 = (97564687, 5062739594) := by decide +kernel
private theorem shapeUG321_103_102_49_7_9 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 267 97564687 5062739594 = (106481790, 6355563243) := by decide +kernel
private theorem shapeUG321_103_102_49_7_10 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 241 106481790 6355563243 = (113540569, 7561048368) := by decide +kernel
private theorem shapeUG321_103_102_49_7_11 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 215 113540569 7561048368 = (118741024, 8582562121) := by decide +kernel
private theorem shapeUG321_103_102_49_7_12 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 189 118741024 8582562121 = (122100831, 9327637626) := by decide +kernel
private theorem shapeUG321_103_102_49_7_13 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 163 122100831 9327637626 = (123821836, 9752579336) := by decide +kernel
private theorem shapeUG321_103_102_49_7_14 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 137 123821836 9752579336 = (124360686, 9899511753) := by decide +kernel
private theorem shapeUG321_103_102_49_7_15 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 111 124360686 9899511753 = (124392210, 9908929073) := by decide +kernel
private theorem shapeUG321_103_102_49_7_16 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 85 124392210 9908929073 = (124392210, 9908929073) := by decide +kernel
private theorem shapeUG321_103_102_49_7_17 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 59 124392210 9908929073 = (124392210, 9908929073) := by decide +kernel
private theorem shapeUG321_103_102_49_7_18 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 33 124392210 9908929073 = (124392210, 9908929073) := by decide +kernel
private theorem shapeUG321_103_102_49_7_19 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 26 7 124392210 9908929073 = (124392210, 9908929073) := by decide +kernel
private theorem shapeUG321_103_102_49_7_20 : pluckerChunk 321 103 102 49 424 7 52 cML_shapeUG321_103_102_49_7 rIL_shapeUG321_103_102_49_7 2749 7 0 124392210 9908929073 = (124392210, 9908929073) := by decide +kernel
theorem shapeUG321_103_102_49_7 : pluckerUGFast 321 103 102 49 424 7 = (124392210, 9908929073) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG321_103_102_49_7 root_shapeUG321_103_102_49_7 cm_shapeUG321_103_102_49_7 rl_shapeUG321_103_102_49_7
  rw [show 103 + 424 = 26 + 501 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_0]
  rw [show 501 = 26 + 475 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_1]
  rw [show 475 = 26 + 449 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_2]
  rw [show 449 = 26 + 423 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_3]
  rw [show 423 = 26 + 397 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_4]
  rw [show 397 = 26 + 371 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_5]
  rw [show 371 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_6]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_7]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_8]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_9]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_10]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_11]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_12]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_13]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_14]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_15]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_16]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_17]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_18]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, shapeUG321_103_102_49_7_19]
  exact shapeUG321_103_102_49_7_20

end Koala7000.MiddleBanks
