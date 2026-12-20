import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats314_103_103_49 : triStatsFast 314 103 103 49 = (724625, 131792375, 48318425) := by decide +kernel

private theorem shapeRank231_314_103_103_49_0 : triRankChunk 231 103 103 49 70 245 0 = 935669 := by decide +kernel
private theorem shapeRank231_314_103_103_49_1 : triRankChunk 231 103 103 49 70 175 935669 = 7465563 := by decide +kernel
private theorem shapeRank231_314_103_103_49_2 : triRankChunk 231 103 103 49 70 105 7465563 = 25155949 := by decide +kernel
private theorem shapeRank231_314_103_103_49_3 : triRankChunk 231 103 103 49 70 35 25155949 = 46738964 := by decide +kernel
private theorem shapeRank231_314_103_103_49_4 : triRankChunk 231 103 103 49 35 0 46738964 = 48335699 := by decide +kernel
theorem shapeRank231_314_103_103_49 : triRankFastB 231 314 103 103 49 = 48335699 := by
  apply triRankFastB_of_chunk
  rw [show 314 + 1 = 70 + 245 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_314_103_103_49_0]
  rw [show 245 = 70 + 175 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_314_103_103_49_1]
  rw [show 175 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_314_103_103_49_2]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_314_103_103_49_3]
  exact shapeRank231_314_103_103_49_4

private def cML_shapeUG314_103_103_49_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1574, 1622, 1669, 1715, 1760, 1804, 1847, 1889, 1930, 1970, 2009, 2047, 2084, 2120, 2155, 2189, 2222, 2254, 2285, 2315, 2344, 2372, 2399, 2425, 2450, 2474, 2497, 2519, 2540, 2560, 2579, 2597, 2614, 2630, 2645, 2659, 2672, 2684, 2695, 2705, 2714, 2722, 2729, 2735, 2740, 2744, 2747, 2749]
private def rIL_shapeUG314_103_103_49_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701]
private theorem cMF_shapeUG314_103_103_49_8 : cFastB 103 103 49 417 103 103 = 2750 := by decide +kernel
private theorem root_shapeUG314_103_103_49_8 : Nat.sqrt 2750 = 52 := by decide +kernel
private theorem cm_shapeUG314_103_103_49_8 : buildCMid 103 103 49 417 (nmin (314 + 1) 103) 0 = cML_shapeUG314_103_103_49_8 := by decide +kernel
private theorem rl_shapeUG314_103_103_49_8 : buildRInf 8 2750 200 1 = rIL_shapeUG314_103_103_49_8 := by decide +kernel
private theorem shapeUG314_103_103_49_8_0 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 494 0 0 = (509831, 5518043) := by decide +kernel
private theorem shapeUG314_103_103_49_8_1 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 468 509831 5518043 = (3608667, 46944681) := by decide +kernel
private theorem shapeUG314_103_103_49_8_2 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 442 3608667 46944681 = (11346309, 172733439) := by decide +kernel
private theorem shapeUG314_103_103_49_8_3 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 416 11346309 172733439 = (25350232, 442818849) := by decide +kernel
private theorem shapeUG314_103_103_49_8_4 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 390 25350232 442818849 = (42195098, 917718832) := by decide +kernel
private theorem shapeUG314_103_103_49_8_5 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 364 42195098 917718832 = (57695404, 1640300582) := by decide +kernel
private theorem shapeUG314_103_103_49_8_6 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 338 57695404 1640300582 = (71512341, 2605463629) := by decide +kernel
private theorem shapeUG314_103_103_49_8_7 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 312 71512341 2605463629 = (83490540, 3748675503) := by decide +kernel
private theorem shapeUG314_103_103_49_8_8 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 286 83490540 3748675503 = (93609740, 4976573148) := by decide +kernel
private theorem shapeUG314_103_103_49_8_9 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 260 93609740 4976573148 = (101869940, 6192488693) := by decide +kernel
private theorem shapeUG314_103_103_49_8_10 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 234 101869940 6192488693 = (108271140, 7299754138) := by decide +kernel
private theorem shapeUG314_103_103_49_8_11 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 208 108271140 7299754138 = (112813421, 8201718736) := by decide +kernel
private theorem shapeUG314_103_103_49_8_12 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 182 112813421 8201718736 = (115549426, 8814153235) := by decide +kernel
private theorem shapeUG314_103_103_49_8_13 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 156 115549426 8814153235 = (116778121, 9120287799) := by decide +kernel
private theorem shapeUG314_103_103_49_8_14 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 130 116778121 9120287799 = (117044361, 9193547061) := by decide +kernel
private theorem shapeUG314_103_103_49_8_15 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 104 117044361 9193547061 = (117046145, 9194088777) := by decide +kernel
private theorem shapeUG314_103_103_49_8_16 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 78 117046145 9194088777 = (117046145, 9194088777) := by decide +kernel
private theorem shapeUG314_103_103_49_8_17 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 52 117046145 9194088777 = (117046145, 9194088777) := by decide +kernel
private theorem shapeUG314_103_103_49_8_18 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 26 117046145 9194088777 = (117046145, 9194088777) := by decide +kernel
private theorem shapeUG314_103_103_49_8_19 : pluckerChunk 314 103 103 49 417 8 52 cML_shapeUG314_103_103_49_8 rIL_shapeUG314_103_103_49_8 2750 26 0 117046145 9194088777 = (117046145, 9194088777) := by decide +kernel
theorem shapeUG314_103_103_49_8 : pluckerUGFast 314 103 103 49 417 8 = (117046145, 9194088777) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG314_103_103_49_8 root_shapeUG314_103_103_49_8 cm_shapeUG314_103_103_49_8 rl_shapeUG314_103_103_49_8
  rw [show 103 + 417 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_0]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_1]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_2]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_3]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_4]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_5]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_6]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_7]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_8]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_9]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_10]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_11]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_12]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_13]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_14]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_15]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_16]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_17]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG314_103_103_49_8_18]
  exact shapeUG314_103_103_49_8_19

end Koala7000.MiddleBanks
