import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats312_103_103_49 : triStatsFast 312 103 103 49 = (719125, 130068125, 47942075) := by decide +kernel

private theorem shapeRank230_312_103_103_49_0 : triRankChunk 230 103 103 49 70 243 0 = 974791 := by decide +kernel
private theorem shapeRank230_312_103_103_49_1 : triRankChunk 230 103 103 49 70 173 974791 = 7627861 := by decide +kernel
private theorem shapeRank230_312_103_103_49_2 : triRankChunk 230 103 103 49 70 103 7627861 = 25504611 := by decide +kernel
private theorem shapeRank230_312_103_103_49_3 : triRankChunk 230 103 103 49 70 33 25504611 = 46493216 := by decide +kernel
private theorem shapeRank230_312_103_103_49_4 : triRankChunk 230 103 103 49 33 0 46493216 = 47841486 := by decide +kernel
theorem shapeRank230_312_103_103_49 : triRankFastB 230 312 103 103 49 = 47841486 := by
  apply triRankFastB_of_chunk
  rw [show 312 + 1 = 70 + 243 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_103_103_49_0]
  rw [show 243 = 70 + 173 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_103_103_49_1]
  rw [show 173 = 70 + 103 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_103_103_49_2]
  rw [show 103 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, shapeRank230_312_103_103_49_3]
  exact shapeRank230_312_103_103_49_4

private def cML_shapeUG312_103_103_49_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1574, 1622, 1669, 1715, 1760, 1804, 1847, 1889, 1930, 1970, 2009, 2047, 2084, 2120, 2155, 2189, 2222, 2254, 2285, 2315, 2344, 2372, 2399, 2425, 2450, 2474, 2497, 2519, 2540, 2560, 2579, 2597, 2614, 2630, 2645, 2659, 2672, 2684, 2695, 2705, 2714, 2722, 2729, 2735, 2740, 2744, 2747, 2749]
private def rIL_shapeUG312_103_103_49_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701]
private theorem cMF_shapeUG312_103_103_49_8 : cFastB 103 103 49 415 103 103 = 2750 := by decide +kernel
private theorem root_shapeUG312_103_103_49_8 : Nat.sqrt 2750 = 52 := by decide +kernel
private theorem cm_shapeUG312_103_103_49_8 : buildCMid 103 103 49 415 (nmin (312 + 1) 103) 0 = cML_shapeUG312_103_103_49_8 := by decide +kernel
private theorem rl_shapeUG312_103_103_49_8 : buildRInf 8 2750 200 1 = rIL_shapeUG312_103_103_49_8 := by decide +kernel
private theorem shapeUG312_103_103_49_8_0 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 492 0 0 = (506373, 5480649) := by decide +kernel
private theorem shapeUG312_103_103_49_8_1 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 466 506373 5480649 = (3583161, 46613877) := by decide +kernel
private theorem shapeUG312_103_103_49_8_2 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 440 3583161 46613877 = (11262589, 171466537) := by decide +kernel
private theorem shapeUG312_103_103_49_8_3 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 414 11262589 171466537 = (25154582, 439434163) := by decide +kernel
private theorem shapeUG312_103_103_49_8_4 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 388 25154582 439434163 = (41856448, 910343378) := by decide +kernel
private theorem shapeUG312_103_103_49_8_5 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 362 41856448 910343378 = (57213754, 1626245240) := by decide +kernel
private theorem shapeUG312_103_103_49_8_6 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 336 57213754 1626245240 = (70887691, 2581361661) := by decide +kernel
private theorem shapeUG312_103_103_49_8_7 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 310 70887691 2581361661 = (82722890, 3710849433) := by decide +kernel
private theorem shapeUG312_103_103_49_8_8 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 284 82722890 3710849433 = (92699090, 4921304978) := by decide +kernel
private theorem shapeUG312_103_103_49_8_9 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 258 92699090 4921304978 = (100816290, 6116060423) := by decide +kernel
private theorem shapeUG312_103_103_49_8_10 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 232 100816290 6116060423 = (107074490, 7198447768) := by decide +kernel
private theorem shapeUG312_103_103_49_8_11 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 206 107074490 7198447768 = (111473946, 8071853535) := by decide +kernel
private theorem shapeUG312_103_103_49_8_12 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 180 111473946 8071853535 = (114079861, 8655002339) := by decide +kernel
private theorem shapeUG312_103_103_49_8_13 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 154 114079861 8655002339 = (115212265, 8937118351) := by decide +kernel
private theorem shapeUG312_103_103_49_8_14 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 128 115212265 8937118351 = (115433590, 8998007328) := by decide +kernel
private theorem shapeUG312_103_103_49_8_15 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 102 115433590 8998007328 = (115434095, 8998161232) := by decide +kernel
private theorem shapeUG312_103_103_49_8_16 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 76 115434095 8998161232 = (115434095, 8998161232) := by decide +kernel
private theorem shapeUG312_103_103_49_8_17 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 50 115434095 8998161232 = (115434095, 8998161232) := by decide +kernel
private theorem shapeUG312_103_103_49_8_18 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 26 24 115434095 8998161232 = (115434095, 8998161232) := by decide +kernel
private theorem shapeUG312_103_103_49_8_19 : pluckerChunk 312 103 103 49 415 8 52 cML_shapeUG312_103_103_49_8 rIL_shapeUG312_103_103_49_8 2750 24 0 115434095 8998161232 = (115434095, 8998161232) := by decide +kernel
theorem shapeUG312_103_103_49_8 : pluckerUGFast 312 103 103 49 415 8 = (115434095, 8998161232) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG312_103_103_49_8 root_shapeUG312_103_103_49_8 cm_shapeUG312_103_103_49_8 rl_shapeUG312_103_103_49_8
  rw [show 103 + 415 = 26 + 492 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_0]
  rw [show 492 = 26 + 466 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_1]
  rw [show 466 = 26 + 440 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_2]
  rw [show 440 = 26 + 414 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_3]
  rw [show 414 = 26 + 388 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_4]
  rw [show 388 = 26 + 362 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_5]
  rw [show 362 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_6]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_7]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_8]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_9]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_10]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_11]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_12]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_13]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_14]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_15]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_16]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_17]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, shapeUG312_103_103_49_8_18]
  exact shapeUG312_103_103_49_8_19

end Koala7000.MiddleBanks
