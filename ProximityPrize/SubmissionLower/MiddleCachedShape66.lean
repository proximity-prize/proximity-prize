import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats313_103_103_48 : triStatsFast 313 103 103 48 = (720300, 130641840, 47971980) := by decide +kernel

private theorem shapeRank231_313_103_103_48_0 : triRankChunk 231 103 103 48 70 244 0 = 972720 := by decide +kernel
private theorem shapeRank231_313_103_103_48_1 : triRankChunk 231 103 103 48 70 174 972720 = 7610558 := by decide +kernel
private theorem shapeRank231_313_103_103_48_2 : triRankChunk 231 103 103 48 70 104 7610558 = 25448458 := by decide +kernel
private theorem shapeRank231_313_103_103_48_3 : triRankChunk 231 103 103 48 70 34 25448458 = 46757893 := by decide +kernel
private theorem shapeRank231_313_103_103_48_4 : triRankChunk 231 103 103 48 34 0 46757893 = 48230518 := by decide +kernel
theorem shapeRank231_313_103_103_48 : triRankFastB 231 313 103 103 48 = 48230518 := by
  apply triRankFastB_of_chunk
  rw [show 313 + 1 = 70 + 244 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_313_103_103_48_0]
  rw [show 244 = 70 + 174 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_313_103_103_48_1]
  rw [show 174 = 70 + 104 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_313_103_103_48_2]
  rw [show 104 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, shapeRank231_313_103_103_48_3]
  exact shapeRank231_313_103_103_48_4

private def cML_shapeUG313_103_103_48_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1616, 1663, 1709, 1754, 1798, 1841, 1883, 1924, 1964, 2003, 2041, 2078, 2114, 2149, 2183, 2216, 2248, 2279, 2309, 2338, 2366, 2393, 2419, 2444, 2468, 2491, 2513, 2534, 2554, 2573, 2591, 2608, 2624, 2639, 2653, 2666, 2678, 2689, 2699, 2708, 2716, 2723, 2729, 2734, 2738, 2741, 2743]
private def rIL_shapeUG313_103_103_48_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701]
private theorem cMF_shapeUG313_103_103_48_8 : cFastB 103 103 48 416 103 103 = 2744 := by decide +kernel
private theorem root_shapeUG313_103_103_48_8 : Nat.sqrt 2744 = 52 := by decide +kernel
private theorem cm_shapeUG313_103_103_48_8 : buildCMid 103 103 48 416 (nmin (313 + 1) 103) 0 = cML_shapeUG313_103_103_48_8 := by decide +kernel
private theorem rl_shapeUG313_103_103_48_8 : buildRInf 8 2744 200 1 = rIL_shapeUG313_103_103_48_8 := by decide +kernel
private theorem shapeUG313_103_103_48_8_0 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 493 0 0 = (508102, 5499346) := by decide +kernel
private theorem shapeUG313_103_103_48_8_1 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 467 508102 5499346 = (3595914, 46779279) := by decide +kernel
private theorem shapeUG313_103_103_48_8_2 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 441 3595914 46779279 = (11304449, 172099988) := by decide +kernel
private theorem shapeUG313_103_103_48_8_3 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 415 11304449 172099988 = (25246877, 441122296) := by decide +kernel
private theorem shapeUG313_103_103_48_8_4 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 389 25246877 441122296 = (41979334, 913955091) := by decide +kernel
private theorem shapeUG313_103_103_48_8_5 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 363 41979334 913955091 = (57369285, 1632596025) := by decide +kernel
private theorem shapeUG313_103_103_48_8_6 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 337 57369285 1632596025 = (71079696, 2591331390) := by decide +kernel
private theorem shapeUG313_103_103_48_8_7 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 311 71079696 2591331390 = (82955273, 3725644152) := by decide +kernel
private theorem shapeUG313_103_103_48_8_8 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 285 82955273 3725644152 = (92975907, 4942335498) := by decide +kernel
private theorem shapeUG313_103_103_48_8_9 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 259 92975907 4942335498 = (101141597, 6144948468) := by decide +kernel
private theorem shapeUG313_103_103_48_8_10 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 233 101141597 6144948468 = (107452343, 7237025974) := by decide +kernel
private theorem shapeUG313_103_103_48_8_11 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 207 107452343 7237025974 = (111908295, 8122142877) := by decide +kernel
private theorem shapeUG313_103_103_48_8_12 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 181 111908295 8122142877 = (114568173, 8717711971) := by decide +kernel
private theorem shapeUG313_103_103_48_8_13 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 155 114568173 8717711971 = (115741527, 9010179491) := by decide +kernel
private theorem shapeUG313_103_103_48_8_14 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 129 115741527 9010179491 = (115982001, 9076372141) := by decide +kernel
private theorem shapeUG313_103_103_48_8_15 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 103 115982001 9076372141 = (115982957, 9076663081) := by decide +kernel
private theorem shapeUG313_103_103_48_8_16 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 77 115982957 9076663081 = (115982957, 9076663081) := by decide +kernel
private theorem shapeUG313_103_103_48_8_17 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 51 115982957 9076663081 = (115982957, 9076663081) := by decide +kernel
private theorem shapeUG313_103_103_48_8_18 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 26 25 115982957 9076663081 = (115982957, 9076663081) := by decide +kernel
private theorem shapeUG313_103_103_48_8_19 : pluckerChunk 313 103 103 48 416 8 52 cML_shapeUG313_103_103_48_8 rIL_shapeUG313_103_103_48_8 2744 25 0 115982957 9076663081 = (115982957, 9076663081) := by decide +kernel
theorem shapeUG313_103_103_48_8 : pluckerUGFast 313 103 103 48 416 8 = (115982957, 9076663081) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG313_103_103_48_8 root_shapeUG313_103_103_48_8 cm_shapeUG313_103_103_48_8 rl_shapeUG313_103_103_48_8
  rw [show 103 + 416 = 26 + 493 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_0]
  rw [show 493 = 26 + 467 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_1]
  rw [show 467 = 26 + 441 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_2]
  rw [show 441 = 26 + 415 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_3]
  rw [show 415 = 26 + 389 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_4]
  rw [show 389 = 26 + 363 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_5]
  rw [show 363 = 26 + 337 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_6]
  rw [show 337 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_7]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_8]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_9]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_10]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_11]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_12]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_13]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_14]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_15]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_16]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_17]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, shapeUG313_103_103_48_8_18]
  exact shapeUG313_103_103_48_8_19

end Koala7000.MiddleBanks
