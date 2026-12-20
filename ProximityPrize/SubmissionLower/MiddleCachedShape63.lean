import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats311_102_102_49 : triStatsFast 311 102 102 49 = (704700, 126941625, 46551375) := by decide +kernel

private theorem shapeRank229_311_102_102_49_0 : triRankChunk 229 102 102 49 70 242 0 = 934719 := by decide +kernel
private theorem shapeRank229_311_102_102_49_1 : triRankChunk 229 102 102 49 70 172 934719 = 7435659 := by decide +kernel
private theorem shapeRank229_311_102_102_49_2 : triRankChunk 229 102 102 49 70 102 7435659 = 24982899 := by decide +kernel
private theorem shapeRank229_311_102_102_49_3 : triRankChunk 229 102 102 49 70 32 24982899 = 45428866 := by decide +kernel
private theorem shapeRank229_311_102_102_49_4 : triRankChunk 229 102 102 49 32 0 45428866 = 46660074 := by decide +kernel
theorem shapeRank229_311_102_102_49 : triRankFastB 229 311 102 102 49 = 46660074 := by
  apply triRankFastB_of_chunk
  rw [show 311 + 1 = 70 + 242 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_311_102_102_49_0]
  rw [show 242 = 70 + 172 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_311_102_102_49_1]
  rw [show 172 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_311_102_102_49_2]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_311_102_102_49_3]
  exact shapeRank229_311_102_102_49_4

private def cML_shapeUG311_102_102_49_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1524, 1572, 1619, 1665, 1710, 1754, 1797, 1839, 1880, 1920, 1959, 1997, 2034, 2070, 2105, 2139, 2172, 2204, 2235, 2265, 2294, 2322, 2349, 2375, 2400, 2424, 2447, 2469, 2490, 2510, 2529, 2547, 2564, 2580, 2595, 2609, 2622, 2634, 2645, 2655, 2664, 2672, 2679, 2685, 2690, 2694, 2697, 2699]
private def rIL_shapeUG311_102_102_49_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648]
private theorem cMF_shapeUG311_102_102_49_8 : cFastB 102 102 49 413 102 102 = 2700 := by decide +kernel
private theorem root_shapeUG311_102_102_49_8 : Nat.sqrt 2700 = 51 := by decide +kernel
private theorem cm_shapeUG311_102_102_49_8 : buildCMid 102 102 49 413 (nmin (311 + 1) 102) 0 = cML_shapeUG311_102_102_49_8 := by decide +kernel
private theorem rl_shapeUG311_102_102_49_8 : buildRInf 8 2700 200 1 = rIL_shapeUG311_102_102_49_8 := by decide +kernel
private theorem shapeUG311_102_102_49_8_0 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 489 0 0 = (504644, 5461952) := by decide +kernel
private theorem shapeUG311_102_102_49_8_1 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 463 504644 5461952 = (3570408, 46448475) := by decide +kernel
private theorem shapeUG311_102_102_49_8_2 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 437 3570408 46448475 = (11220729, 170833086) := by decide +kernel
private theorem shapeUG311_102_102_49_8_3 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 411 11220729 170833086 = (25045082, 437731320) := by decide +kernel
private theorem shapeUG311_102_102_49_8_4 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 385 25045082 437731320 = (41371898, 906115746) := by decide +kernel
private theorem shapeUG311_102_102_49_8_5 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 359 41371898 906115746 = (56356544, 1616745944) := by decide +kernel
private theorem shapeUG311_102_102_49_8_6 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 333 56356544 1616745944 = (69673106, 2560733801) := by decide +kernel
private theorem shapeUG311_102_102_49_8_7 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 307 69673106 2560733801 = (81180082, 3671670771) := by decide +kernel
private theorem shapeUG311_102_102_49_8_8 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 281 81180082 3671670771 = (90861858, 4857138093) := by decide +kernel
private theorem shapeUG311_102_102_49_8_9 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 255 90861858 4857138093 = (98718434, 6022225367) := by decide +kernel
private theorem shapeUG311_102_102_49_8_10 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 229 98718434 6022225367 = (104749810, 7072022193) := by decide +kernel
private theorem shapeUG311_102_102_49_8_11 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 203 104749810 7072022193 = (108956396, 7911705890) := by decide +kernel
private theorem shapeUG311_102_102_49_8_12 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 177 108956396 7911705890 = (111410276, 8463453256) := by decide +kernel
private theorem shapeUG311_102_102_49_8_13 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 151 111410276 8463453256 = (112441852, 8721565019) := by decide +kernel
private theorem shapeUG311_102_102_49_8_14 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 125 112441852 8721565019 = (112622344, 8771393355) := by decide +kernel
private theorem shapeUG311_102_102_49_8_15 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 99 112622344 8771393355 = (112622396, 8771409337) := by decide +kernel
private theorem shapeUG311_102_102_49_8_16 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 73 112622396 8771409337 = (112622396, 8771409337) := by decide +kernel
private theorem shapeUG311_102_102_49_8_17 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 47 112622396 8771409337 = (112622396, 8771409337) := by decide +kernel
private theorem shapeUG311_102_102_49_8_18 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 26 21 112622396 8771409337 = (112622396, 8771409337) := by decide +kernel
private theorem shapeUG311_102_102_49_8_19 : pluckerChunk 311 102 102 49 413 8 51 cML_shapeUG311_102_102_49_8 rIL_shapeUG311_102_102_49_8 2700 21 0 112622396 8771409337 = (112622396, 8771409337) := by decide +kernel
theorem shapeUG311_102_102_49_8 : pluckerUGFast 311 102 102 49 413 8 = (112622396, 8771409337) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG311_102_102_49_8 root_shapeUG311_102_102_49_8 cm_shapeUG311_102_102_49_8 rl_shapeUG311_102_102_49_8
  rw [show 102 + 413 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_0]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_1]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_2]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_3]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_4]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_5]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_6]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_7]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_8]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_9]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_10]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_11]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_12]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_13]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_14]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_15]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_16]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_17]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, shapeUG311_102_102_49_8_18]
  exact shapeUG311_102_102_49_8_19

end Koala7000.MiddleBanks
