import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats294_94_94_43 : triStatsFast 294 94 94 43 = (567424, 96303636, 34465112) := by decide +kernel

private theorem shapeRank216_294_94_94_43_0 : triRankChunk 216 94 94 43 70 225 0 = 773024 := by decide +kernel
private theorem shapeRank216_294_94_94_43_1 : triRankChunk 216 94 94 43 70 155 773024 = 6500088 := by decide +kernel
private theorem shapeRank216_294_94_94_43_2 : triRankChunk 216 94 94 43 70 85 6500088 = 21953812 := by decide +kernel
private theorem shapeRank216_294_94_94_43_3 : triRankChunk 216 94 94 43 70 15 21953812 = 35362585 := by decide +kernel
private theorem shapeRank216_294_94_94_43_4 : triRankChunk 216 94 94 43 15 0 35362585 = 35502325 := by decide +kernel
theorem shapeRank216_294_94_94_43 : triRankFastB 216 294 94 94 43 = 35502325 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 70 + 225 by decide, triRankChunk_add, Nat.zero_add, shapeRank216_294_94_94_43_0]
  rw [show 225 = 70 + 155 by decide, triRankChunk_add, Nat.zero_add, shapeRank216_294_94_94_43_1]
  rw [show 155 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, shapeRank216_294_94_94_43_2]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, shapeRank216_294_94_94_43_3]
  exact shapeRank216_294_94_94_43_4

private def cML_shapeUG294_94_94_43_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_shapeUG294_94_94_43_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285]
private theorem cMF_shapeUG294_94_94_43_10 : cFastB 94 94 43 388 94 94 = 2288 := by decide +kernel
private theorem root_shapeUG294_94_94_43_10 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem cm_shapeUG294_94_94_43_10 : buildCMid 94 94 43 388 (nmin (294 + 1) 94) 0 = cML_shapeUG294_94_94_43_10 := by decide +kernel
private theorem rl_shapeUG294_94_94_43_10 : buildRInf 10 2288 200 1 = rIL_shapeUG294_94_94_43_10 := by decide +kernel
private theorem shapeUG294_94_94_43_10_0 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 456 0 0 = (471793, 6050295) := by decide +kernel
private theorem shapeUG294_94_94_43_10_1 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 430 471793 6050295 = (3328101, 49962039) := by decide +kernel
private theorem shapeUG294_94_94_43_10_2 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 404 3328101 49962039 = (10425389, 179648295) := by decide +kernel
private theorem shapeUG294_94_94_43_10_3 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 378 10425389 179648295 = (22658968, 451331033) := by decide +kernel
private theorem shapeUG294_94_94_43_10_4 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 352 22658968 451331033 = (35240177, 911764458) := by decide +kernel
private theorem shapeUG294_94_94_43_10_5 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 326 35240177 911764458 = (46485383, 1572157306) := by decide +kernel
private theorem shapeUG294_94_94_43_10_6 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 300 46485383 1572157306 = (56214093, 2390120398) := by decide +kernel
private theorem shapeUG294_94_94_43_10_7 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 274 56214093 2390120398 = (64396163, 3290180104) := by decide +kernel
private theorem shapeUG294_94_94_43_10_8 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 248 64396163 3290180104 = (71031545, 4191914938) := by decide +kernel
private theorem shapeUG294_94_94_43_10_9 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 222 71031545 4191914938 = (76120239, 5014897124) := by decide +kernel
private theorem shapeUG294_94_94_43_10_10 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 196 76120239 5014897124 = (79662246, 5678699087) := by decide +kernel
private theorem shapeUG294_94_94_43_10_11 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 170 79662246 5678699087 = (81692103, 6110614273) := by decide +kernel
private theorem shapeUG294_94_94_43_10_12 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 144 81692103 6110614273 = (82488639, 6300330247) := by decide +kernel
private theorem shapeUG294_94_94_43_10_13 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 118 82488639 6300330247 = (82596453, 6328736932) := by decide +kernel
private theorem shapeUG294_94_94_43_10_14 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 92 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem shapeUG294_94_94_43_10_15 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 66 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem shapeUG294_94_94_43_10_16 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 40 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem shapeUG294_94_94_43_10_17 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 26 14 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem shapeUG294_94_94_43_10_18 : pluckerChunk 294 94 94 43 388 10 47 cML_shapeUG294_94_94_43_10 rIL_shapeUG294_94_94_43_10 2288 14 0 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
theorem shapeUG294_94_94_43_10 : pluckerUGFast 294 94 94 43 388 10 = (82596453, 6328736932) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG294_94_94_43_10 root_shapeUG294_94_94_43_10 cm_shapeUG294_94_94_43_10 rl_shapeUG294_94_94_43_10
  rw [show 94 + 388 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_0]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_1]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_2]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_3]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_4]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_5]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_6]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_7]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_8]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_9]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_10]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_11]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_12]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_13]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_14]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_15]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_16]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, shapeUG294_94_94_43_10_17]
  exact shapeUG294_94_94_43_10_18

end Koala7000.MiddleBanks
