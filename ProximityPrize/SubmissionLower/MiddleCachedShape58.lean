import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats296_95_95_43 : triStatsFast 296 95 95 43 = (581834, 99469128, 35684418) := by decide +kernel

private theorem shapeRank218_296_95_95_43_0 : triRankChunk 218 95 95 43 70 227 0 = 807276 := by decide +kernel
private theorem shapeRank218_296_95_95_43_1 : triRankChunk 218 95 95 43 70 157 807276 = 6669607 := by decide +kernel
private theorem shapeRank218_296_95_95_43_2 : triRankChunk 218 95 95 43 70 87 6669607 = 22428702 := by decide +kernel
private theorem shapeRank218_296_95_95_43_3 : triRankChunk 218 95 95 43 70 17 22428702 = 36637702 := by decide +kernel
private theorem shapeRank218_296_95_95_43_4 : triRankChunk 218 95 95 43 17 0 36637702 = 36837316 := by decide +kernel
theorem shapeRank218_296_95_95_43 : triRankFastB 218 296 95 95 43 = 36837316 := by
  apply triRankFastB_of_chunk
  rw [show 296 + 1 = 70 + 227 by decide, triRankChunk_add, Nat.zero_add, shapeRank218_296_95_95_43_0]
  rw [show 227 = 70 + 157 by decide, triRankChunk_add, Nat.zero_add, shapeRank218_296_95_95_43_1]
  rw [show 157 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, shapeRank218_296_95_95_43_2]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, shapeRank218_296_95_95_43_3]
  exact shapeRank218_296_95_95_43_4

private def cML_shapeUG296_95_95_43_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1429, 1471, 1512, 1552, 1591, 1629, 1666, 1702, 1737, 1771, 1804, 1836, 1867, 1897, 1926, 1954, 1981, 2007, 2032, 2056, 2079, 2101, 2122, 2142, 2161, 2179, 2196, 2212, 2227, 2241, 2254, 2266, 2277, 2287, 2296, 2304, 2311, 2317, 2322, 2326, 2329, 2331]
private def rIL_shapeUG296_95_95_43_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285]
private theorem cMF_shapeUG296_95_95_43_10 : cFastB 95 95 43 391 95 95 = 2332 := by decide +kernel
private theorem root_shapeUG296_95_95_43_10 : Nat.sqrt 2332 = 48 := by decide +kernel
private theorem cm_shapeUG296_95_95_43_10 : buildCMid 95 95 43 391 (nmin (296 + 1) 95) 0 = cML_shapeUG296_95_95_43_10 := by decide +kernel
private theorem rl_shapeUG296_95_95_43_10 : buildRInf 10 2332 200 1 = rIL_shapeUG296_95_95_43_10 := by decide +kernel
private theorem shapeUG296_95_95_43_10_0 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 460 0 0 = (475251, 6094605) := by decide +kernel
private theorem shapeUG296_95_95_43_10_1 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 434 475251 6094605 = (3353607, 50343855) := by decide +kernel
private theorem shapeUG296_95_95_43_10_2 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 408 3353607 50343855 = (10509109, 181082637) := by decide +kernel
private theorem shapeUG296_95_95_43_10_3 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 382 10509109 181082637 = (22938302, 455221644) := by decide +kernel
private theorem shapeUG296_95_95_43_10_4 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 356 22938302 455221644 = (35893578, 920881259) := by decide +kernel
private theorem shapeUG296_95_95_43_10_5 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 330 35893578 920881259 = (47503975, 1591829467) := by decide +kernel
private theorem shapeUG296_95_95_43_10_6 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 304 47503975 1591829467 = (57575235, 2427929001) := by decide +kernel
private theorem shapeUG296_95_95_43_10_7 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 278 57575235 2427929001 = (66070189, 3353416707) := by decide +kernel
private theorem shapeUG296_95_95_43_10_8 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 252 66070189 3353416707 = (72988711, 4286335005) := by decide +kernel
private theorem shapeUG296_95_95_43_10_9 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 226 72988711 4286335005 = (78330801, 5144709431) := by decide +kernel
private theorem shapeUG296_95_95_43_10_10 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 200 78330801 5144709431 = (82096459, 5846565521) := by decide +kernel
private theorem shapeUG296_95_95_43_10_11 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 174 82096459 5846565521 = (84311866, 6315764987) := by decide +kernel
private theorem shapeUG296_95_95_43_10_12 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 148 84311866 6315764987 = (85232045, 6534012471) := by decide +kernel
private theorem shapeUG296_95_95_43_10_13 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 122 85232045 6534012471 = (85383781, 6573867939) := by decide +kernel
private theorem shapeUG296_95_95_43_10_14 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 96 85383781 6573867939 = (85383781, 6573867939) := by decide +kernel
private theorem shapeUG296_95_95_43_10_15 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 70 85383781 6573867939 = (85383781, 6573867939) := by decide +kernel
private theorem shapeUG296_95_95_43_10_16 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 44 85383781 6573867939 = (85383781, 6573867939) := by decide +kernel
private theorem shapeUG296_95_95_43_10_17 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 26 18 85383781 6573867939 = (85383781, 6573867939) := by decide +kernel
private theorem shapeUG296_95_95_43_10_18 : pluckerChunk 296 95 95 43 391 10 48 cML_shapeUG296_95_95_43_10 rIL_shapeUG296_95_95_43_10 2332 18 0 85383781 6573867939 = (85383781, 6573867939) := by decide +kernel
theorem shapeUG296_95_95_43_10 : pluckerUGFast 296 95 95 43 391 10 = (85383781, 6573867939) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG296_95_95_43_10 root_shapeUG296_95_95_43_10 cm_shapeUG296_95_95_43_10 rl_shapeUG296_95_95_43_10
  rw [show 95 + 391 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_0]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_1]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_2]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_3]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_4]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_5]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_6]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_7]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_8]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_9]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_10]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_11]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_12]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_13]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_14]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_15]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_16]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, shapeUG296_95_95_43_10_17]
  exact shapeUG296_95_95_43_10_18

end Koala7000.MiddleBanks
