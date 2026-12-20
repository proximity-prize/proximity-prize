import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats306_101_101_48 : triStatsFast 306 101 101 48 = (678699, 120392118, 44363718) := by decide +kernel

private theorem shapeRank226_306_101_101_48_0 : triRankChunk 226 101 101 48 70 237 0 = 970985 := by decide +kernel
private theorem shapeRank226_306_101_101_48_1 : triRankChunk 226 101 101 48 70 167 970985 = 7552461 := by decide +kernel
private theorem shapeRank226_306_101_101_48_2 : triRankChunk 226 101 101 48 70 97 7552461 = 25102746 := by decide +kernel
private theorem shapeRank226_306_101_101_48_3 : triRankChunk 226 101 101 48 70 27 25102746 = 43730946 := by decide +kernel
private theorem shapeRank226_306_101_101_48_4 : triRankChunk 226 101 101 48 27 0 43730946 = 44485497 := by decide +kernel
theorem shapeRank226_306_101_101_48 : triRankFastB 226 306 101 101 48 = 44485497 := by
  apply triRankFastB_of_chunk
  rw [show 306 + 1 = 70 + 237 by decide, triRankChunk_add, Nat.zero_add, shapeRank226_306_101_101_48_0]
  rw [show 237 = 70 + 167 by decide, triRankChunk_add, Nat.zero_add, shapeRank226_306_101_101_48_1]
  rw [show 167 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, shapeRank226_306_101_101_48_2]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, shapeRank226_306_101_101_48_3]
  exact shapeRank226_306_101_101_48_4

private def cML_shapeUG306_101_101_48_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1518, 1565, 1611, 1656, 1700, 1743, 1785, 1826, 1866, 1905, 1943, 1980, 2016, 2051, 2085, 2118, 2150, 2181, 2211, 2240, 2268, 2295, 2321, 2346, 2370, 2393, 2415, 2436, 2456, 2475, 2493, 2510, 2526, 2541, 2555, 2568, 2580, 2591, 2601, 2610, 2618, 2625, 2631, 2636, 2640, 2643, 2645]
private def rIL_shapeUG306_101_101_48_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596]
private theorem cMF_shapeUG306_101_101_48_8 : cFastB 101 101 48 407 101 101 = 2646 := by decide +kernel
private theorem root_shapeUG306_101_101_48_8 : Nat.sqrt 2646 = 51 := by decide +kernel
private theorem cm_shapeUG306_101_101_48_8 : buildCMid 101 101 48 407 (nmin (306 + 1) 101) 0 = cML_shapeUG306_101_101_48_8 := by decide +kernel
private theorem rl_shapeUG306_101_101_48_8 : buildRInf 8 2646 200 1 = rIL_shapeUG306_101_101_48_8 := by decide +kernel
private theorem shapeUG306_101_101_48_8_0 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 482 0 0 = (495999, 5368467) := by decide +kernel
private theorem shapeUG306_101_101_48_8_1 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 456 495999 5368467 = (3506643, 45621465) := by decide +kernel
private theorem shapeUG306_101_101_48_8_2 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 430 3506643 45621465 = (11011429, 167665831) := by decide +kernel
private theorem shapeUG306_101_101_48_8_3 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 404 11011429 167665831 = (24528635, 429245000) := by decide +kernel
private theorem shapeUG306_101_101_48_8_4 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 378 24528635 429245000 = (40179466, 887049291) := by decide +kernel
private theorem shapeUG306_101_101_48_8_5 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 352 40179466 887049291 = (54492728, 1578460674) := by decide +kernel
private theorem shapeUG306_101_101_48_8_6 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 326 54492728 1578460674 = (67156875, 2490102809) := by decide +kernel
private theorem shapeUG306_101_101_48_8_7 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 300 67156875 2490102809 = (78044037, 3553780554) := by decide +kernel
private theorem shapeUG306_101_101_48_8_8 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 274 78044037 3553780554 = (87142503, 4678284103) := by decide +kernel
private theorem shapeUG306_101_101_48_8_9 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 248 87142503 4678284103 = (94452273, 5770601264) := by decide +kernel
private theorem shapeUG306_101_101_48_8_10 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 222 94452273 5770601264 = (99973347, 6737719845) := by decide +kernel
private theorem shapeUG306_101_101_48_8_11 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 196 99973347 6737719845 = (103708091, 7487135552) := by decide +kernel
private theorem shapeUG306_101_101_48_8_12 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 170 103708091 7487135552 = (105768487, 7952499247) := by decide +kernel
private theorem shapeUG306_101_101_48_8_13 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 144 105768487 7952499247 = (106535188, 8145221411) := by decide +kernel
private theorem shapeUG306_101_101_48_8_14 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 118 106535188 8145221411 = (106622803, 8169491272) := by decide +kernel
private theorem shapeUG306_101_101_48_8_15 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 92 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem shapeUG306_101_101_48_8_16 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 66 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem shapeUG306_101_101_48_8_17 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 40 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem shapeUG306_101_101_48_8_18 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 26 14 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
private theorem shapeUG306_101_101_48_8_19 : pluckerChunk 306 101 101 48 407 8 51 cML_shapeUG306_101_101_48_8 rIL_shapeUG306_101_101_48_8 2646 14 0 106622803 8169491272 = (106622803, 8169491272) := by decide +kernel
theorem shapeUG306_101_101_48_8 : pluckerUGFast 306 101 101 48 407 8 = (106622803, 8169491272) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG306_101_101_48_8 root_shapeUG306_101_101_48_8 cm_shapeUG306_101_101_48_8 rl_shapeUG306_101_101_48_8
  rw [show 101 + 407 = 26 + 482 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_0]
  rw [show 482 = 26 + 456 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_1]
  rw [show 456 = 26 + 430 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_2]
  rw [show 430 = 26 + 404 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_3]
  rw [show 404 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_4]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_5]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_6]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_7]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_8]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_9]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_10]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_11]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_12]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_13]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_14]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_15]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_16]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_17]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, shapeUG306_101_101_48_8_18]
  exact shapeUG306_101_101_48_8_19

end Koala7000.MiddleBanks
