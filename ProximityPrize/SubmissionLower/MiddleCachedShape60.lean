import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats310_101_98_47 : triStatsFast 310 101 98 47 = (686452, 123115833, 44792667) := by decide +kernel

private theorem shapeRank228_310_101_98_47_0 : triRankChunk 228 101 98 47 70 241 0 = 884927 := by decide +kernel
private theorem shapeRank228_310_101_98_47_1 : triRankChunk 228 101 98 47 70 171 884927 = 7192320 := by decide +kernel
private theorem shapeRank228_310_101_98_47_2 : triRankChunk 228 101 98 47 70 101 7192320 = 24306810 := by decide +kernel
private theorem shapeRank228_310_101_98_47_3 : triRankChunk 228 101 98 47 70 31 24306810 = 44135175 := by decide +kernel
private theorem shapeRank228_310_101_98_47_4 : triRankChunk 228 101 98 47 31 0 44135175 = 45256383 := by decide +kernel
theorem shapeRank228_310_101_98_47 : triRankFastB 228 310 101 98 47 = 45256383 := by
  apply triRankFastB_of_chunk
  rw [show 310 + 1 = 70 + 241 by decide, triRankChunk_add, Nat.zero_add, shapeRank228_310_101_98_47_0]
  rw [show 241 = 70 + 171 by decide, triRankChunk_add, Nat.zero_add, shapeRank228_310_101_98_47_1]
  rw [show 171 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, shapeRank228_310_101_98_47_2]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, shapeRank228_310_101_98_47_3]
  exact shapeRank228_310_101_98_47_4

private def cML_shapeUG310_101_98_47_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1559, 1605, 1650, 1694, 1737, 1779, 1820, 1860, 1899, 1937, 1974, 2010, 2045, 2079, 2112, 2144, 2175, 2205, 2234, 2262, 2289, 2315, 2340, 2364, 2387, 2409, 2430, 2450, 2469, 2487, 2504, 2520, 2535, 2549, 2562, 2574, 2585, 2595, 2604, 2612, 2619, 2625, 2630]
private def rIL_shapeUG310_101_98_47_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620]
private theorem cMF_shapeUG310_101_98_47_7 : cFastB 101 98 47 411 98 101 = 2634 := by decide +kernel
private theorem root_shapeUG310_101_98_47_7 : Nat.sqrt 2634 = 51 := by decide +kernel
private theorem cm_shapeUG310_101_98_47_7 : buildCMid 101 98 47 411 (nmin (310 + 1) 98) 0 = cML_shapeUG310_101_98_47_7 := by decide +kernel
private theorem rl_shapeUG310_101_98_47_7 : buildRInf 7 2634 200 1 = rIL_shapeUG310_101_98_47_7 := by decide +kernel
private theorem shapeUG310_101_98_47_7_0 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 486 0 0 = (504644, 4957308) := by decide +kernel
private theorem shapeUG310_101_98_47_7_1 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 460 504644 4957308 = (3570408, 42878067) := by decide +kernel
private theorem shapeUG310_101_98_47_7_2 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 434 3570408 42878067 = (11220729, 159612357) := by decide +kernel
private theorem shapeUG310_101_98_47_7_3 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 408 11220729 159612357 = (25003836, 412639976) := by decide +kernel
private theorem shapeUG310_101_98_47_7_4 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 382 25003836 412639976 = (40947882, 859784796) := by decide +kernel
private theorem shapeUG310_101_98_47_7_5 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 356 40947882 859784796 = (55593869, 1542377673) := by decide +kernel
private theorem shapeUG310_101_98_47_7_6 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 330 55593869 1542377673 = (68614405, 2454284370) := by decide +kernel
private theorem shapeUG310_101_98_47_7_7 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 304 68614405 2454284370 = (79868791, 3531347214) := by decide +kernel
private theorem shapeUG310_101_98_47_7_8 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 278 79868791 3531347214 = (89342593, 4683301394) := by decide +kernel
private theorem shapeUG310_101_98_47_7_9 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 252 89342593 4683301394 = (97035811, 5817556542) := by decide +kernel
private theorem shapeUG310_101_98_47_7_10 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 226 97035811 5817556542 = (102948445, 6841522290) := by decide +kernel
private theorem shapeUG310_101_98_47_7_11 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 200 102948445 6841522290 = (107080905, 7662695600) := by decide +kernel
private theorem shapeUG310_101_98_47_7_12 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 174 107080905 7662695600 = (109501999, 8204778016) := by decide +kernel
private theorem shapeUG310_101_98_47_7_13 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 148 109501999 8204778016 = (110527153, 8460241526) := by decide +kernel
private theorem shapeUG310_101_98_47_7_14 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 122 110527153 8460241526 = (110710011, 8510520884) := by decide +kernel
private theorem shapeUG310_101_98_47_7_15 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 96 110710011 8510520884 = (110710105, 8510549629) := by decide +kernel
private theorem shapeUG310_101_98_47_7_16 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 70 110710105 8510549629 = (110710105, 8510549629) := by decide +kernel
private theorem shapeUG310_101_98_47_7_17 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 44 110710105 8510549629 = (110710105, 8510549629) := by decide +kernel
private theorem shapeUG310_101_98_47_7_18 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 26 18 110710105 8510549629 = (110710105, 8510549629) := by decide +kernel
private theorem shapeUG310_101_98_47_7_19 : pluckerChunk 310 101 98 47 411 7 51 cML_shapeUG310_101_98_47_7 rIL_shapeUG310_101_98_47_7 2634 18 0 110710105 8510549629 = (110710105, 8510549629) := by decide +kernel
theorem shapeUG310_101_98_47_7 : pluckerUGFast 310 101 98 47 411 7 = (110710105, 8510549629) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG310_101_98_47_7 root_shapeUG310_101_98_47_7 cm_shapeUG310_101_98_47_7 rl_shapeUG310_101_98_47_7
  rw [show 101 + 411 = 26 + 486 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_0]
  rw [show 486 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_1]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_2]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_3]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_4]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_5]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_6]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_7]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_8]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_9]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_10]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_11]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_12]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_13]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_14]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_15]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_16]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_17]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_101_98_47_7_18]
  exact shapeUG310_101_98_47_7_19

end Koala7000.MiddleBanks
