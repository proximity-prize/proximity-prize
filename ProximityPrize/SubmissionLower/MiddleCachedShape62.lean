import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats310_103_100_48 : triStatsFast 310 103 100 48 = (710812, 127814931, 47280735) := by decide +kernel

private theorem shapeRank229_310_103_100_48_0 : triRankChunk 229 103 100 48 70 241 0 = 1004939 := by decide +kernel
private theorem shapeRank229_310_103_100_48_1 : triRankChunk 229 103 100 48 70 171 1004939 = 7749089 := by decide +kernel
private theorem shapeRank229_310_103_100_48_2 : triRankChunk 229 103 100 48 70 101 7749089 = 25734039 := by decide +kernel
private theorem shapeRank229_310_103_100_48_3 : triRankChunk 229 103 100 48 70 31 25734039 = 46056362 := by decide +kernel
private theorem shapeRank229_310_103_100_48_4 : triRankChunk 229 103 100 48 31 0 46056362 = 47183026 := by decide +kernel
theorem shapeRank229_310_103_100_48 : triRankFastB 229 310 103 100 48 = 47183026 := by
  apply triRankFastB_of_chunk
  rw [show 310 + 1 = 70 + 241 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_103_100_48_0]
  rw [show 241 = 70 + 171 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_103_100_48_1]
  rw [show 171 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_103_100_48_2]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, shapeRank229_310_103_100_48_3]
  exact shapeRank229_310_103_100_48_4

private def cML_shapeUG310_103_100_48_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1616, 1663, 1709, 1754, 1798, 1841, 1883, 1924, 1964, 2003, 2041, 2078, 2114, 2149, 2183, 2216, 2248, 2279, 2309, 2338, 2366, 2393, 2419, 2444, 2468, 2491, 2513, 2534, 2554, 2573, 2591, 2608, 2624, 2639, 2653, 2666, 2678, 2689, 2699, 2708, 2716, 2723, 2729, 2734]
private def rIL_shapeUG310_103_100_48_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725]
private theorem cMF_shapeUG310_103_100_48_7 : cFastB 103 100 48 413 100 103 = 2738 := by decide +kernel
private theorem root_shapeUG310_103_100_48_7 : Nat.sqrt 2738 = 52 := by decide +kernel
private theorem cm_shapeUG310_103_100_48_7 : buildCMid 103 100 48 413 (nmin (310 + 1) 100) 0 = cML_shapeUG310_103_100_48_7 := by decide +kernel
private theorem rl_shapeUG310_103_100_48_7 : buildRInf 7 2738 200 1 = rIL_shapeUG310_103_100_48_7 := by decide +kernel
private theorem shapeUG310_103_100_48_7_0 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 490 0 0 = (504644, 4957308) := by decide +kernel
private theorem shapeUG310_103_100_48_7_1 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 464 504644 4957308 = (3570408, 42878067) := by decide +kernel
private theorem shapeUG310_103_100_48_7_2 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 438 3570408 42878067 = (11220729, 159612357) := by decide +kernel
private theorem shapeUG310_103_100_48_7_3 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 412 11220729 159612357 = (25049208, 412676247) := by decide +kernel
private theorem shapeUG310_103_100_48_7_4 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 386 25049208 412676247 = (41626573, 860862695) := by decide +kernel
private theorem shapeUG310_103_100_48_7_5 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 360 41626573 860862695 = (56900455, 1547435253) := by decide +kernel
private theorem shapeUG310_103_100_48_7_6 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 334 56900455 1547435253 = (70517510, 2471889026) := by decide +kernel
private theorem shapeUG310_103_100_48_7_7 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 308 70517510 2471889026 = (82307986, 3573116244) := by decide +kernel
private theorem shapeUG310_103_100_48_7_8 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 282 82307986 3573116244 = (92247578, 4758815902) := by decide +kernel
private theorem shapeUG310_103_100_48_7_9 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 256 92247578 4758815902 = (100336282, 5932742344) := by decide +kernel
private theorem shapeUG310_103_100_48_7_10 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 230 100336282 5932742344 = (106574098, 6998649394) := by decide +kernel
private theorem shapeUG310_103_100_48_7_11 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 204 106574098 6998649394 = (110961436, 7860377386) := by decide +kernel
private theorem shapeUG310_103_100_48_7_12 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 178 110961436 7860377386 = (113567104, 8437826189) := by decide +kernel
private theorem shapeUG310_103_100_48_7_13 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 152 113567104 8437826189 = (114706528, 8719167093) := by decide +kernel
private theorem shapeUG310_103_100_48_7_14 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 126 114706528 8719167093 = (114933352, 8781059120) := by decide +kernel
private theorem shapeUG310_103_100_48_7_15 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 100 114933352 8781059120 = (114934008, 8781257397) := by decide +kernel
private theorem shapeUG310_103_100_48_7_16 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 74 114934008 8781257397 = (114934008, 8781257397) := by decide +kernel
private theorem shapeUG310_103_100_48_7_17 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 48 114934008 8781257397 = (114934008, 8781257397) := by decide +kernel
private theorem shapeUG310_103_100_48_7_18 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 26 22 114934008 8781257397 = (114934008, 8781257397) := by decide +kernel
private theorem shapeUG310_103_100_48_7_19 : pluckerChunk 310 103 100 48 413 7 52 cML_shapeUG310_103_100_48_7 rIL_shapeUG310_103_100_48_7 2738 22 0 114934008 8781257397 = (114934008, 8781257397) := by decide +kernel
theorem shapeUG310_103_100_48_7 : pluckerUGFast 310 103 100 48 413 7 = (114934008, 8781257397) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG310_103_100_48_7 root_shapeUG310_103_100_48_7 cm_shapeUG310_103_100_48_7 rl_shapeUG310_103_100_48_7
  rw [show 103 + 413 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_0]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_1]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_2]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_3]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_4]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_5]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_6]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_7]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_8]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_9]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_10]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_11]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_12]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_13]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_14]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_15]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_16]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_17]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG310_103_100_48_7_18]
  exact shapeUG310_103_100_48_7_19

end Koala7000.MiddleBanks
