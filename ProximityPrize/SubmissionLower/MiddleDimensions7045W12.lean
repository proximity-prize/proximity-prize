import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704512 : WindowCert :=
  { lo := 1481, hi := 1760
    ones := ![
    ⟨208,283,91,91,43,3,169751⟩,
    ⟨208,283,91,91,43,3,169751⟩,
    ⟨208,283,91,91,43,3,169751⟩,
    ⟨208,283,91,91,43,3,169751⟩,
    ⟨208,283,91,91,43,3,169751⟩,
    ⟨208,283,91,91,43,3,169751⟩,
    ⟨300,408,132,132,62,9,3396⟩,
    ⟨300,408,132,132,62,9,3396⟩,
    ⟨300,408,132,132,62,9,3396⟩,
    ⟨285,387,127,127,59,2,933⟩]
    h0 := ⟨86,117,37,37,17,5,165⟩
    h1 := ⟨86,117,37,37,17,5,165⟩
    mI := 0
    skI := ⟨86,204,65,65,31,5,3⟩
    mT := 0
    skT := ⟨86,265,86,86,42,6,3⟩
    mU := 0
    skU := ⟨86,265,86,86,42,6,3⟩
  }

private theorem stats_w12_7045_row0 : triStatsFast 283 91 91 43 = (514206, 84068908, 30288632) := by decide +kernel
private theorem rank_w12_7045_row0_0 : triRankChunk 208 91 91 43 70 214 0 = 770649 := by decide +kernel
private theorem rank_w12_7045_row0_1 : triRankChunk 208 91 91 43 70 144 770649 = 6414955 := by decide +kernel
private theorem rank_w12_7045_row0_2 : triRankChunk 208 91 91 43 70 74 6414955 = 21314615 := by decide +kernel
private theorem rank_w12_7045_row0_3 : triRankChunk 208 91 91 43 70 4 21314615 = 30965990 := by decide +kernel
private theorem rank_w12_7045_row0_4 : triRankChunk 208 91 91 43 4 0 30965990 = 30970105 := by decide +kernel
private theorem rank_w12_7045_row0 : triRankFastB 208 283 91 91 43 = 30970105 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 70 + 214 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row0_0]
  rw [show 214 = 70 + 144 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row0_1]
  rw [show 144 = 70 + 74 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row0_2]
  rw [show 74 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row0_3]
  exact rank_w12_7045_row0_4
private def cML_ug_w12_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1253, 1295, 1336, 1376, 1415, 1453, 1490, 1526, 1561, 1595, 1628, 1660, 1691, 1721, 1750, 1778, 1805, 1831, 1856, 1880, 1903, 1925, 1946, 1966, 1985, 2003, 2020, 2036, 2051, 2065, 2078, 2090, 2101, 2111, 2120, 2128, 2135, 2141, 2146, 2150, 2153, 2155]
private def rIL_ug_w12_7045_row0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144]
private theorem cMF_ug_w12_7045_row0 : cFastB 91 91 43 374 91 91 = 2156 := by decide +kernel
private theorem root_ug_w12_7045_row0 : Nat.sqrt 2156 = 46 := by decide +kernel
private theorem cm_ug_w12_7045_row0 : buildCMid 91 91 43 374 (nmin (283 + 1) 91) 0 = cML_ug_w12_7045_row0 := by decide +kernel
private theorem rl_ug_w12_7045_row0 : buildRInf 3 2156 200 1 = rIL_ug_w12_7045_row0 := by decide +kernel
private theorem ug_w12_7045_row0_0 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 439 0 0 = (464877, 2707536) := by decide +kernel
private theorem ug_w12_7045_row0_1 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 413 464877 2707536 = (3277089, 26258784) := by decide +kernel
private theorem ug_w12_7045_row0_2 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 387 3277089 26258784 = (10257949, 104973968) := by decide +kernel
private theorem ug_w12_7045_row0_3 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 361 10257949 104973968 = (21985639, 284266757) := by decide +kernel
private theorem ug_w12_7045_row0_4 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 335 21985639 284266757 = (33817837, 609783076) := by decide +kernel
private theorem ug_w12_7045_row0_5 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 309 33817837 609783076 = (44534702, 1113173228) := by decide +kernel
private theorem ug_w12_7045_row0_6 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 283 44534702 1113173228 = (53873074, 1778892001) := by decide +kernel
private theorem ug_w12_7045_row0_7 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 257 53873074 1778892001 = (61757028, 2544445985) := by decide +kernel
private theorem ug_w12_7045_row0_8 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 231 61757028 2544445985 = (68183526, 3334468465) := by decide +kernel
private theorem ug_w12_7045_row0_9 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 205 68183526 3334468465 = (73152568, 4073171729) := by decide +kernel
private theorem ug_w12_7045_row0_10 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 179 73152568 4073171729 = (76664234, 4684783185) := by decide +kernel
private theorem ug_w12_7045_row0_11 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 153 76664234 4684783185 = (78756415, 5101602525) := by decide +kernel
private theorem ug_w12_7045_row0_12 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 127 78756415 5101602525 = (79654949, 5302980118) := by decide +kernel
private theorem ug_w12_7045_row0_13 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 101 79654949 5302980118 = (79816812, 5343309052) := by decide +kernel
private theorem ug_w12_7045_row0_14 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 75 79816812 5343309052 = (79816894, 5343331931) := by decide +kernel
private theorem ug_w12_7045_row0_15 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 49 79816894 5343331931 = (79816894, 5343331931) := by decide +kernel
private theorem ug_w12_7045_row0_16 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 26 23 79816894 5343331931 = (79816894, 5343331931) := by decide +kernel
private theorem ug_w12_7045_row0_17 : pluckerChunk 283 91 91 43 374 3 46 cML_ug_w12_7045_row0 rIL_ug_w12_7045_row0 2156 23 0 79816894 5343331931 = (79816894, 5343331931) := by decide +kernel
private theorem ug_w12_7045_row0 : pluckerUGFast 283 91 91 43 374 3 = (79816894, 5343331931) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_row0 root_ug_w12_7045_row0 cm_ug_w12_7045_row0 rl_ug_w12_7045_row0
  rw [show 91 + 374 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_0]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_1]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_2]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_3]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_4]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_5]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_6]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_7]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_8]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_9]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_10]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_11]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_12]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_13]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_14]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_15]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row0_16]
  exact ug_w12_7045_row0_17
private theorem w12_7045_row0 : rowCheck 1481 1760 1 ⟨208,283,91,91,43,3,169751⟩ = true :=
  rowCheck_of_vals stats_w12_7045_row0 rank_w12_7045_row0 ug_w12_7045_row0 (by decide +kernel)

private theorem stats_w12_7045_row6 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w12_7045_row6_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w12_7045_row6_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w12_7045_row6_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w12_7045_row6_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w12_7045_row6_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w12_7045_row6_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w12_7045_row6 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row6_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row6_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row6_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row6_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row6_4]
  exact rank_w12_7045_row6_5
private def cML_ug_w12_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w12_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w12_7045_row6 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w12_7045_row6 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w12_7045_row6 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w12_7045_row6 := by decide +kernel
private theorem rl_ug_w12_7045_row6 : buildRInf 9 4473 200 1 = rIL_ug_w12_7045_row6 := by decide +kernel
private theorem ug_w12_7045_row6_0 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w12_7045_row6_1 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w12_7045_row6_2 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w12_7045_row6_3 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w12_7045_row6_4 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w12_7045_row6_5 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem ug_w12_7045_row6_6 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem ug_w12_7045_row6_7 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem ug_w12_7045_row6_8 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem ug_w12_7045_row6_9 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem ug_w12_7045_row6_10 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem ug_w12_7045_row6_11 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem ug_w12_7045_row6_12 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem ug_w12_7045_row6_13 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem ug_w12_7045_row6_14 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem ug_w12_7045_row6_15 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem ug_w12_7045_row6_16 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem ug_w12_7045_row6_17 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem ug_w12_7045_row6_18 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem ug_w12_7045_row6_19 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w12_7045_row6_20 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w12_7045_row6_21 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w12_7045_row6_22 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w12_7045_row6_23 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w12_7045_row6_24 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w12_7045_row6_25 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w12_7045_row6 rIL_ug_w12_7045_row6 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w12_7045_row6 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_row6 root_ug_w12_7045_row6 cm_ug_w12_7045_row6 rl_ug_w12_7045_row6
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row6_24]
  exact ug_w12_7045_row6_25
private theorem w12_7045_row6 : rowCheck 1481 1760 1 ⟨300,408,132,132,62,9,3396⟩ = true :=
  rowCheck_of_vals stats_w12_7045_row6 rank_w12_7045_row6 ug_w12_7045_row6 (by decide +kernel)

private theorem stats_w12_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w12_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w12_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w12_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w12_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w12_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w12_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w12_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row9_4]
  exact rank_w12_7045_row9_5
private def cML_ug_w12_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w12_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w12_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w12_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w12_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w12_7045_row9 := by decide +kernel
private theorem rl_ug_w12_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w12_7045_row9 := by decide +kernel
private theorem ug_w12_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w12_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w12_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w12_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w12_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w12_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w12_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w12_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w12_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w12_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w12_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w12_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w12_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w12_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w12_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w12_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w12_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w12_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w12_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w12_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w12_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w12_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w12_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w12_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w12_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w12_7045_row9 rIL_ug_w12_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w12_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_row9 root_ug_w12_7045_row9 cm_ug_w12_7045_row9 rl_ug_w12_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row9_23]
  exact ug_w12_7045_row9_24
private theorem w12_7045_row9 : rowCheck 1481 1760 1 ⟨285,387,127,127,59,2,933⟩ = true :=
  rowCheck_of_vals stats_w12_7045_row9 rank_w12_7045_row9 ug_w12_7045_row9 (by decide +kernel)

private theorem stats_w12_7045_row10 : triStatsFast 117 37 37 17 = (37611, 2536128, 895047) := by decide +kernel
private theorem rank_w12_7045_row10_0 : triRankChunk 86 37 37 17 70 48 0 = 339756 := by decide +kernel
private theorem rank_w12_7045_row10_1 : triRankChunk 86 37 37 17 48 0 339756 = 945564 := by decide +kernel
private theorem rank_w12_7045_row10 : triRankFastB 86 117 37 37 17 = 945564 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_row10_0]
  exact rank_w12_7045_row10_1
private def cML_ug_w12_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_ug_w12_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375]
private theorem cMF_ug_w12_7045_row10 : cFastB 37 37 17 154 37 37 = 378 := by decide +kernel
private theorem root_ug_w12_7045_row10 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_ug_w12_7045_row10 : buildCMid 37 37 17 154 (nmin (117 + 1) 37) 0 = cML_ug_w12_7045_row10 := by decide +kernel
private theorem rl_ug_w12_7045_row10 : buildRInf 5 378 200 1 = rIL_ug_w12_7045_row10 := by decide +kernel
private theorem ug_w12_7045_row10_0 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 26 165 0 0 = (174405, 1367610) := by decide +kernel
private theorem ug_w12_7045_row10_1 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 26 139 174405 1367610 = (934169, 11186276) := by decide +kernel
private theorem ug_w12_7045_row10_2 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 26 113 934169 11186276 = (1578642, 32527289) := by decide +kernel
private theorem ug_w12_7045_row10_3 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 26 87 1578642 32527289 = (1967914, 55308736) := by decide +kernel
private theorem ug_w12_7045_row10_4 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 26 61 1967914 55308736 = (2107218, 66793654) := by decide +kernel
private theorem ug_w12_7045_row10_5 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 26 35 2107218 66793654 = (2112877, 67379148) := by decide +kernel
private theorem ug_w12_7045_row10_6 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 26 9 2112877 67379148 = (2112877, 67379148) := by decide +kernel
private theorem ug_w12_7045_row10_7 : pluckerChunk 117 37 37 17 154 5 19 cML_ug_w12_7045_row10 rIL_ug_w12_7045_row10 378 9 0 2112877 67379148 = (2112877, 67379148) := by decide +kernel
private theorem ug_w12_7045_row10 : pluckerUGFast 117 37 37 17 154 5 = (2112877, 67379148) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_row10 root_ug_w12_7045_row10 cm_ug_w12_7045_row10 rl_ug_w12_7045_row10
  rw [show 37 + 154 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row10_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row10_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row10_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row10_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row10_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row10_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_row10_6]
  exact ug_w12_7045_row10_7
private theorem w12_7045_row10 : rowCheck 1481 1760 2 ⟨86,117,37,37,17,5,165⟩ = true :=
  rowCheck_of_vals stats_w12_7045_row10 rank_w12_7045_row10 ug_w12_7045_row10 (by decide +kernel)

private theorem stats_w12_7045_stage0 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w12_7045_stage0_0 : triRankChunk 146 63 63 29 70 130 0 = 528574 := by decide +kernel
private theorem rank_w12_7045_stage0_1 : triRankChunk 146 63 63 29 70 60 528574 = 4388389 := by decide +kernel
private theorem rank_w12_7045_stage0_2 : triRankChunk 146 63 63 29 60 0 4388389 = 7497069 := by decide +kernel
private theorem rank_w12_7045_stage0 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage0_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage0_1]
  exact rank_w12_7045_stage0_2
private def cML_ug_w12_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_ug_w12_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w12_7045_stage0 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_ug_w12_7045_stage0 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_ug_w12_7045_stage0 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_ug_w12_7045_stage0 := by decide +kernel
private theorem rl_ug_w12_7045_stage0 : buildRInf 46 1050 200 1 = rIL_ug_w12_7045_stage0 := by decide +kernel
private theorem ug_w12_7045_stage0_0 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 299 0 0 = (245294, 11978574) := by decide +kernel
private theorem ug_w12_7045_stage0_1 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 273 245294 11978574 = (1657458, 84621579) := by decide +kernel
private theorem ug_w12_7045_stage0_2 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 247 1657458 84621579 = (4484243, 248972780) := by decide +kernel
private theorem ug_w12_7045_stage0_3 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 221 4484243 248972780 = (6857757, 442366357) := by decide +kernel
private theorem ug_w12_7045_stage0_4 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 195 6857757 442366357 = (8521471, 621126562) := by decide +kernel
private theorem ug_w12_7045_stage0_5 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 169 8521471 621126562 = (9475390, 748343243) := by decide +kernel
private theorem ug_w12_7045_stage0_6 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 143 9475390 748343243 = (9763704, 794152849) := by decide +kernel
private theorem ug_w12_7045_stage0_7 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 117 9763704 794152849 = (9768946, 795123385) := by decide +kernel
private theorem ug_w12_7045_stage0_8 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 91 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w12_7045_stage0_9 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 65 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w12_7045_stage0_10 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 39 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w12_7045_stage0_11 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 26 13 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w12_7045_stage0_12 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w12_7045_stage0 rIL_ug_w12_7045_stage0 1050 13 0 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w12_7045_stage0 : pluckerUGFast 199 63 63 29 262 46 = (9768946, 795123385) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage0 root_ug_w12_7045_stage0 cm_ug_w12_7045_stage0 rl_ug_w12_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage0_11]
  exact ug_w12_7045_stage0_12
private def cML_other_w12_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_other_w12_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem cMF_other_w12_7045_stage0 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_other_w12_7045_stage0 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_other_w12_7045_stage0 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_other_w12_7045_stage0 := by decide +kernel
private theorem rl_other_w12_7045_stage0 : buildRInf 9 1050 200 1 = rIL_other_w12_7045_stage0 := by decide +kernel
private theorem other_w12_7045_stage0_0 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 299 0 0 = (309267, 3658458) := by decide +kernel
private theorem other_w12_7045_stage0_1 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 273 309267 3658458 = (2129319, 29887368) := by decide +kernel
private theorem other_w12_7045_stage0_2 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 247 2129319 29887368 = (5930158, 104849362) := by decide +kernel
private theorem other_w12_7045_stage0_3 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 221 5930158 104849362 = (9460496, 242193749) := by decide +kernel
private theorem other_w12_7045_stage0_4 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 195 9460496 242193749 = (12293456, 424241524) := by decide +kernel
private theorem other_w12_7045_stage0_5 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 169 12293456 424241524 = (14416616, 615547119) := by decide +kernel
private theorem other_w12_7045_stage0_6 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 143 14416616 615547119 = (15829976, 779200934) := by decide +kernel
private theorem other_w12_7045_stage0_7 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 117 15829976 779200934 = (16539887, 879257791) := by decide +kernel
private theorem other_w12_7045_stage0_8 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 91 16539887 879257791 = (16702647, 906122880) := by decide +kernel
private theorem other_w12_7045_stage0_9 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 65 16702647 906122880 = (16703751, 906332899) := by decide +kernel
private theorem other_w12_7045_stage0_10 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 39 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem other_w12_7045_stage0_11 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 26 13 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem other_w12_7045_stage0_12 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w12_7045_stage0 rIL_other_w12_7045_stage0 1050 13 0 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem other_w12_7045_stage0 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage0 root_other_w12_7045_stage0 cm_other_w12_7045_stage0 rl_other_w12_7045_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage0_11]
  exact other_w12_7045_stage0_12
theorem w12_7045_stage0 : skewCheck 1481 1760 25000 9 ⟨146,199,63,63,29,46,165⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage0 rank_w12_7045_stage0 other_w12_7045_stage0 ug_w12_7045_stage0 (by decide +kernel)

private theorem stats_w12_7045_stage1 : triStatsFast 190 60 60 28 = (154077, 16871591, 5971970) := by decide +kernel
private theorem rank_w12_7045_stage1_0 : triRankChunk 140 60 60 28 70 121 0 = 519413 := by decide +kernel
private theorem rank_w12_7045_stage1_1 : triRankChunk 140 60 60 28 70 51 519413 = 4200825 := by decide +kernel
private theorem rank_w12_7045_stage1_2 : triRankChunk 140 60 60 28 51 0 4200825 = 6301759 := by decide +kernel
private theorem rank_w12_7045_stage1 : triRankFastB 140 190 60 60 28 = 6301759 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 70 + 121 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage1_0]
  rw [show 121 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage1_1]
  exact rank_w12_7045_stage1_2
private def cML_ug_w12_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_ug_w12_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug_w12_7045_stage1 : cFastB 60 60 28 250 60 60 = 957 := by decide +kernel
private theorem root_ug_w12_7045_stage1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_ug_w12_7045_stage1 : buildCMid 60 60 28 250 (nmin (190 + 1) 60) 0 = cML_ug_w12_7045_stage1 := by decide +kernel
private theorem rl_ug_w12_7045_stage1 : buildRInf 35 957 200 1 = rIL_ug_w12_7045_stage1 := by decide +kernel
private theorem ug_w12_7045_stage1_0 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 284 0 0 = (248752, 9411100) := by decide +kernel
private theorem ug_w12_7045_stage1_1 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 258 248752 9411100 = (1682964, 67409007) := by decide +kernel
private theorem ug_w12_7045_stage1_2 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 232 1682964 67409007 = (4377546, 198377375) := by decide +kernel
private theorem ug_w12_7045_stage1_3 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 206 4377546 198377375 = (6562443, 358001905) := by decide +kernel
private theorem ug_w12_7045_stage1_4 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 180 6562443 358001905 = (8100408, 510264795) := by decide +kernel
private theorem ug_w12_7045_stage1_5 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 154 8100408 510264795 = (8991441, 621525329) := by decide +kernel
private theorem ug_w12_7045_stage1_6 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 128 8991441 621525329 = (9268757, 663182596) := by decide +kernel
private theorem ug_w12_7045_stage1_7 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 102 9268757 663182596 = (9274287, 664155821) := by decide +kernel
private theorem ug_w12_7045_stage1_8 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 76 9274287 664155821 = (9274287, 664155821) := by decide +kernel
private theorem ug_w12_7045_stage1_9 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 50 9274287 664155821 = (9274287, 664155821) := by decide +kernel
private theorem ug_w12_7045_stage1_10 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 26 24 9274287 664155821 = (9274287, 664155821) := by decide +kernel
private theorem ug_w12_7045_stage1_11 : pluckerChunk 190 60 60 28 250 35 30 cML_ug_w12_7045_stage1 rIL_ug_w12_7045_stage1 957 24 0 9274287 664155821 = (9274287, 664155821) := by decide +kernel
private theorem ug_w12_7045_stage1 : pluckerUGFast 190 60 60 28 250 35 = (9274287, 664155821) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage1 root_ug_w12_7045_stage1 cm_ug_w12_7045_stage1 rl_ug_w12_7045_stage1
  rw [show 60 + 250 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_0]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_1]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_2]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_3]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_4]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_5]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_6]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_7]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_8]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_9]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage1_10]
  exact ug_w12_7045_stage1_11
private def cML_other_w12_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_other_w12_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952]
private theorem cMF_other_w12_7045_stage1 : cFastB 60 60 28 250 60 60 = 957 := by decide +kernel
private theorem root_other_w12_7045_stage1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem cm_other_w12_7045_stage1 : buildCMid 60 60 28 250 (nmin (190 + 1) 60) 0 = cML_other_w12_7045_stage1 := by decide +kernel
private theorem rl_other_w12_7045_stage1 : buildRInf 13 957 200 1 = rIL_other_w12_7045_stage1 := by decide +kernel
private theorem other_w12_7045_stage1_0 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 284 0 0 = (286790, 4540080) := by decide +kernel
private theorem other_w12_7045_stage1_1 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 258 286790 4540080 = (1963530, 35425473) := by decide +kernel
private theorem other_w12_7045_stage1_2 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 232 1963530 35425473 = (5210819, 118074349) := by decide +kernel
private theorem other_w12_7045_stage1_3 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 206 5210819 118074349 = (8014068, 252769935) := by decide +kernel
private theorem other_w12_7045_stage1_4 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 180 8014068 252769935 = (10171119, 412223515) := by decide +kernel
private theorem other_w12_7045_stage1_5 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 154 10171119 412223515 = (11681238, 562867463) := by decide +kernel
private theorem other_w12_7045_stage1_6 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 128 11681238 562867463 = (12544464, 671066274) := by decide +kernel
private theorem other_w12_7045_stage1_7 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 102 12544464 671066274 = (12814524, 711605069) := by decide +kernel
private theorem other_w12_7045_stage1_8 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 76 12814524 711605069 = (12824504, 713340364) := by decide +kernel
private theorem other_w12_7045_stage1_9 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 50 12824504 713340364 = (12824504, 713340364) := by decide +kernel
private theorem other_w12_7045_stage1_10 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 26 24 12824504 713340364 = (12824504, 713340364) := by decide +kernel
private theorem other_w12_7045_stage1_11 : pluckerChunk 190 60 60 28 250 13 30 cML_other_w12_7045_stage1 rIL_other_w12_7045_stage1 957 24 0 12824504 713340364 = (12824504, 713340364) := by decide +kernel
private theorem other_w12_7045_stage1 : pluckerUGFast 190 60 60 28 250 13 = (12824504, 713340364) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage1 root_other_w12_7045_stage1 cm_other_w12_7045_stage1 rl_other_w12_7045_stage1
  rw [show 60 + 250 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_0]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_1]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_2]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_3]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_4]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_5]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_6]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_7]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_8]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_9]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage1_10]
  exact other_w12_7045_stage1_11
theorem w12_7045_stage1 : skewCheck 1481 1760 25000 13 ⟨140,190,60,60,28,35,176⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage1 rank_w12_7045_stage1 other_w12_7045_stage1 ug_w12_7045_stage1 (by decide +kernel)

private theorem stats_w12_7045_stage2 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem rank_w12_7045_stage2_0 : triRankChunk 134 57 57 26 70 114 0 = 463879 := by decide +kernel
private theorem rank_w12_7045_stage2_1 : triRankChunk 134 57 57 26 70 44 463879 = 3811140 := by decide +kernel
private theorem rank_w12_7045_stage2_2 : triRankChunk 134 57 57 26 44 0 3811140 = 5229525 := by decide +kernel
private theorem rank_w12_7045_stage2 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage2_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage2_1]
  exact rank_w12_7045_stage2_2
private def cML_ug_w12_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w12_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem cMF_ug_w12_7045_stage2 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_ug_w12_7045_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w12_7045_stage2 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_ug_w12_7045_stage2 := by decide +kernel
private theorem rl_ug_w12_7045_stage2 : buildRInf 28 864 200 1 = rIL_ug_w12_7045_stage2 := by decide +kernel
private theorem ug_w12_7045_stage2_0 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 271 0 0 = (248752, 7669836) := by decide +kernel
private theorem ug_w12_7045_stage2_1 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 245 248752 7669836 = (1682964, 55628259) := by decide +kernel
private theorem ug_w12_7045_stage2_2 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 219 1682964 55628259 = (4160483, 163048890) := by decide +kernel
private theorem ug_w12_7045_stage2_3 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 193 4160483 163048890 = (6107129, 296708000) := by decide +kernel
private theorem ug_w12_7045_stage2_4 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 167 6107129 296708000 = (7469711, 425585086) := by decide +kernel
private theorem ug_w12_7045_stage2_5 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 141 7469711 425585086 = (8248229, 519308568) := by decide +kernel
private theorem ug_w12_7045_stage2_6 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 115 8248229 519308568 = (8475898, 552422597) := by decide +kernel
private theorem ug_w12_7045_stage2_7 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 89 8475898 552422597 = (8478730, 552907970) := by decide +kernel
private theorem ug_w12_7045_stage2_8 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 63 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w12_7045_stage2_9 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 37 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w12_7045_stage2_10 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 26 11 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w12_7045_stage2_11 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w12_7045_stage2 rIL_ug_w12_7045_stage2 864 11 0 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w12_7045_stage2 : pluckerUGFast 183 57 57 26 240 28 = (8478730, 552907970) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage2 root_ug_w12_7045_stage2 cm_ug_w12_7045_stage2 rl_ug_w12_7045_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage2_10]
  exact ug_w12_7045_stage2_11
private def cML_other_w12_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w12_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841]
private theorem cMF_other_w12_7045_stage2 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_other_w12_7045_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w12_7045_stage2 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_other_w12_7045_stage2 := by decide +kernel
private theorem rl_other_w12_7045_stage2 : buildRInf 14 864 200 1 = rIL_other_w12_7045_stage2 := by decide +kernel
private theorem other_w12_7045_stage2_0 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 271 0 0 = (272958, 4594302) := by decide +kernel
private theorem other_w12_7045_stage2_1 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 245 272958 4594302 = (1861506, 35453643) := by decide +kernel
private theorem other_w12_7045_stage2_2 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 219 1861506 35453643 = (4672311, 114931134) := by decide +kernel
private theorem other_w12_7045_stage2_3 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 193 4672311 114931134 = (6978756, 236079139) := by decide +kernel
private theorem other_w12_7045_stage2_4 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 167 6978756 236079139 = (8701152, 371154131) := by decide +kernel
private theorem other_w12_7045_stage2_5 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 141 8701152 371154131 = (9839484, 489786099) := by decide +kernel
private theorem other_w12_7045_stage2_6 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 115 9839484 489786099 = (10395537, 561845251) := by decide +kernel
private theorem other_w12_7045_stage2_7 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 89 10395537 561845251 = (10493596, 576895103) := by decide +kernel
private theorem other_w12_7045_stage2_8 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 63 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w12_7045_stage2_9 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 37 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w12_7045_stage2_10 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 26 11 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w12_7045_stage2_11 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w12_7045_stage2 rIL_other_w12_7045_stage2 864 11 0 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w12_7045_stage2 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage2 root_other_w12_7045_stage2 cm_other_w12_7045_stage2 rl_other_w12_7045_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage2_10]
  exact other_w12_7045_stage2_11
theorem w12_7045_stage2 : skewCheck 1481 1760 25000 14 ⟨134,183,57,57,26,28,167⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage2 rank_w12_7045_stage2 other_w12_7045_stage2 ug_w12_7045_stage2 (by decide +kernel)

private theorem stats_w12_7045_stage3 : triStatsFast 174 55 55 26 = (119475, 11982195, 4245705) := by decide +kernel
private theorem rank_w12_7045_stage3_0 : triRankChunk 128 55 55 26 70 105 0 = 479725 := by decide +kernel
private theorem rank_w12_7045_stage3_1 : triRankChunk 128 55 55 26 70 35 479725 = 3678145 := by decide +kernel
private theorem rank_w12_7045_stage3_2 : triRankChunk 128 55 55 26 35 0 3678145 = 4459755 := by decide +kernel
private theorem rank_w12_7045_stage3 : triRankFastB 128 174 55 55 26 = 4459755 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage3_0]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage3_1]
  exact rank_w12_7045_stage3_2
private def cML_ug_w12_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_ug_w12_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772]
private theorem cMF_ug_w12_7045_stage3 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem root_ug_w12_7045_stage3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_ug_w12_7045_stage3 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_ug_w12_7045_stage3 := by decide +kernel
private theorem rl_ug_w12_7045_stage3 : buildRInf 23 810 200 1 = rIL_ug_w12_7045_stage3 := by decide +kernel
private theorem ug_w12_7045_stage3_0 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 258 0 0 = (241836, 6247548) := by decide +kernel
private theorem ug_w12_7045_stage3_1 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 232 241836 6247548 = (1631952, 45786651) := by decide +kernel
private theorem ug_w12_7045_stage3_2 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 206 1631952 45786651 = (3887499, 134919667) := by decide +kernel
private theorem ug_w12_7045_stage3_3 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 180 3887499 134919667 = (5616473, 247571440) := by decide +kernel
private theorem ug_w12_7045_stage3_4 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 154 5616473 247571440 = (6797887, 355128201) := by decide +kernel
private theorem ug_w12_7045_stage3_5 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 128 6797887 355128201 = (7431780, 429120379) := by decide +kernel
private theorem ug_w12_7045_stage3_6 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 102 7431780 429120379 = (7575629, 449427349) := by decide +kernel
private theorem ug_w12_7045_stage3_7 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 76 7575629 449427349 = (7575783, 449453385) := by decide +kernel
private theorem ug_w12_7045_stage3_8 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 50 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w12_7045_stage3_9 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 26 24 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w12_7045_stage3_10 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w12_7045_stage3 rIL_ug_w12_7045_stage3 810 24 0 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w12_7045_stage3 : pluckerUGFast 174 55 55 26 229 23 = (7575783, 449453385) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage3 root_ug_w12_7045_stage3 cm_ug_w12_7045_stage3 rl_ug_w12_7045_stage3
  rw [show 55 + 229 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_0]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_1]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_2]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_3]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_4]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_5]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_6]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_7]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_8]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage3_9]
  exact ug_w12_7045_stage3_10
private def cML_other_w12_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_other_w12_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796]
private theorem cMF_other_w12_7045_stage3 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem root_other_w12_7045_stage3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_other_w12_7045_stage3 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_other_w12_7045_stage3 := by decide +kernel
private theorem rl_other_w12_7045_stage3 : buildRInf 15 810 200 1 = rIL_other_w12_7045_stage3 := by decide +kernel
private theorem other_w12_7045_stage3_0 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 258 0 0 = (255668, 4559260) := by decide +kernel
private theorem other_w12_7045_stage3_1 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 232 255668 4559260 = (1733976, 34768419) := by decide +kernel
private theorem other_w12_7045_stage3_2 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 206 1733976 34768419 = (4174243, 109671394) := by decide +kernel
private theorem other_w12_7045_stage3_3 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 180 4174243 109671394 = (6099283, 217019999) := by decide +kernel
private theorem other_w12_7045_stage3_4 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 154 6099283 217019999 = (7476763, 329469024) := by decide +kernel
private theorem other_w12_7045_stage3_5 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 128 7476763 329469024 = (8306683, 418545349) := by decide +kernel
private theorem other_w12_7045_stage3_6 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 102 8306683 418545349 = (8606407, 458181655) := by decide +kernel
private theorem other_w12_7045_stage3_7 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 76 8606407 458181655 = (8622563, 460696780) := by decide +kernel
private theorem other_w12_7045_stage3_8 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 50 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w12_7045_stage3_9 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 26 24 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w12_7045_stage3_10 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w12_7045_stage3 rIL_other_w12_7045_stage3 810 24 0 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w12_7045_stage3 : pluckerUGFast 174 55 55 26 229 15 = (8622563, 460696780) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage3 root_other_w12_7045_stage3 cm_other_w12_7045_stage3 rl_other_w12_7045_stage3
  rw [show 55 + 229 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_0]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_1]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_2]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_3]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_4]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_5]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_6]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_7]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_8]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage3_9]
  exact other_w12_7045_stage3_10
theorem w12_7045_stage3 : skewCheck 1481 1760 25000 15 ⟨128,174,55,55,26,23,165⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage3 rank_w12_7045_stage3 other_w12_7045_stage3 ug_w12_7045_stage3 (by decide +kernel)

private theorem stats_w12_7045_stage4 : triStatsFast 187 58 58 26 = (141669, 15232833, 5294376) := by decide +kernel
private theorem rank_w12_7045_stage4_0 : triRankChunk 137 58 58 26 70 118 0 = 465860 := by decide +kernel
private theorem rank_w12_7045_stage4_1 : triRankChunk 137 58 58 26 70 48 465860 = 3882823 := by decide +kernel
private theorem rank_w12_7045_stage4_2 : triRankChunk 137 58 58 26 48 0 3882823 = 5645298 := by decide +kernel
private theorem rank_w12_7045_stage4 : triRankFastB 137 187 58 58 26 = 5645298 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage4_0]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage4_1]
  exact rank_w12_7045_stage4_2
private def cML_ug_w12_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_ug_w12_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883]
private theorem cMF_ug_w12_7045_stage4 : cFastB 58 58 26 245 58 58 = 891 := by decide +kernel
private theorem root_ug_w12_7045_stage4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_ug_w12_7045_stage4 : buildCMid 58 58 26 245 (nmin (187 + 1) 58) 0 = cML_ug_w12_7045_stage4 := by decide +kernel
private theorem rl_ug_w12_7045_stage4 : buildRInf 26 891 200 1 = rIL_ug_w12_7045_stage4 := by decide +kernel
private theorem ug_w12_7045_stage4_0 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 277 0 0 = (259126, 7471246) := by decide +kernel
private theorem ug_w12_7045_stage4_1 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 251 259126 7471246 = (1759482, 54632067) := by decide +kernel
private theorem ug_w12_7045_stage4_2 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 225 1759482 54632067 = (4439355, 163763483) := by decide +kernel
private theorem ug_w12_7045_stage4_3 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 199 4439355 163763483 = (6595626, 305563817) := by decide +kernel
private theorem ug_w12_7045_stage4_4 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 173 6595626 305563817 = (8149581, 448061783) := by decide +kernel
private theorem ug_w12_7045_stage4_5 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 147 8149581 448061783 = (9101220, 559936949) := by decide +kernel
private theorem ug_w12_7045_stage4_6 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 121 9101220 559936949 = (9462698, 611626836) := by decide +kernel
private theorem ug_w12_7045_stage4_7 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 95 9462698 611626836 = (9482739, 614981608) := by decide +kernel
private theorem ug_w12_7045_stage4_8 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 69 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w12_7045_stage4_9 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 43 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w12_7045_stage4_10 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 26 17 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w12_7045_stage4_11 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w12_7045_stage4 rIL_ug_w12_7045_stage4 891 17 0 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w12_7045_stage4 : pluckerUGFast 187 58 58 26 245 26 = (9482739, 614981608) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage4 root_ug_w12_7045_stage4 cm_ug_w12_7045_stage4 rl_ug_w12_7045_stage4
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage4_10]
  exact ug_w12_7045_stage4_11
private def cML_other_w12_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_other_w12_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867]
private theorem cMF_other_w12_7045_stage4 : cFastB 58 58 26 245 58 58 = 891 := by decide +kernel
private theorem root_other_w12_7045_stage4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_other_w12_7045_stage4 : buildCMid 58 58 26 245 (nmin (187 + 1) 58) 0 = cML_other_w12_7045_stage4 := by decide +kernel
private theorem rl_other_w12_7045_stage4 : buildRInf 21 891 200 1 = rIL_other_w12_7045_stage4 := by decide +kernel
private theorem other_w12_7045_stage4_0 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 277 0 0 = (267771, 6381486) := by decide +kernel
private theorem other_w12_7045_stage4_1 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 251 267771 6381486 = (1823247, 47490612) := by decide +kernel
private theorem other_w12_7045_stage4_2 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 225 1823247 47490612 = (4621679, 146777169) := by decide +kernel
private theorem other_w12_7045_stage4_3 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 199 4621679 146777169 = (6903114, 284424653) := by decide +kernel
private theorem other_w12_7045_stage4_4 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 173 6903114 284424653 = (8582233, 429278297) := by decide +kernel
private theorem other_w12_7045_stage4_5 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 147 8582233 429278297 = (9659036, 550017669) := by decide +kernel
private theorem other_w12_7045_stage4_6 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 121 9659036 550017669 = (10137619, 615891400) := by decide +kernel
private theorem other_w12_7045_stage4_7 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 95 10137619 615891400 = (10191809, 624650921) := by decide +kernel
private theorem other_w12_7045_stage4_8 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 69 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w12_7045_stage4_9 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 43 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w12_7045_stage4_10 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 26 17 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w12_7045_stage4_11 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w12_7045_stage4 rIL_other_w12_7045_stage4 891 17 0 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w12_7045_stage4 : pluckerUGFast 187 58 58 26 245 21 = (10191809, 624650921) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage4 root_other_w12_7045_stage4 cm_other_w12_7045_stage4 rl_other_w12_7045_stage4
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage4_10]
  exact other_w12_7045_stage4_11
theorem w12_7045_stage4 : skewCheck 1481 1760 25000 21 ⟨137,187,58,58,26,26,213⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage4 rank_w12_7045_stage4 other_w12_7045_stage4 ug_w12_7045_stage4 (by decide +kernel)

private theorem stats_w12_7045_stage5 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w12_7045_stage5_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem rank_w12_7045_stage5_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem rank_w12_7045_stage5_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
private theorem rank_w12_7045_stage5 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage5_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage5_1]
  exact rank_w12_7045_stage5_2
private def cML_ug_w12_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w12_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841]
private theorem cMF_ug_w12_7045_stage5 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_ug_w12_7045_stage5 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w12_7045_stage5 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_ug_w12_7045_stage5 := by decide +kernel
private theorem rl_ug_w12_7045_stage5 : buildRInf 22 864 200 1 = rIL_ug_w12_7045_stage5 := by decide +kernel
private theorem ug_w12_7045_stage5_0 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 272 0 0 = (260855, 6477645) := by decide +kernel
private theorem ug_w12_7045_stage5_1 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 246 260855 6477645 = (1772235, 47938083) := by decide +kernel
private theorem ug_w12_7045_stage5_2 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 220 1772235 47938083 = (4408937, 145878740) := by decide +kernel
private theorem ug_w12_7045_stage5_3 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 194 4408937 145878740 = (6519955, 277457902) := by decide +kernel
private theorem ug_w12_7045_stage5_4 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 168 6519955 277457902 = (8046909, 412218320) := by decide +kernel
private theorem ug_w12_7045_stage5_5 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 142 8046909 412218320 = (8989799, 519788666) := by decide +kernel
private theorem ug_w12_7045_stage5_6 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 116 8989799 519788666 = (9358625, 571216429) := by decide +kernel
private theorem ug_w12_7045_stage5_7 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 90 9358625 571216429 = (9382748, 575160309) := by decide +kernel
private theorem ug_w12_7045_stage5_8 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 64 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w12_7045_stage5_9 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 38 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w12_7045_stage5_10 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 26 12 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w12_7045_stage5_11 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w12_7045_stage5 rIL_ug_w12_7045_stage5 864 12 0 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w12_7045_stage5 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage5 root_ug_w12_7045_stage5 cm_ug_w12_7045_stage5 rl_ug_w12_7045_stage5
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage5_10]
  exact ug_w12_7045_stage5_11
private def cML_other_w12_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w12_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_other_w12_7045_stage5 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_other_w12_7045_stage5 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w12_7045_stage5 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_other_w12_7045_stage5 := by decide +kernel
private theorem rl_other_w12_7045_stage5 : buildRInf 21 864 200 1 = rIL_other_w12_7045_stage5 := by decide +kernel
private theorem other_w12_7045_stage5_0 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem other_w12_7045_stage5_1 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem other_w12_7045_stage5_2 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem other_w12_7045_stage5_3 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem other_w12_7045_stage5_4 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem other_w12_7045_stage5_5 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem other_w12_7045_stage5_6 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem other_w12_7045_stage5_7 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem other_w12_7045_stage5_8 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w12_7045_stage5_9 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w12_7045_stage5_10 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w12_7045_stage5_11 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w12_7045_stage5 rIL_other_w12_7045_stage5 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w12_7045_stage5 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage5 root_other_w12_7045_stage5 cm_other_w12_7045_stage5 rl_other_w12_7045_stage5
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage5_10]
  exact other_w12_7045_stage5_11
theorem w12_7045_stage5 : skewCheck 1481 1760 25000 21 ⟨135,184,57,57,26,22,188⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage5 rank_w12_7045_stage5 other_w12_7045_stage5 ug_w12_7045_stage5 (by decide +kernel)

private theorem stats_w12_7045_stage6 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem rank_w12_7045_stage6_0 : triRankChunk 138 58 58 23 70 119 0 = 452072 := by decide +kernel
private theorem rank_w12_7045_stage6_1 : triRankChunk 138 58 58 23 70 49 452072 = 3770340 := by decide +kernel
private theorem rank_w12_7045_stage6_2 : triRankChunk 138 58 58 23 49 0 3770340 = 5571375 := by decide +kernel
private theorem rank_w12_7045_stage6 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage6_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage6_1]
  exact rank_w12_7045_stage6_2
private def cML_ug_w12_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w12_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_ug_w12_7045_stage6 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_ug_w12_7045_stage6 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w12_7045_stage6 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_ug_w12_7045_stage6 := by decide +kernel
private theorem rl_ug_w12_7045_stage6 : buildRInf 23 864 200 1 = rIL_ug_w12_7045_stage6 := by decide +kernel
private theorem ug_w12_7045_stage6_0 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem ug_w12_7045_stage6_1 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem ug_w12_7045_stage6_2 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem ug_w12_7045_stage6_3 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem ug_w12_7045_stage6_4 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem ug_w12_7045_stage6_5 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem ug_w12_7045_stage6_6 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem ug_w12_7045_stage6_7 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem ug_w12_7045_stage6_8 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w12_7045_stage6_9 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w12_7045_stage6_10 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w12_7045_stage6_11 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w12_7045_stage6 rIL_ug_w12_7045_stage6 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w12_7045_stage6 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage6 root_ug_w12_7045_stage6 cm_ug_w12_7045_stage6 rl_ug_w12_7045_stage6
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage6_10]
  exact ug_w12_7045_stage6_11
private def cML_other_w12_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w12_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_other_w12_7045_stage6 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_other_w12_7045_stage6 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w12_7045_stage6 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_other_w12_7045_stage6 := by decide +kernel
private theorem rl_other_w12_7045_stage6 : buildRInf 23 864 200 1 = rIL_other_w12_7045_stage6 := by decide +kernel
private theorem other_w12_7045_stage6_0 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem other_w12_7045_stage6_1 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem other_w12_7045_stage6_2 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem other_w12_7045_stage6_3 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem other_w12_7045_stage6_4 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem other_w12_7045_stage6_5 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem other_w12_7045_stage6_6 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem other_w12_7045_stage6_7 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem other_w12_7045_stage6_8 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w12_7045_stage6_9 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w12_7045_stage6_10 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w12_7045_stage6_11 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w12_7045_stage6 rIL_other_w12_7045_stage6 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w12_7045_stage6 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage6 root_other_w12_7045_stage6 cm_other_w12_7045_stage6 rl_other_w12_7045_stage6
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage6_10]
  exact other_w12_7045_stage6_11
theorem w12_7045_stage6 : skewCheck 1481 1760 25000 23 ⟨138,188,58,58,23,23,231⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage6 rank_w12_7045_stage6 other_w12_7045_stage6 ug_w12_7045_stage6 (by decide +kernel)

private theorem stats_w12_7045_stage7 : triStatsFast 183 55 55 22 = (122383, 12825973, 4285314) := by decide +kernel
private theorem rank_w12_7045_stage7_0 : triRankChunk 134 55 55 22 70 114 0 = 404877 := by decide +kernel
private theorem rank_w12_7045_stage7_1 : triRankChunk 134 55 55 22 70 44 404877 = 3442117 := by decide +kernel
private theorem rank_w12_7045_stage7_2 : triRankChunk 134 55 55 22 44 0 3442117 = 4796151 := by decide +kernel
private theorem rank_w12_7045_stage7 : triRankFastB 134 183 55 55 22 = 4796151 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage7_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage7_1]
  exact rank_w12_7045_stage7_2
private def cML_ug_w12_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_ug_w12_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762]
private theorem cMF_ug_w12_7045_stage7 : cFastB 55 55 22 238 55 55 = 782 := by decide +kernel
private theorem root_ug_w12_7045_stage7 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_ug_w12_7045_stage7 : buildCMid 55 55 22 238 (nmin (183 + 1) 55) 0 = cML_ug_w12_7045_stage7 := by decide +kernel
private theorem rl_ug_w12_7045_stage7 : buildRInf 22 782 200 1 = rIL_ug_w12_7045_stage7 := by decide +kernel
private theorem ug_w12_7045_stage7_0 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 267 0 0 = (259126, 6434742) := by decide +kernel
private theorem ug_w12_7045_stage7_1 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 241 259126 6434742 = (1754585, 47516960) := by decide +kernel
private theorem ug_w12_7045_stage7_2 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 215 1754585 47516960 = (4129030, 139907914) := by decide +kernel
private theorem ug_w12_7045_stage7_3 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 189 4129030 139907914 = (5994686, 260339147) := by decide +kernel
private theorem ug_w12_7045_stage7_4 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 163 5994686 260339147 = (7331710, 381309152) := by decide +kernel
private theorem ug_w12_7045_stage7_5 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 137 7331710 381309152 = (8140102, 475329065) := by decide +kernel
private theorem ug_w12_7045_stage7_6 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 111 8140102 475329065 = (8432017, 516656636) := by decide +kernel
private theorem ug_w12_7045_stage7_7 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 85 8432017 516656636 = (8444311, 518695821) := by decide +kernel
private theorem ug_w12_7045_stage7_8 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 59 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem ug_w12_7045_stage7_9 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 33 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem ug_w12_7045_stage7_10 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 26 7 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem ug_w12_7045_stage7_11 : pluckerChunk 183 55 55 22 238 22 27 cML_ug_w12_7045_stage7 rIL_ug_w12_7045_stage7 782 7 0 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem ug_w12_7045_stage7 : pluckerUGFast 183 55 55 22 238 22 = (8444311, 518695821) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage7 root_ug_w12_7045_stage7 cm_ug_w12_7045_stage7 rl_ug_w12_7045_stage7
  rw [show 55 + 238 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_0]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_1]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_2]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_3]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_4]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_5]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_6]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_7]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_8]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_9]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage7_10]
  exact ug_w12_7045_stage7_11
private def cML_other_w12_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_other_w12_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762]
private theorem cMF_other_w12_7045_stage7 : cFastB 55 55 22 238 55 55 = 782 := by decide +kernel
private theorem root_other_w12_7045_stage7 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_other_w12_7045_stage7 : buildCMid 55 55 22 238 (nmin (183 + 1) 55) 0 = cML_other_w12_7045_stage7 := by decide +kernel
private theorem rl_other_w12_7045_stage7 : buildRInf 22 782 200 1 = rIL_other_w12_7045_stage7 := by decide +kernel
private theorem other_w12_7045_stage7_0 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 267 0 0 = (259126, 6434742) := by decide +kernel
private theorem other_w12_7045_stage7_1 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 241 259126 6434742 = (1754585, 47516960) := by decide +kernel
private theorem other_w12_7045_stage7_2 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 215 1754585 47516960 = (4129030, 139907914) := by decide +kernel
private theorem other_w12_7045_stage7_3 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 189 4129030 139907914 = (5994686, 260339147) := by decide +kernel
private theorem other_w12_7045_stage7_4 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 163 5994686 260339147 = (7331710, 381309152) := by decide +kernel
private theorem other_w12_7045_stage7_5 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 137 7331710 381309152 = (8140102, 475329065) := by decide +kernel
private theorem other_w12_7045_stage7_6 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 111 8140102 475329065 = (8432017, 516656636) := by decide +kernel
private theorem other_w12_7045_stage7_7 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 85 8432017 516656636 = (8444311, 518695821) := by decide +kernel
private theorem other_w12_7045_stage7_8 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 59 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem other_w12_7045_stage7_9 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 33 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem other_w12_7045_stage7_10 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 26 7 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem other_w12_7045_stage7_11 : pluckerChunk 183 55 55 22 238 22 27 cML_other_w12_7045_stage7 rIL_other_w12_7045_stage7 782 7 0 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem other_w12_7045_stage7 : pluckerUGFast 183 55 55 22 238 22 = (8444311, 518695821) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage7 root_other_w12_7045_stage7 cm_other_w12_7045_stage7 rl_other_w12_7045_stage7
  rw [show 55 + 238 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_0]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_1]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_2]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_3]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_4]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_5]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_6]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_7]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_8]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_9]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage7_10]
  exact other_w12_7045_stage7_11
theorem w12_7045_stage7 : skewCheck 1481 1760 25000 22 ⟨134,183,55,55,22,22,247⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage7 rank_w12_7045_stage7 other_w12_7045_stage7 ug_w12_7045_stage7 (by decide +kernel)

private theorem stats_w12_7045_stage8 : triStatsFast 173 53 53 22 = (108560, 10781296, 3677332) := by decide +kernel
private theorem rank_w12_7045_stage8_0 : triRankChunk 127 53 53 22 70 104 0 = 421283 := by decide +kernel
private theorem rank_w12_7045_stage8_1 : triRankChunk 127 53 53 22 70 34 421283 = 3331033 := by decide +kernel
private theorem rank_w12_7045_stage8_2 : triRankChunk 127 53 53 22 34 0 3331033 = 4033122 := by decide +kernel
private theorem rank_w12_7045_stage8 : triRankFastB 127 173 53 53 22 = 4033122 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 70 + 104 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage8_0]
  rw [show 104 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage8_1]
  exact rank_w12_7045_stage8_2
private def cML_ug_w12_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_ug_w12_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem cMF_ug_w12_7045_stage8 : cFastB 53 53 22 226 53 53 = 736 := by decide +kernel
private theorem root_ug_w12_7045_stage8 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem cm_ug_w12_7045_stage8 : buildCMid 53 53 22 226 (nmin (173 + 1) 53) 0 = cML_ug_w12_7045_stage8 := by decide +kernel
private theorem rl_ug_w12_7045_stage8 : buildRInf 17 736 200 1 = rIL_ug_w12_7045_stage8 := by decide +kernel
private theorem ug_w12_7045_stage8_0 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 253 0 0 = (250481, 4967822) := by decide +kernel
private theorem ug_w12_7045_stage8_1 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 227 250481 4967822 = (1690990, 37344865) := by decide +kernel
private theorem ug_w12_7045_stage8_2 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 201 1690990 37344865 = (3840865, 112274132) := by decide +kernel
private theorem ug_w12_7045_stage8_3 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 175 3840865 112274132 = (5499145, 212689122) := by decide +kernel
private theorem ug_w12_7045_stage8_4 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 149 5499145 212689122 = (6659889, 313012176) := by decide +kernel
private theorem ug_w12_7045_stage8_5 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 123 6659889 313012176 = (7323097, 387371366) := by decide +kernel
private theorem ug_w12_7045_stage8_6 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 97 7323097 387371366 = (7517120, 413915308) := by decide +kernel
private theorem ug_w12_7045_stage8_7 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 71 7517120 413915308 = (7520110, 414397920) := by decide +kernel
private theorem ug_w12_7045_stage8_8 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 45 7520110 414397920 = (7520110, 414397920) := by decide +kernel
private theorem ug_w12_7045_stage8_9 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 26 19 7520110 414397920 = (7520110, 414397920) := by decide +kernel
private theorem ug_w12_7045_stage8_10 : pluckerChunk 173 53 53 22 226 17 27 cML_ug_w12_7045_stage8 rIL_ug_w12_7045_stage8 736 19 0 7520110 414397920 = (7520110, 414397920) := by decide +kernel
private theorem ug_w12_7045_stage8 : pluckerUGFast 173 53 53 22 226 17 = (7520110, 414397920) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage8 root_ug_w12_7045_stage8 cm_ug_w12_7045_stage8 rl_ug_w12_7045_stage8
  rw [show 53 + 226 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_0]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_1]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_2]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_3]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_4]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_5]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_6]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_7]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_8]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage8_9]
  exact ug_w12_7045_stage8_10
private def cML_other_w12_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_other_w12_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_other_w12_7045_stage8 : cFastB 53 53 22 226 53 53 = 736 := by decide +kernel
private theorem root_other_w12_7045_stage8 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem cm_other_w12_7045_stage8 : buildCMid 53 53 22 226 (nmin (173 + 1) 53) 0 = cML_other_w12_7045_stage8 := by decide +kernel
private theorem rl_other_w12_7045_stage8 : buildRInf 22 736 200 1 = rIL_other_w12_7045_stage8 := by decide +kernel
private theorem other_w12_7045_stage8_0 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 253 0 0 = (241836, 6005712) := by decide +kernel
private theorem other_w12_7045_stage8_1 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 227 241836 6005712 = (1627395, 44082670) := by decide +kernel
private theorem other_w12_7045_stage8_2 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 201 1627395 44082670 = (3673002, 126534509) := by decide +kernel
private theorem other_w12_7045_stage8_3 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 175 3673002 126534509 = (5224188, 229200397) := by decide +kernel
private theorem other_w12_7045_stage8_4 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 149 5224188 229200397 = (6277838, 326205461) := by decide +kernel
private theorem other_w12_7045_stage8_5 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 123 6277838 326205461 = (6833991, 391681270) := by decide +kernel
private theorem other_w12_7045_stage8_6 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 97 6833991 391681270 = (6950040, 408153602) := by decide +kernel
private theorem other_w12_7045_stage8_7 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 71 6950040 408153602 = (6950053, 408155827) := by decide +kernel
private theorem other_w12_7045_stage8_8 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 45 6950053 408155827 = (6950053, 408155827) := by decide +kernel
private theorem other_w12_7045_stage8_9 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 26 19 6950053 408155827 = (6950053, 408155827) := by decide +kernel
private theorem other_w12_7045_stage8_10 : pluckerChunk 173 53 53 22 226 22 27 cML_other_w12_7045_stage8 rIL_other_w12_7045_stage8 736 19 0 6950053 408155827 = (6950053, 408155827) := by decide +kernel
private theorem other_w12_7045_stage8 : pluckerUGFast 173 53 53 22 226 22 = (6950053, 408155827) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage8 root_other_w12_7045_stage8 cm_other_w12_7045_stage8 rl_other_w12_7045_stage8
  rw [show 53 + 226 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_0]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_1]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_2]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_3]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_4]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_5]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_6]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_7]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_8]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage8_9]
  exact other_w12_7045_stage8_10
theorem w12_7045_stage8 : skewCheck 1481 1760 25000 22 ⟨127,173,53,53,22,17,205⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage8 rank_w12_7045_stage8 other_w12_7045_stage8 ug_w12_7045_stage8 (by decide +kernel)

private theorem stats_w12_7045_stage9 : triStatsFast 153 47 47 19 = (75690, 6649700, 2264320) := by decide +kernel
private theorem rank_w12_7045_stage9_0 : triRankChunk 112 47 47 19 70 84 0 = 378066 := by decide +kernel
private theorem rank_w12_7045_stage9_1 : triRankChunk 112 47 47 19 70 14 378066 = 2414701 := by decide +kernel
private theorem rank_w12_7045_stage9_2 : triRankChunk 112 47 47 19 14 0 2414701 = 2471961 := by decide +kernel
private theorem rank_w12_7045_stage9 : triRankFastB 112 153 47 47 19 = 2471961 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage9_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w12_7045_stage9_1]
  exact rank_w12_7045_stage9_2
private def cML_ug_w12_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_ug_w12_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem cMF_ug_w12_7045_stage9 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem root_ug_w12_7045_stage9 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_ug_w12_7045_stage9 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_ug_w12_7045_stage9 := by decide +kernel
private theorem rl_ug_w12_7045_stage9 : buildRInf 14 580 200 1 = rIL_ug_w12_7045_stage9 := by decide +kernel
private theorem ug_w12_7045_stage9_0 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 221 0 0 = (221088, 3722172) := by decide +kernel
private theorem ug_w12_7045_stage9_1 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 195 221088 3722172 = (1431519, 27908757) := by decide +kernel
private theorem ug_w12_7045_stage9_2 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 169 1431519 27908757 = (2839974, 79695335) := by decide +kernel
private theorem ug_w12_7045_stage9_3 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 143 2839974 79695335 = (3856964, 143340085) := by decide +kernel
private theorem ug_w12_7045_stage9_4 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 117 3856964 143340085 = (4481874, 198507795) := by decide +kernel
private theorem ug_w12_7045_stage9_5 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 91 4481874 198507795 = (4719923, 225433763) := by decide +kernel
private theorem ug_w12_7045_stage9_6 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 65 4719923 225433763 = (4732334, 227121769) := by decide +kernel
private theorem ug_w12_7045_stage9_7 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 39 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem ug_w12_7045_stage9_8 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 26 13 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem ug_w12_7045_stage9_9 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w12_7045_stage9 rIL_ug_w12_7045_stage9 580 13 0 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem ug_w12_7045_stage9 : pluckerUGFast 153 47 47 19 200 14 = (4732334, 227121769) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_7045_stage9 root_ug_w12_7045_stage9 cm_ug_w12_7045_stage9 rl_ug_w12_7045_stage9
  rw [show 47 + 200 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_7045_stage9_8]
  exact ug_w12_7045_stage9_9
private def cML_other_w12_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_other_w12_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem cMF_other_w12_7045_stage9 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem root_other_w12_7045_stage9 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_other_w12_7045_stage9 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_other_w12_7045_stage9 := by decide +kernel
private theorem rl_other_w12_7045_stage9 : buildRInf 19 580 200 1 = rIL_other_w12_7045_stage9 := by decide +kernel
private theorem other_w12_7045_stage9_0 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 221 0 0 = (212443, 4639032) := by decide +kernel
private theorem other_w12_7045_stage9_1 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 195 212443 4639032 = (1369221, 33600695) := by decide +kernel
private theorem other_w12_7045_stage9_2 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 169 1369221 33600695 = (2692116, 89769738) := by decide +kernel
private theorem other_w12_7045_stage9_3 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 143 2692116 89769738 = (3622942, 153368520) := by decide +kernel
private theorem other_w12_7045_stage9_4 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 117 3622942 153368520 = (4161688, 204009734) := by decide +kernel
private theorem other_w12_7045_stage9_5 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 91 4161688 204009734 = (4322994, 223116817) := by decide +kernel
private theorem other_w12_7045_stage9_6 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 65 4322994 223116817 = (4324726, 223364588) := by decide +kernel
private theorem other_w12_7045_stage9_7 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 39 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem other_w12_7045_stage9_8 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 26 13 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem other_w12_7045_stage9_9 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w12_7045_stage9 rIL_other_w12_7045_stage9 580 13 0 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem other_w12_7045_stage9 : pluckerUGFast 153 47 47 19 200 19 = (4324726, 223364588) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_7045_stage9 root_other_w12_7045_stage9 cm_other_w12_7045_stage9 rl_other_w12_7045_stage9
  rw [show 47 + 200 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w12_7045_stage9_8]
  exact other_w12_7045_stage9_9
theorem w12_7045_stage9 : skewCheck 1481 1760 25000 19 ⟨112,153,47,47,19,14,238⟩ = true :=
  skewCheck_of_vals stats_w12_7045_stage9 rank_w12_7045_stage9 other_w12_7045_stage9 ug_w12_7045_stage9 (by decide +kernel)

theorem w12_7045_window_dimensions : windowCheck win704512 = true :=
  windowCheck_of_rows (W := win704512) (by decide) (by decide) (by decide) w12_7045_row0 w12_7045_row0 w12_7045_row0 w12_7045_row0 w12_7045_row0 w12_7045_row0 w12_7045_row6 w12_7045_row6 w12_7045_row6 w12_7045_row9 w12_7045_row10 w12_7045_row10

#print axioms w12_7045_window_dimensions

end Koala7000.MiddleBanks
