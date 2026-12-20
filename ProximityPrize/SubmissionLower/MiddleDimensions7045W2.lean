import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704502 : WindowCert :=
  { lo := 161, hi := 180
    ones := ![
    ⟨190,258,84,84,41,22,25008⟩,
    ⟨190,258,84,84,41,22,25008⟩,
    ⟨190,258,84,84,41,22,25008⟩,
    ⟨190,258,84,84,41,22,25008⟩,
    ⟨190,258,84,84,41,22,25008⟩,
    ⟨190,258,84,84,41,22,25008⟩,
    ⟨244,332,108,108,50,18,111⟩,
    ⟨202,275,88,88,41,6,192⟩,
    ⟨300,408,132,132,61,9,80⟩,
    ⟨284,387,127,127,59,2,76⟩]
    h0 := ⟨161,219,71,71,33,6,174⟩
    h1 := ⟨161,219,71,71,33,6,174⟩
    mI := 0
    skI := ⟨161,340,112,112,54,1,15⟩
    mT := 0
    skT := ⟨161,340,112,112,54,1,10⟩
    mU := 0
    skU := ⟨161,340,112,112,54,1,10⟩
  }

private theorem stats_w2_7045_row0 : triStatsFast 258 84 84 41 = (401016, 59867654, 21816011) := by decide +kernel
private theorem rank_w2_7045_row0_0 : triRankChunk 190 84 84 41 70 189 0 = 757406 := by decide +kernel
private theorem rank_w2_7045_row0_1 : triRankChunk 190 84 84 41 70 119 757406 = 6144445 := by decide +kernel
private theorem rank_w2_7045_row0_2 : triRankChunk 190 84 84 41 70 49 6144445 = 18892355 := by decide +kernel
private theorem rank_w2_7045_row0_3 : triRankChunk 190 84 84 41 49 0 18892355 = 22082346 := by decide +kernel
private theorem rank_w2_7045_row0 : triRankFastB 190 258 84 84 41 = 22082346 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 70 + 189 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row0_0]
  rw [show 189 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row0_1]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row0_2]
  exact rank_w2_7045_row0_3
private def cML_ug_w2_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1028, 1068, 1107, 1145, 1182, 1218, 1253, 1287, 1320, 1352, 1383, 1413, 1442, 1470, 1497, 1523, 1548, 1572, 1595, 1617, 1638, 1658, 1677, 1695, 1712, 1728, 1743, 1757, 1770, 1782, 1793, 1803, 1812, 1820, 1827, 1833, 1838, 1842, 1845, 1847]
private def rIL_ug_w2_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047, 1090, 1133, 1177, 1221, 1266, 1311, 1357, 1403, 1450, 1497, 1545, 1593, 1642, 1691, 1741, 1791, 1842]
private theorem cMF_ug_w2_7045_row0 : cFastB 84 84 41 342 84 84 = 1848 := by decide +kernel
private theorem root_ug_w2_7045_row0 : Nat.sqrt 1848 = 42 := by decide +kernel
private theorem cm_ug_w2_7045_row0 : buildCMid 84 84 41 342 (nmin (258 + 1) 84) 0 = cML_ug_w2_7045_row0 := by decide +kernel
private theorem rl_ug_w2_7045_row0 : buildRInf 22 1848 200 1 = rIL_ug_w2_7045_row0 := by decide +kernel
private theorem ug_w2_7045_row0_0 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 400 0 0 = (388801, 9652467) := by decide +kernel
private theorem ug_w2_7045_row0_1 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 374 388801 9652467 = (2715957, 73389939) := by decide +kernel
private theorem ug_w2_7045_row0_2 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 348 2715957 73389939 = (8416109, 246217395) := by decide +kernel
private theorem ug_w2_7045_row0_3 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 322 8416109 246217395 = (16852908, 572846066) := by decide +kernel
private theorem ug_w2_7045_row0_4 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 296 16852908 572846066 = (24281423, 1036435156) := by decide +kernel
private theorem ug_w2_7045_row0_5 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 270 24281423 1036435156 = (30462481, 1582599658) := by decide +kernel
private theorem ug_w2_7045_row0_6 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 244 30462481 1582599658 = (35394291, 2146611912) := by decide +kernel
private theorem ug_w2_7045_row0_7 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 218 35394291 2146611912 = (39076853, 2663511022) := by decide +kernel
private theorem ug_w2_7045_row0_8 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 192 39076853 2663511022 = (41510167, 3068336071) := by decide +kernel
private theorem ug_w2_7045_row0_9 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 166 41510167 3068336071 = (42714969, 3300125486) := by decide +kernel
private theorem ug_w2_7045_row0_10 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 140 42714969 3300125486 = (42995925, 3361522229) := by decide +kernel
private theorem ug_w2_7045_row0_11 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 114 42995925 3361522229 = (42998903, 3362255226) := by decide +kernel
private theorem ug_w2_7045_row0_12 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 88 42998903 3362255226 = (42998903, 3362255226) := by decide +kernel
private theorem ug_w2_7045_row0_13 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 62 42998903 3362255226 = (42998903, 3362255226) := by decide +kernel
private theorem ug_w2_7045_row0_14 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 36 42998903 3362255226 = (42998903, 3362255226) := by decide +kernel
private theorem ug_w2_7045_row0_15 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 26 10 42998903 3362255226 = (42998903, 3362255226) := by decide +kernel
private theorem ug_w2_7045_row0_16 : pluckerChunk 258 84 84 41 342 22 42 cML_ug_w2_7045_row0 rIL_ug_w2_7045_row0 1848 10 0 42998903 3362255226 = (42998903, 3362255226) := by decide +kernel
private theorem ug_w2_7045_row0 : pluckerUGFast 258 84 84 41 342 22 = (42998903, 3362255226) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_7045_row0 root_ug_w2_7045_row0 cm_ug_w2_7045_row0 rl_ug_w2_7045_row0
  rw [show 84 + 342 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_0]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_1]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_2]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_3]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_4]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_5]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_6]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_7]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_8]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_9]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_10]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_11]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_12]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_13]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_14]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row0_15]
  exact ug_w2_7045_row0_16
private theorem w2_7045_row0 : rowCheck 161 180 1 ⟨190,258,84,84,41,22,25008⟩ = true :=
  rowCheck_of_vals stats_w2_7045_row0 rank_w2_7045_row0 ug_w2_7045_row0 (by decide +kernel)

private theorem stats_w2_7045_row6 : triStatsFast 332 108 108 50 = (839511, 161263343, 58630909) := by decide +kernel
private theorem rank_w2_7045_row6_0 : triRankChunk 244 108 108 50 70 263 0 = 940692 := by decide +kernel
private theorem rank_w2_7045_row6_1 : triRankChunk 244 108 108 50 70 193 940692 = 7614153 := by decide +kernel
private theorem rank_w2_7045_row6_2 : triRankChunk 244 108 108 50 70 123 7614153 = 25995973 := by decide +kernel
private theorem rank_w2_7045_row6_3 : triRankChunk 244 108 108 50 70 53 25995973 = 53769723 := by decide +kernel
private theorem rank_w2_7045_row6_4 : triRankChunk 244 108 108 50 53 0 53769723 = 59147129 := by decide +kernel
private theorem rank_w2_7045_row6 : triRankFastB 244 332 108 108 50 = 59147129 := by
  apply triRankFastB_of_chunk
  rw [show 332 + 1 = 70 + 263 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row6_0]
  rw [show 263 = 70 + 193 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row6_1]
  rw [show 193 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row6_2]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row6_3]
  exact rank_w2_7045_row6_4
private def cML_ug_w2_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_ug_w2_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087, 1127, 1168, 1209, 1251, 1293, 1336, 1379, 1423, 1467, 1512, 1557, 1603, 1649, 1696, 1743, 1791, 1839, 1888, 1937, 1987, 2037, 2088, 2139, 2191, 2243, 2296, 2349, 2403, 2457, 2512, 2567, 2623, 2679, 2736, 2793, 2851, 2909, 2968]
private theorem cMF_ug_w2_7045_row6 : cFastB 108 108 50 440 108 108 = 3009 := by decide +kernel
private theorem root_ug_w2_7045_row6 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem cm_ug_w2_7045_row6 : buildCMid 108 108 50 440 (nmin (332 + 1) 108) 0 = cML_ug_w2_7045_row6 := by decide +kernel
private theorem rl_ug_w2_7045_row6 : buildRInf 18 3009 200 1 = rIL_ug_w2_7045_row6 := by decide +kernel
private theorem ug_w2_7045_row6_0 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 522 0 0 = (523663, 10904249) := by decide +kernel
private theorem ug_w2_7045_row6_1 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 496 523663 10904249 = (3710691, 85374807) := by decide +kernel
private theorem ug_w2_7045_row6_2 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 470 3710691 85374807 = (11681189, 294612937) := by decide +kernel
private theorem ug_w2_7045_row6_3 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 444 11681189 294612937 = (26135527, 717721286) := by decide +kernel
private theorem ug_w2_7045_row6_4 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 418 26135527 717721286 = (44931518, 1426333386) := by decide +kernel
private theorem ug_w2_7045_row6_5 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 392 44931518 1426333386 = (62165815, 2439330139) := by decide +kernel
private theorem ug_w2_7045_row6_6 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 366 62165815 2439330139 = (77448032, 3716623599) := by decide +kernel
private theorem ug_w2_7045_row6_7 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 340 77448032 3716623599 = (90698347, 5167963801) := by decide +kernel
private theorem ug_w2_7045_row6_8 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 314 90698347 5167963801 = (101914578, 6687924763) := by decide +kernel
private theorem ug_w2_7045_row6_9 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 288 101914578 6687924763 = (111096725, 8170734117) := by decide +kernel
private theorem ug_w2_7045_row6_10 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 262 111096725 8170734117 = (118244788, 9510619495) := by decide +kernel
private theorem ug_w2_7045_row6_11 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 236 118244788 9510619495 = (123358767, 10601808528) := by decide +kernel
private theorem ug_w2_7045_row6_12 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 210 123358767 10601808528 = (126459363, 11343596293) := by decide +kernel
private theorem ug_w2_7045_row6_13 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 184 126459363 11343596293 = (127834178, 11708388688) := by decide +kernel
private theorem ug_w2_7045_row6_14 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 158 127834178 11708388688 = (128126210, 11793702095) := by decide +kernel
private theorem ug_w2_7045_row6_15 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 132 128126210 11793702095 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w2_7045_row6_16 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 106 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w2_7045_row6_17 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 80 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w2_7045_row6_18 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 54 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w2_7045_row6_19 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 28 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w2_7045_row6_20 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 26 2 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w2_7045_row6_21 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w2_7045_row6 rIL_ug_w2_7045_row6 3009 2 0 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w2_7045_row6 : pluckerUGFast 332 108 108 50 440 18 = (128127994, 11794275827) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_7045_row6 root_ug_w2_7045_row6 cm_ug_w2_7045_row6 rl_ug_w2_7045_row6
  rw [show 108 + 440 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_0]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_1]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_2]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_3]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_4]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_5]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_6]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_7]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_8]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_9]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_10]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_11]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_12]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_13]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_14]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_15]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_16]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_17]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_18]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_19]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row6_20]
  exact ug_w2_7045_row6_21
private theorem w2_7045_row6 : rowCheck 161 180 1 ⟨244,332,108,108,50,18,111⟩ = true :=
  rowCheck_of_vals stats_w2_7045_row6 rank_w2_7045_row6 ug_w2_7045_row6 (by decide +kernel)

private theorem stats_w2_7045_row7 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem rank_w2_7045_row7_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem rank_w2_7045_row7_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem rank_w2_7045_row7_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem rank_w2_7045_row7_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
private theorem rank_w2_7045_row7 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row7_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row7_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row7_2]
  exact rank_w2_7045_row7_3
private def cML_ug_w2_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w2_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem cMF_ug_w2_7045_row7 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_ug_w2_7045_row7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w2_7045_row7 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_ug_w2_7045_row7 := by decide +kernel
private theorem rl_ug_w2_7045_row7 : buildRInf 6 2016 200 1 = rIL_ug_w2_7045_row7 := by decide +kernel
private theorem ug_w2_7045_row7_0 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 425 0 0 = (445858, 3934538) := by decide +kernel
private theorem ug_w2_7045_row7_1 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 399 445858 3934538 = (3136806, 34551195) := by decide +kernel
private theorem ug_w2_7045_row7_2 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 373 3136806 34551195 = (9797489, 129700774) := by decide +kernel
private theorem ug_w2_7045_row7_3 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 347 9797489 129700774 = (20524157, 335592143) := by decide +kernel
private theorem ug_w2_7045_row7_4 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 321 20524157 335592143 = (30875622, 692481571) := by decide +kernel
private theorem ug_w2_7045_row7_5 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 295 30875622 692481571 = (40045188, 1212030054) := by decide +kernel
private theorem ug_w2_7045_row7_6 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 269 40045188 1212030054 = (47874111, 1854569160) := by decide +kernel
private theorem ug_w2_7045_row7_7 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 243 47874111 1854569160 = (54340233, 2552604732) := by decide +kernel
private theorem ug_w2_7045_row7_8 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 217 54340233 2552604732 = (59443539, 3235272120) := by decide +kernel
private theorem ug_w2_7045_row7_9 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 191 59443539 3235272120 = (63184029, 3831704892) := by decide +kernel
private theorem ug_w2_7045_row7_10 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 165 63184029 3831704892 = (65566428, 4271977393) := by decide +kernel
private theorem ug_w2_7045_row7_11 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 139 65566428 4271977393 = (66716421, 4513216257) := by decide +kernel
private theorem ug_w2_7045_row7_12 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 113 66716421 4513216257 = (67009922, 4582156252) := by decide +kernel
private theorem ug_w2_7045_row7_13 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 87 67009922 4582156252 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w2_7045_row7_14 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 61 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w2_7045_row7_15 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 35 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w2_7045_row7_16 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 26 9 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w2_7045_row7_17 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w2_7045_row7 rIL_ug_w2_7045_row7 2016 9 0 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w2_7045_row7 : pluckerUGFast 275 88 88 41 363 6 = (67015647, 4583650102) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_7045_row7 root_ug_w2_7045_row7 cm_ug_w2_7045_row7 rl_ug_w2_7045_row7
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row7_16]
  exact ug_w2_7045_row7_17
private theorem w2_7045_row7 : rowCheck 161 180 1 ⟨202,275,88,88,41,6,192⟩ = true :=
  rowCheck_of_vals stats_w2_7045_row7 rank_w2_7045_row7 ug_w2_7045_row7 (by decide +kernel)

private theorem stats_w2_7045_row8 : triStatsFast 408 132 132 61 = (1531152, 361204188, 130777623) := by decide +kernel
private theorem rank_w2_7045_row8_0 : triRankChunk 300 132 132 61 70 339 0 = 1135461 := by decide +kernel
private theorem rank_w2_7045_row8_1 : triRankChunk 300 132 132 61 70 269 1135461 = 9048230 := by decide +kernel
private theorem rank_w2_7045_row8_2 : triRankChunk 300 132 132 61 70 199 9048230 = 31316345 := by decide +kernel
private theorem rank_w2_7045_row8_3 : triRankChunk 300 132 132 61 70 129 31316345 = 73983560 := by decide +kernel
private theorem rank_w2_7045_row8_4 : triRankChunk 300 132 132 61 70 59 73983560 = 123522762 := by decide +kernel
private theorem rank_w2_7045_row8_5 : triRankChunk 300 132 132 61 59 0 123522762 = 132754197 := by decide +kernel
private theorem rank_w2_7045_row8 : triRankFastB 300 408 132 132 61 = 132754197 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row8_4]
  exact rank_w2_7045_row8_5
private def cML_ug_w2_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2511, 2573, 2634, 2694, 2753, 2811, 2868, 2924, 2979, 3033, 3086, 3138, 3189, 3239, 3288, 3336, 3383, 3429, 3474, 3518, 3561, 3603, 3644, 3684, 3723, 3761, 3798, 3834, 3869, 3903, 3936, 3968, 3999, 4029, 4058, 4086, 4113, 4139, 4164, 4188, 4211, 4233, 4254, 4274, 4293, 4311, 4328, 4344, 4359, 4373, 4386, 4398, 4409, 4419, 4428, 4436, 4443, 4449, 4454, 4458, 4461, 4463]
private def rIL_ug_w2_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w2_7045_row8 : cFastB 132 132 61 540 132 132 = 4464 := by decide +kernel
private theorem root_ug_w2_7045_row8 : Nat.sqrt 4464 = 66 := by decide +kernel
private theorem cm_ug_w2_7045_row8 : buildCMid 132 132 61 540 (nmin (408 + 1) 132) 0 = cML_ug_w2_7045_row8 := by decide +kernel
private theorem rl_ug_w2_7045_row8 : buildRInf 9 4464 200 1 = rIL_ug_w2_7045_row8 := by decide +kernel
private theorem ug_w2_7045_row8_0 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w2_7045_row8_1 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w2_7045_row8_2 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w2_7045_row8_3 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w2_7045_row8_4 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 542 34452597 634662015 = (64452180, 1331972990) := by decide +kernel
private theorem ug_w2_7045_row8_5 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 516 64452180 1331972990 = (100715067, 2441677452) := by decide +kernel
private theorem ug_w2_7045_row8_6 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 490 100715067 2441677452 = (135128306, 4047618214) := by decide +kernel
private theorem ug_w2_7045_row8_7 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 464 135128306 4047618214 = (167113896, 6198132695) := by decide +kernel
private theorem ug_w2_7045_row8_8 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 438 167113896 6198132695 = (196294895, 8858052040) := by decide +kernel
private theorem ug_w2_7045_row8_9 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 412 196294895 8858052040 = (222488326, 11917177265) := by decide +kernel
private theorem ug_w2_7045_row8_10 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 386 222488326 11917177265 = (245664128, 15224838609) := by decide +kernel
private theorem ug_w2_7045_row8_11 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 360 245664128 15224838609 = (265822266, 18624123641) := by decide +kernel
private theorem ug_w2_7045_row8_12 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 334 265822266 18624123641 = (282962740, 21958113833) := by decide +kernel
private theorem ug_w2_7045_row8_13 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 308 282962740 21958113833 = (297085550, 25069890657) := by decide +kernel
private theorem ug_w2_7045_row8_14 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 282 297085550 25069890657 = (308190696, 27802535585) := by decide +kernel
private theorem ug_w2_7045_row8_15 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 256 308190696 27802535585 = (316283272, 30000586181) := by decide +kernel
private theorem ug_w2_7045_row8_16 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 230 316283272 30000586181 = (321509311, 31552568784) := by decide +kernel
private theorem ug_w2_7045_row8_17 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 204 321509311 31552568784 = (324294990, 32451173536) := by decide +kernel
private theorem ug_w2_7045_row8_18 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 178 324294990 32451173536 = (325299409, 32802134869) := by decide +kernel
private theorem ug_w2_7045_row8_19 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 152 325299409 32802134869 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w2_7045_row8_20 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 126 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w2_7045_row8_21 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 100 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w2_7045_row8_22 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 74 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w2_7045_row8_23 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 48 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w2_7045_row8_24 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 26 22 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w2_7045_row8_25 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w2_7045_row8 rIL_ug_w2_7045_row8 4464 22 0 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w2_7045_row8 : pluckerUGFast 408 132 132 61 540 9 = (325409222, 32843530170) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_7045_row8 root_ug_w2_7045_row8 cm_ug_w2_7045_row8 rl_ug_w2_7045_row8
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row8_24]
  exact ug_w2_7045_row8_25
private theorem w2_7045_row8 : rowCheck 161 180 1 ⟨300,408,132,132,61,9,80⟩ = true :=
  rowCheck_of_vals stats_w2_7045_row8 rank_w2_7045_row8 ug_w2_7045_row8 (by decide +kernel)

private theorem stats_w2_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w2_7045_row9_0 : triRankChunk 284 127 127 59 70 318 0 = 1131838 := by decide +kernel
private theorem rank_w2_7045_row9_1 : triRankChunk 284 127 127 59 70 248 1131838 = 8918428 := by decide +kernel
private theorem rank_w2_7045_row9_2 : triRankChunk 284 127 127 59 70 178 8918428 = 30639932 := by decide +kernel
private theorem rank_w2_7045_row9_3 : triRankChunk 284 127 127 59 70 108 30639932 = 71422051 := by decide +kernel
private theorem rank_w2_7045_row9_4 : triRankChunk 284 127 127 59 70 38 71422051 = 107176036 := by decide +kernel
private theorem rank_w2_7045_row9_5 : triRankChunk 284 127 127 59 38 0 107176036 = 109707786 := by decide +kernel
private theorem rank_w2_7045_row9 : triRankFastB 284 387 127 127 59 = 109707786 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row9_4]
  exact rank_w2_7045_row9_5
private def cML_ug_w2_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w2_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w2_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w2_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w2_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w2_7045_row9 := by decide +kernel
private theorem rl_ug_w2_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w2_7045_row9 := by decide +kernel
private theorem ug_w2_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w2_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w2_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w2_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w2_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w2_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w2_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w2_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w2_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w2_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w2_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w2_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w2_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w2_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w2_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w2_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w2_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w2_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w2_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w2_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w2_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w2_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w2_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w2_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w2_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w2_7045_row9 rIL_ug_w2_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w2_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_7045_row9 root_ug_w2_7045_row9 cm_ug_w2_7045_row9 rl_ug_w2_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row9_23]
  exact ug_w2_7045_row9_24
private theorem w2_7045_row9 : rowCheck 161 180 1 ⟨284,387,127,127,59,2,76⟩ = true :=
  rowCheck_of_vals stats_w2_7045_row9 rank_w2_7045_row9 ug_w2_7045_row9 (by decide +kernel)

private theorem stats_w2_7045_row10 : triStatsFast 219 71 71 33 = (244647, 30983537, 11218504) := by decide +kernel
private theorem rank_w2_7045_row10_0 : triRankChunk 161 71 71 33 70 150 0 = 629971 := by decide +kernel
private theorem rank_w2_7045_row10_1 : triRankChunk 161 71 71 33 70 80 629971 = 5138216 := by decide +kernel
private theorem rank_w2_7045_row10_2 : triRankChunk 161 71 71 33 70 10 5138216 = 11374051 := by decide +kernel
private theorem rank_w2_7045_row10_3 : triRankChunk 161 71 71 33 10 0 11374051 = 11407986 := by decide +kernel
private theorem rank_w2_7045_row10 : triRankFastB 161 219 71 71 33 = 11407986 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 70 + 150 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row10_0]
  rw [show 150 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row10_1]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_row10_2]
  exact rank_w2_7045_row10_3
private def cML_ug_w2_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_ug_w2_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306]
private theorem cMF_ug_w2_7045_row10 : cFastB 71 71 33 290 71 71 = 1326 := by decide +kernel
private theorem root_ug_w2_7045_row10 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem cm_ug_w2_7045_row10 : buildCMid 71 71 33 290 (nmin (219 + 1) 71) 0 = cML_ug_w2_7045_row10 := by decide +kernel
private theorem rl_ug_w2_7045_row10 : buildRInf 6 1326 200 1 = rIL_ug_w2_7045_row10 := by decide +kernel
private theorem ug_w2_7045_row10_0 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 335 0 0 = (349034, 3081154) := by decide +kernel
private theorem ug_w2_7045_row10_1 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 309 349034 3081154 = (2422638, 26717019) := by decide +kernel
private theorem ug_w2_7045_row10_2 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 283 2422638 26717019 = (7314231, 98808234) := by decide +kernel
private theorem ug_w2_7045_row10_3 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 257 7314231 98808234 = (12730513, 246926217) := by decide +kernel
private theorem ug_w2_7045_row10_4 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 231 12730513 246926217 = (17361758, 477148273) := by decide +kernel
private theorem ug_w2_7045_row10_5 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 205 17361758 477148273 = (21104016, 759020240) := by decide +kernel
private theorem ug_w2_7045_row10_6 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 179 21104016 759020240 = (23949898, 1046802475) := by decide +kernel
private theorem ug_w2_7045_row10_7 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 153 23949898 1046802475 = (25899404, 1293883426) := by decide +kernel
private theorem ug_w2_7045_row10_8 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 127 25899404 1293883426 = (26962869, 1455356916) := by decide +kernel
private theorem ug_w2_7045_row10_9 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 101 26962869 1455356916 = (27302338, 1515211652) := by decide +kernel
private theorem ug_w2_7045_row10_10 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 75 27302338 1515211652 = (27320489, 1518842536) := by decide +kernel
private theorem ug_w2_7045_row10_11 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 49 27320489 1518842536 = (27320489, 1518842536) := by decide +kernel
private theorem ug_w2_7045_row10_12 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 26 23 27320489 1518842536 = (27320489, 1518842536) := by decide +kernel
private theorem ug_w2_7045_row10_13 : pluckerChunk 219 71 71 33 290 6 36 cML_ug_w2_7045_row10 rIL_ug_w2_7045_row10 1326 23 0 27320489 1518842536 = (27320489, 1518842536) := by decide +kernel
private theorem ug_w2_7045_row10 : pluckerUGFast 219 71 71 33 290 6 = (27320489, 1518842536) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_7045_row10 root_ug_w2_7045_row10 cm_ug_w2_7045_row10 rl_ug_w2_7045_row10
  rw [show 71 + 290 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_0]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_1]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_2]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_3]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_4]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_5]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_6]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_7]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_8]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_9]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_10]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_11]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_row10_12]
  exact ug_w2_7045_row10_13
private theorem w2_7045_row10 : rowCheck 161 180 2 ⟨161,219,71,71,33,6,174⟩ = true :=
  rowCheck_of_vals stats_w2_7045_row10 rank_w2_7045_row10 ug_w2_7045_row10 (by decide +kernel)

private theorem stats_w2_7045_stage0 : triStatsFast 223 72 72 36 = (257372, 33173608, 11999988) := by decide +kernel
private theorem rank_w2_7045_stage0_0 : triRankChunk 164 72 72 36 70 154 0 = 636360 := by decide +kernel
private theorem rank_w2_7045_stage0_1 : triRankChunk 164 72 72 36 70 84 636360 = 5215295 := by decide +kernel
private theorem rank_w2_7045_stage0_2 : triRankChunk 164 72 72 36 70 14 5215295 = 12151885 := by decide +kernel
private theorem rank_w2_7045_stage0_3 : triRankChunk 164 72 72 36 14 0 12151885 = 12238265 := by decide +kernel
private theorem rank_w2_7045_stage0 : triRankFastB 164 223 72 72 36 = 12238265 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 70 + 154 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_stage0_0]
  rw [show 154 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_stage0_1]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w2_7045_stage0_2]
  exact rank_w2_7045_stage0_3
private def cML_ug_w2_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_ug_w2_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366]
private theorem cMF_ug_w2_7045_stage0 : cFastB 72 72 36 295 72 72 = 1369 := by decide +kernel
private theorem root_ug_w2_7045_stage0 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem cm_ug_w2_7045_stage0 : buildCMid 72 72 36 295 (nmin (223 + 1) 72) 0 = cML_ug_w2_7045_stage0 := by decide +kernel
private theorem rl_ug_w2_7045_stage0 : buildRInf 14 1369 200 1 = rIL_ug_w2_7045_stage0 := by decide +kernel
private theorem ug_w2_7045_stage0_0 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 341 0 0 = (342118, 5757142) := by decide +kernel
private theorem ug_w2_7045_stage0_1 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 315 342118 5757142 = (2371626, 45130443) := by decide +kernel
private theorem ug_w2_7045_stage0_2 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 289 2371626 45130443 = (7190559, 154813783) := by decide +kernel
private theorem ug_w2_7045_stage0_3 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 263 7190559 154813783 = (12524164, 357976342) := by decide +kernel
private theorem ug_w2_7045_stage0_4 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 237 12524164 357976342 = (16964449, 637735629) := by decide +kernel
private theorem ug_w2_7045_stage0_5 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 211 16964449 637735629 = (20479376, 950340298) := by decide +kernel
private theorem ug_w2_7045_stage0_6 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 185 20479376 950340298 = (23068859, 1247676155) := by decide +kernel
private theorem ug_w2_7045_stage0_7 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 159 23068859 1247676155 = (24732898, 1481620111) := by decide +kernel
private theorem ug_w2_7045_stage0_8 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 133 24732898 1481620111 = (25495412, 1608183251) := by decide +kernel
private theorem ug_w2_7045_stage0_9 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 107 25495412 1608183251 = (25633654, 1634533943) := by decide +kernel
private theorem ug_w2_7045_stage0_10 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 81 25633654 1634533943 = (25633704, 1634544923) := by decide +kernel
private theorem ug_w2_7045_stage0_11 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 55 25633704 1634544923 = (25633704, 1634544923) := by decide +kernel
private theorem ug_w2_7045_stage0_12 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 29 25633704 1634544923 = (25633704, 1634544923) := by decide +kernel
private theorem ug_w2_7045_stage0_13 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 26 3 25633704 1634544923 = (25633704, 1634544923) := by decide +kernel
private theorem ug_w2_7045_stage0_14 : pluckerChunk 223 72 72 36 295 14 37 cML_ug_w2_7045_stage0 rIL_ug_w2_7045_stage0 1369 3 0 25633704 1634544923 = (25633704, 1634544923) := by decide +kernel
private theorem ug_w2_7045_stage0 : pluckerUGFast 223 72 72 36 295 14 = (25633704, 1634544923) := by
  apply pluckerUGFast_of_chunk cMF_ug_w2_7045_stage0 root_ug_w2_7045_stage0 cm_ug_w2_7045_stage0 rl_ug_w2_7045_stage0
  rw [show 72 + 295 = 26 + 341 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_0]
  rw [show 341 = 26 + 315 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_1]
  rw [show 315 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_2]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_3]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_4]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_5]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_6]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_7]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_8]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_9]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_10]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_11]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_12]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w2_7045_stage0_13]
  exact ug_w2_7045_stage0_14
private def cML_other_w2_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_other_w2_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366]
private theorem cMF_other_w2_7045_stage0 : cFastB 72 72 36 295 72 72 = 1369 := by decide +kernel
private theorem root_other_w2_7045_stage0 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem cm_other_w2_7045_stage0 : buildCMid 72 72 36 295 (nmin (223 + 1) 72) 0 = cML_other_w2_7045_stage0 := by decide +kernel
private theorem rl_other_w2_7045_stage0 : buildRInf 36 1369 200 1 = rIL_other_w2_7045_stage0 := by decide +kernel
private theorem other_w2_7045_stage0_0 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 341 0 0 = (304080, 11807340) := by decide +kernel
private theorem other_w2_7045_stage0_1 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 315 304080 11807340 = (2091060, 85811523) := by decide +kernel
private theorem other_w2_7045_stage0_2 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 289 2091060 85811523 = (6275834, 274184999) := by decide +kernel
private theorem other_w2_7045_stage0_3 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 263 6275834 274184999 = (10707643, 555792229) := by decide +kernel
private theorem other_w2_7045_stage0_4 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 237 10707643 555792229 = (14213912, 869812988) := by decide +kernel
private theorem other_w2_7045_stage0_5 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 211 14213912 869812988 = (16794737, 1168114719) := by decide +kernel
private theorem other_w2_7045_stage0_6 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 185 16794737 1168114719 = (18450118, 1402574333) := by decide +kernel
private theorem other_w2_7045_stage0_7 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 159 18450118 1402574333 = (19192210, 1527063700) := by decide +kernel
private theorem other_w2_7045_stage0_8 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 133 19192210 1527063700 = (19288467, 1545663816) := by decide +kernel
private theorem other_w2_7045_stage0_9 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 107 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem other_w2_7045_stage0_10 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 81 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem other_w2_7045_stage0_11 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 55 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem other_w2_7045_stage0_12 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 29 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem other_w2_7045_stage0_13 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 26 3 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem other_w2_7045_stage0_14 : pluckerChunk 223 72 72 36 295 36 37 cML_other_w2_7045_stage0 rIL_other_w2_7045_stage0 1369 3 0 19288467 1545663816 = (19288467, 1545663816) := by decide +kernel
private theorem other_w2_7045_stage0 : pluckerUGFast 223 72 72 36 295 36 = (19288467, 1545663816) := by
  apply pluckerUGFast_of_chunk cMF_other_w2_7045_stage0 root_other_w2_7045_stage0 cm_other_w2_7045_stage0 rl_other_w2_7045_stage0
  rw [show 72 + 295 = 26 + 341 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_0]
  rw [show 341 = 26 + 315 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_1]
  rw [show 315 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_2]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_3]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_4]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_5]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_6]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_7]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_8]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_9]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_10]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_11]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_12]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, other_w2_7045_stage0_13]
  exact other_w2_7045_stage0_14
theorem w2_7045_stage0 : skewCheck 161 180 25000 36 ⟨164,223,72,72,36,14,238⟩ = true :=
  skewCheck_of_vals stats_w2_7045_stage0 rank_w2_7045_stage0 other_w2_7045_stage0 ug_w2_7045_stage0 (by decide +kernel)

theorem w2_7045_window_dimensions : windowCheck win704502 = true :=
  windowCheck_of_rows (W := win704502) (by decide) (by decide) (by decide) w2_7045_row0 w2_7045_row0 w2_7045_row0 w2_7045_row0 w2_7045_row0 w2_7045_row0 w2_7045_row6 w2_7045_row7 w2_7045_row8 w2_7045_row9 w2_7045_row10 w2_7045_row10

#print axioms w2_7045_window_dimensions

end Koala7000.MiddleBanks
