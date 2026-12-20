import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704507 : WindowCert :=
  { lo := 391, hi := 500
    ones := ![
    ⟨203,276,89,89,41,10,7482⟩,
    ⟨203,276,89,89,41,10,7482⟩,
    ⟨203,276,89,89,41,10,7482⟩,
    ⟨203,276,89,89,41,10,7482⟩,
    ⟨203,276,89,89,41,10,7482⟩,
    ⟨203,276,89,89,41,10,7482⟩,
    ⟨244,332,108,108,50,18,704⟩,
    ⟨202,275,88,88,41,6,1165⟩,
    ⟨300,408,132,132,62,11,279⟩,
    ⟨285,387,127,127,59,2,221⟩]
    h0 := ⟨141,192,62,62,29,6,189⟩
    h1 := ⟨141,192,62,62,29,6,189⟩
    mI := 0
    skI := ⟨141,265,86,86,42,6,7⟩
    mT := 0
    skT := ⟨141,265,86,86,42,6,6⟩
    mU := 0
    skU := ⟨141,265,86,86,42,6,6⟩
  }

private theorem stats_w7_7045_row0 : triStatsFast 276 89 89 41 = (478485, 76320244, 27518288) := by decide +kernel
private theorem rank_w7_7045_row0_0 : triRankChunk 203 89 89 41 70 207 0 = 764262 := by decide +kernel
private theorem rank_w7_7045_row0_1 : triRankChunk 203 89 89 41 70 137 764262 = 6317470 := by decide +kernel
private theorem rank_w7_7045_row0_2 : triRankChunk 203 89 89 41 70 67 6317470 = 20679872 := by decide +kernel
private theorem rank_w7_7045_row0_3 : triRankChunk 203 89 89 41 67 0 20679872 = 28143051 := by decide +kernel
private theorem rank_w7_7045_row0 : triRankFastB 203 276 89 89 41 = 28143051 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row0_0]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row0_1]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row0_2]
  exact rank_w7_7045_row0_3
private def cML_ug_w7_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_ug_w7_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044]
private theorem cMF_ug_w7_7045_row0 : cFastB 89 89 41 365 89 89 = 2058 := by decide +kernel
private theorem root_ug_w7_7045_row0 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem cm_ug_w7_7045_row0 : buildCMid 89 89 41 365 (nmin (276 + 1) 89) 0 = cML_ug_w7_7045_row0 := by decide +kernel
private theorem rl_ug_w7_7045_row0 : buildRInf 10 2058 200 1 = rIL_ug_w7_7045_row0 := by decide +kernel
private theorem ug_w7_7045_row0_0 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 428 0 0 = (440671, 5651505) := by decide +kernel
private theorem ug_w7_7045_row0_1 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 402 440671 5651505 = (3098547, 46525695) := by decide +kernel
private theorem ug_w7_7045_row0_2 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 376 3098547 46525695 = (9671909, 166739217) := by decide +kernel
private theorem ug_w7_7045_row0_3 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 350 9671909 166739217 = (20356211, 416474164) := by decide +kernel
private theorem ug_w7_7045_row0_4 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 324 20356211 416474164 = (30636003, 831353510) := by decide +kernel
private theorem ug_w7_7045_row0_5 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 298 30636003 831353510 = (39644697, 1406314295) := by decide +kernel
private theorem ug_w7_7045_row0_6 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 272 39644697 1406314295 = (47270029, 2089382590) := by decide +kernel
private theorem ug_w7_7045_row0_7 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 246 47270029 2089382590 = (53504153, 2809340881) := by decide +kernel
private theorem ug_w7_7045_row0_8 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 220 53504153 2809340881 = (58347069, 3493846352) := by decide +kernel
private theorem ug_w7_7045_row0_9 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 194 58347069 3493846352 = (61798777, 4070556187) := by decide +kernel
private theorem ug_w7_7045_row0_10 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 168 61798777 4070556187 = (63868947, 4469102926) := by decide +kernel
private theorem ug_w7_7045_row0_11 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 142 63868947 4469102926 = (64742365, 4659313290) := by decide +kernel
private theorem ug_w7_7045_row0_12 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 116 64742365 4659313290 = (64890604, 4695323287) := by decide +kernel
private theorem ug_w7_7045_row0_13 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 90 64890604 4695323287 = (64890618, 4695327124) := by decide +kernel
private theorem ug_w7_7045_row0_14 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 64 64890618 4695327124 = (64890618, 4695327124) := by decide +kernel
private theorem ug_w7_7045_row0_15 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 38 64890618 4695327124 = (64890618, 4695327124) := by decide +kernel
private theorem ug_w7_7045_row0_16 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 26 12 64890618 4695327124 = (64890618, 4695327124) := by decide +kernel
private theorem ug_w7_7045_row0_17 : pluckerChunk 276 89 89 41 365 10 45 cML_ug_w7_7045_row0 rIL_ug_w7_7045_row0 2058 12 0 64890618 4695327124 = (64890618, 4695327124) := by decide +kernel
private theorem ug_w7_7045_row0 : pluckerUGFast 276 89 89 41 365 10 = (64890618, 4695327124) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_7045_row0 root_ug_w7_7045_row0 cm_ug_w7_7045_row0 rl_ug_w7_7045_row0
  rw [show 89 + 365 = 26 + 428 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_0]
  rw [show 428 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_1]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_2]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_3]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_4]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_5]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_6]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_7]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_8]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_9]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_10]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_11]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_12]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_13]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_14]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_15]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row0_16]
  exact ug_w7_7045_row0_17
private theorem w7_7045_row0 : rowCheck 391 500 1 ⟨203,276,89,89,41,10,7482⟩ = true :=
  rowCheck_of_vals stats_w7_7045_row0 rank_w7_7045_row0 ug_w7_7045_row0 (by decide +kernel)

private theorem stats_w7_7045_row6 : triStatsFast 332 108 108 50 = (839511, 161263343, 58630909) := by decide +kernel
private theorem rank_w7_7045_row6_0 : triRankChunk 244 108 108 50 70 263 0 = 940692 := by decide +kernel
private theorem rank_w7_7045_row6_1 : triRankChunk 244 108 108 50 70 193 940692 = 7614153 := by decide +kernel
private theorem rank_w7_7045_row6_2 : triRankChunk 244 108 108 50 70 123 7614153 = 25995973 := by decide +kernel
private theorem rank_w7_7045_row6_3 : triRankChunk 244 108 108 50 70 53 25995973 = 53769723 := by decide +kernel
private theorem rank_w7_7045_row6_4 : triRankChunk 244 108 108 50 53 0 53769723 = 59147129 := by decide +kernel
private theorem rank_w7_7045_row6 : triRankFastB 244 332 108 108 50 = 59147129 := by
  apply triRankFastB_of_chunk
  rw [show 332 + 1 = 70 + 263 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row6_0]
  rw [show 263 = 70 + 193 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row6_1]
  rw [show 193 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row6_2]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row6_3]
  exact rank_w7_7045_row6_4
private def cML_ug_w7_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_ug_w7_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087, 1127, 1168, 1209, 1251, 1293, 1336, 1379, 1423, 1467, 1512, 1557, 1603, 1649, 1696, 1743, 1791, 1839, 1888, 1937, 1987, 2037, 2088, 2139, 2191, 2243, 2296, 2349, 2403, 2457, 2512, 2567, 2623, 2679, 2736, 2793, 2851, 2909, 2968]
private theorem cMF_ug_w7_7045_row6 : cFastB 108 108 50 440 108 108 = 3009 := by decide +kernel
private theorem root_ug_w7_7045_row6 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem cm_ug_w7_7045_row6 : buildCMid 108 108 50 440 (nmin (332 + 1) 108) 0 = cML_ug_w7_7045_row6 := by decide +kernel
private theorem rl_ug_w7_7045_row6 : buildRInf 18 3009 200 1 = rIL_ug_w7_7045_row6 := by decide +kernel
private theorem ug_w7_7045_row6_0 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 522 0 0 = (523663, 10904249) := by decide +kernel
private theorem ug_w7_7045_row6_1 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 496 523663 10904249 = (3710691, 85374807) := by decide +kernel
private theorem ug_w7_7045_row6_2 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 470 3710691 85374807 = (11681189, 294612937) := by decide +kernel
private theorem ug_w7_7045_row6_3 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 444 11681189 294612937 = (26135527, 717721286) := by decide +kernel
private theorem ug_w7_7045_row6_4 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 418 26135527 717721286 = (44931518, 1426333386) := by decide +kernel
private theorem ug_w7_7045_row6_5 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 392 44931518 1426333386 = (62165815, 2439330139) := by decide +kernel
private theorem ug_w7_7045_row6_6 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 366 62165815 2439330139 = (77448032, 3716623599) := by decide +kernel
private theorem ug_w7_7045_row6_7 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 340 77448032 3716623599 = (90698347, 5167963801) := by decide +kernel
private theorem ug_w7_7045_row6_8 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 314 90698347 5167963801 = (101914578, 6687924763) := by decide +kernel
private theorem ug_w7_7045_row6_9 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 288 101914578 6687924763 = (111096725, 8170734117) := by decide +kernel
private theorem ug_w7_7045_row6_10 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 262 111096725 8170734117 = (118244788, 9510619495) := by decide +kernel
private theorem ug_w7_7045_row6_11 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 236 118244788 9510619495 = (123358767, 10601808528) := by decide +kernel
private theorem ug_w7_7045_row6_12 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 210 123358767 10601808528 = (126459363, 11343596293) := by decide +kernel
private theorem ug_w7_7045_row6_13 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 184 126459363 11343596293 = (127834178, 11708388688) := by decide +kernel
private theorem ug_w7_7045_row6_14 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 158 127834178 11708388688 = (128126210, 11793702095) := by decide +kernel
private theorem ug_w7_7045_row6_15 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 132 128126210 11793702095 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w7_7045_row6_16 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 106 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w7_7045_row6_17 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 80 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w7_7045_row6_18 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 54 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w7_7045_row6_19 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 28 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w7_7045_row6_20 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 26 2 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w7_7045_row6_21 : pluckerChunk 332 108 108 50 440 18 54 cML_ug_w7_7045_row6 rIL_ug_w7_7045_row6 3009 2 0 128127994 11794275827 = (128127994, 11794275827) := by decide +kernel
private theorem ug_w7_7045_row6 : pluckerUGFast 332 108 108 50 440 18 = (128127994, 11794275827) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_7045_row6 root_ug_w7_7045_row6 cm_ug_w7_7045_row6 rl_ug_w7_7045_row6
  rw [show 108 + 440 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_0]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_1]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_2]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_3]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_4]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_5]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_6]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_7]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_8]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_9]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_10]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_11]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_12]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_13]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_14]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_15]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_16]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_17]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_18]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_19]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row6_20]
  exact ug_w7_7045_row6_21
private theorem w7_7045_row6 : rowCheck 391 500 1 ⟨244,332,108,108,50,18,704⟩ = true :=
  rowCheck_of_vals stats_w7_7045_row6 rank_w7_7045_row6 ug_w7_7045_row6 (by decide +kernel)

private theorem stats_w7_7045_row7 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem rank_w7_7045_row7_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem rank_w7_7045_row7_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem rank_w7_7045_row7_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem rank_w7_7045_row7_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
private theorem rank_w7_7045_row7 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row7_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row7_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row7_2]
  exact rank_w7_7045_row7_3
private def cML_ug_w7_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w7_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem cMF_ug_w7_7045_row7 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_ug_w7_7045_row7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w7_7045_row7 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_ug_w7_7045_row7 := by decide +kernel
private theorem rl_ug_w7_7045_row7 : buildRInf 6 2016 200 1 = rIL_ug_w7_7045_row7 := by decide +kernel
private theorem ug_w7_7045_row7_0 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 425 0 0 = (445858, 3934538) := by decide +kernel
private theorem ug_w7_7045_row7_1 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 399 445858 3934538 = (3136806, 34551195) := by decide +kernel
private theorem ug_w7_7045_row7_2 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 373 3136806 34551195 = (9797489, 129700774) := by decide +kernel
private theorem ug_w7_7045_row7_3 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 347 9797489 129700774 = (20524157, 335592143) := by decide +kernel
private theorem ug_w7_7045_row7_4 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 321 20524157 335592143 = (30875622, 692481571) := by decide +kernel
private theorem ug_w7_7045_row7_5 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 295 30875622 692481571 = (40045188, 1212030054) := by decide +kernel
private theorem ug_w7_7045_row7_6 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 269 40045188 1212030054 = (47874111, 1854569160) := by decide +kernel
private theorem ug_w7_7045_row7_7 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 243 47874111 1854569160 = (54340233, 2552604732) := by decide +kernel
private theorem ug_w7_7045_row7_8 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 217 54340233 2552604732 = (59443539, 3235272120) := by decide +kernel
private theorem ug_w7_7045_row7_9 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 191 59443539 3235272120 = (63184029, 3831704892) := by decide +kernel
private theorem ug_w7_7045_row7_10 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 165 63184029 3831704892 = (65566428, 4271977393) := by decide +kernel
private theorem ug_w7_7045_row7_11 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 139 65566428 4271977393 = (66716421, 4513216257) := by decide +kernel
private theorem ug_w7_7045_row7_12 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 113 66716421 4513216257 = (67009922, 4582156252) := by decide +kernel
private theorem ug_w7_7045_row7_13 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 87 67009922 4582156252 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w7_7045_row7_14 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 61 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w7_7045_row7_15 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 35 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w7_7045_row7_16 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 26 9 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w7_7045_row7_17 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w7_7045_row7 rIL_ug_w7_7045_row7 2016 9 0 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w7_7045_row7 : pluckerUGFast 275 88 88 41 363 6 = (67015647, 4583650102) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_7045_row7 root_ug_w7_7045_row7 cm_ug_w7_7045_row7 rl_ug_w7_7045_row7
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row7_16]
  exact ug_w7_7045_row7_17
private theorem w7_7045_row7 : rowCheck 391 500 1 ⟨202,275,88,88,41,6,1165⟩ = true :=
  rowCheck_of_vals stats_w7_7045_row7 rank_w7_7045_row7 ug_w7_7045_row7 (by decide +kernel)

private theorem stats_w7_7045_row8 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w7_7045_row8_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w7_7045_row8_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w7_7045_row8_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w7_7045_row8_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w7_7045_row8_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w7_7045_row8_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w7_7045_row8 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row8_4]
  exact rank_w7_7045_row8_5
private def cML_ug_w7_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w7_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584, 3646, 3708, 3771, 3834, 3898, 3962, 4027, 4092, 4158, 4224, 4291, 4358, 4426]
private theorem cMF_ug_w7_7045_row8 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w7_7045_row8 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w7_7045_row8 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w7_7045_row8 := by decide +kernel
private theorem rl_ug_w7_7045_row8 : buildRInf 11 4473 200 1 = rIL_ug_w7_7045_row8 := by decide +kernel
private theorem ug_w7_7045_row8_0 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 646 0 0 = (667170, 9220980) := by decide +kernel
private theorem ug_w7_7045_row8_1 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 620 667170 9220980 = (4769190, 76303833) := by decide +kernel
private theorem ug_w7_7045_row8_2 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 594 4769190 76303833 = (15155569, 275844187) := by decide +kernel
private theorem ug_w7_7045_row8_3 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 568 15155569 275844187 = (34256921, 699595495) := by decide +kernel
private theorem ug_w7_7045_row8_4 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 542 34256921 699595495 = (64080482, 1452393785) := by decide +kernel
private theorem ug_w7_7045_row8_5 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 516 64080482 1452393785 = (100150445, 2638158972) := by decide +kernel
private theorem ug_w7_7045_row8_6 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 490 100150445 2638158972 = (134267640, 4336997360) := by decide +kernel
private theorem ug_w7_7045_row8_7 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 464 134267640 4336997360 = (165868281, 6584093771) := by decide +kernel
private theorem ug_w7_7045_row8_8 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 438 165868281 6584093771 = (194614107, 9327654865) := by decide +kernel
private theorem ug_w7_7045_row8_9 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 412 194614107 9327654865 = (220352690, 12447759021) := by decide +kernel
private theorem ug_w7_7045_row8_10 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 386 220352690 12447759021 = (243067525, 15790506481) := by decide +kernel
private theorem ug_w7_7045_row8_11 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 360 243067525 15790506481 = (262758612, 19198662349) := by decide +kernel
private theorem ug_w7_7045_row8_12 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 334 262758612 19198662349 = (279425951, 22514991729) := by decide +kernel
private theorem ug_w7_7045_row8_13 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 308 279425951 22514991729 = (293069542, 25582259725) := by decide +kernel
private theorem ug_w7_7045_row8_14 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 282 293069542 25582259725 = (303689385, 28243231441) := by decide +kernel
private theorem ug_w7_7045_row8_15 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 256 303689385 28243231441 = (311293499, 30342998955) := by decide +kernel
private theorem ug_w7_7045_row8_16 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 230 311293499 30342998955 = (316061756, 31780962117) := by decide +kernel
private theorem ug_w7_7045_row8_17 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 204 316061756 31780962117 = (318472801, 32570282609) := by decide +kernel
private theorem ug_w7_7045_row8_18 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 178 318472801 32570282609 = (319238462, 32841784947) := by decide +kernel
private theorem ug_w7_7045_row8_19 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 152 319238462 32841784947 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w7_7045_row8_20 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 126 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w7_7045_row8_21 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 100 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w7_7045_row8_22 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 74 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w7_7045_row8_23 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 48 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w7_7045_row8_24 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 26 22 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w7_7045_row8_25 : pluckerChunk 408 132 132 62 540 11 66 cML_ug_w7_7045_row8 rIL_ug_w7_7045_row8 4473 22 0 319289750 32861399672 = (319289750, 32861399672) := by decide +kernel
private theorem ug_w7_7045_row8 : pluckerUGFast 408 132 132 62 540 11 = (319289750, 32861399672) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_7045_row8 root_ug_w7_7045_row8 cm_ug_w7_7045_row8 rl_ug_w7_7045_row8
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row8_24]
  exact ug_w7_7045_row8_25
private theorem w7_7045_row8 : rowCheck 391 500 1 ⟨300,408,132,132,62,11,279⟩ = true :=
  rowCheck_of_vals stats_w7_7045_row8 rank_w7_7045_row8 ug_w7_7045_row8 (by decide +kernel)

private theorem stats_w7_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w7_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w7_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w7_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w7_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w7_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w7_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w7_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row9_4]
  exact rank_w7_7045_row9_5
private def cML_ug_w7_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w7_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w7_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w7_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w7_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w7_7045_row9 := by decide +kernel
private theorem rl_ug_w7_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w7_7045_row9 := by decide +kernel
private theorem ug_w7_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w7_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w7_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w7_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w7_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w7_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w7_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w7_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w7_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w7_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w7_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w7_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w7_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w7_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w7_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w7_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w7_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w7_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w7_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w7_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w7_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w7_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w7_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w7_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w7_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w7_7045_row9 rIL_ug_w7_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w7_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_7045_row9 root_ug_w7_7045_row9 cm_ug_w7_7045_row9 rl_ug_w7_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row9_23]
  exact ug_w7_7045_row9_24
private theorem w7_7045_row9 : rowCheck 391 500 1 ⟨285,387,127,127,59,2,221⟩ = true :=
  rowCheck_of_vals stats_w7_7045_row9 rank_w7_7045_row9 ug_w7_7045_row9 (by decide +kernel)

private theorem stats_w7_7045_row10 : triStatsFast 192 62 62 29 = (165240, 18336965, 6615640) := by decide +kernel
private theorem rank_w7_7045_row10_0 : triRankChunk 141 62 62 29 70 123 0 = 549937 := by decide +kernel
private theorem rank_w7_7045_row10_1 : triRankChunk 141 62 62 29 70 53 549937 = 4414390 := by decide +kernel
private theorem rank_w7_7045_row10_2 : triRankChunk 141 62 62 29 53 0 4414390 = 6748655 := by decide +kernel
private theorem rank_w7_7045_row10 : triRankFastB 141 192 62 62 29 = 6748655 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row10_0]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_row10_1]
  exact rank_w7_7045_row10_2
private def cML_ug_w7_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_ug_w7_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993]
private theorem cMF_ug_w7_7045_row10 : cFastB 62 62 29 254 62 62 = 1020 := by decide +kernel
private theorem root_ug_w7_7045_row10 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem cm_ug_w7_7045_row10 : buildCMid 62 62 29 254 (nmin (192 + 1) 62) 0 = cML_ug_w7_7045_row10 := by decide +kernel
private theorem rl_ug_w7_7045_row10 : buildRInf 6 1020 200 1 = rIL_ug_w7_7045_row10 := by decide +kernel
private theorem ug_w7_7045_row10_0 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 290 0 0 = (302351, 2669701) := by decide +kernel
private theorem ug_w7_7045_row10_1 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 264 302351 2669701 = (2078307, 22939827) := by decide +kernel
private theorem ug_w7_7045_row10_2 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 238 2078307 22939827 = (5723383, 83440001) := by decide +kernel
private theorem ug_w7_7045_row10_3 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 212 5723383 83440001 = (9093328, 200050618) := by decide +kernel
private theorem ug_w7_7045_row10_4 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 186 9093328 200050618 = (11796429, 360785918) := by decide +kernel
private theorem ug_w7_7045_row10_5 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 160 11796429 360785918 = (13810025, 532452218) := by decide +kernel
private theorem ug_w7_7045_row10_6 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 134 13810025 532452218 = (15134101, 679195750) := by decide +kernel
private theorem ug_w7_7045_row10_7 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 108 15134101 679195750 = (15780918, 766979224) := by decide +kernel
private theorem ug_w7_7045_row10_8 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 82 15780918 766979224 = (15922059, 789479075) := by decide +kernel
private theorem ug_w7_7045_row10_9 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 56 15922059 789479075 = (15922648, 789587882) := by decide +kernel
private theorem ug_w7_7045_row10_10 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 30 15922648 789587882 = (15922648, 789587882) := by decide +kernel
private theorem ug_w7_7045_row10_11 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 26 4 15922648 789587882 = (15922648, 789587882) := by decide +kernel
private theorem ug_w7_7045_row10_12 : pluckerChunk 192 62 62 29 254 6 31 cML_ug_w7_7045_row10 rIL_ug_w7_7045_row10 1020 4 0 15922648 789587882 = (15922648, 789587882) := by decide +kernel
private theorem ug_w7_7045_row10 : pluckerUGFast 192 62 62 29 254 6 = (15922648, 789587882) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_7045_row10 root_ug_w7_7045_row10 cm_ug_w7_7045_row10 rl_ug_w7_7045_row10
  rw [show 62 + 254 = 26 + 290 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_0]
  rw [show 290 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_1]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_2]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_3]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_4]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_5]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_6]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_7]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_8]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_9]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_10]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_row10_11]
  exact ug_w7_7045_row10_12
private theorem w7_7045_row10 : rowCheck 391 500 2 ⟨141,192,62,62,29,6,189⟩ = true :=
  rowCheck_of_vals stats_w7_7045_row10 rank_w7_7045_row10 ug_w7_7045_row10 (by decide +kernel)

private theorem stats_w7_7045_stage0 : triStatsFast 230 74 74 36 = (279942, 37198616, 13412944) := by decide +kernel
private theorem rank_w7_7045_stage0_0 : triRankChunk 169 74 74 36 70 161 0 = 641591 := by decide +kernel
private theorem rank_w7_7045_stage0_1 : triRankChunk 169 74 74 36 70 91 641591 = 5312790 := by decide +kernel
private theorem rank_w7_7045_stage0_2 : triRankChunk 169 74 74 36 70 21 5312790 = 13434468 := by decide +kernel
private theorem rank_w7_7045_stage0_3 : triRankChunk 169 74 74 36 21 0 13434468 = 13707202 := by decide +kernel
private theorem rank_w7_7045_stage0 : triRankFastB 169 230 74 74 36 = 13707202 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_stage0_0]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_stage0_1]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w7_7045_stage0_2]
  exact rank_w7_7045_stage0_3
private def cML_ug_w7_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_ug_w7_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904, 951, 999, 1047, 1096, 1145, 1195, 1245, 1296, 1347, 1399]
private theorem cMF_ug_w7_7045_stage0 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem root_ug_w7_7045_stage0 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem cm_ug_w7_7045_stage0 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_ug_w7_7045_stage0 := by decide +kernel
private theorem rl_ug_w7_7045_stage0 : buildRInf 29 1443 200 1 = rIL_ug_w7_7045_stage0 := by decide +kernel
private theorem ug_w7_7045_stage0_0 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 352 0 0 = (328286, 10448864) := by decide +kernel
private theorem ug_w7_7045_stage0_1 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 326 328286 10448864 = (2269602, 77239113) := by decide +kernel
private theorem ug_w7_7045_stage0_2 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 300 2269602 77239113 = (6911307, 251830545) := by decide +kernel
private theorem ug_w7_7045_stage0_3 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 274 6911307 251830545 = (12150287, 536854567) := by decide +kernel
private theorem ug_w7_7045_stage0_4 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 248 12150287 536854567 = (16414196, 879676774) := by decide +kernel
private theorem ug_w7_7045_stage0_5 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 222 16414196 879676774 = (19702637, 1229619289) := by decide +kernel
private theorem ug_w7_7045_stage0_6 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 196 19702637 1229619289 = (22015610, 1535957776) := by decide +kernel
private theorem ug_w7_7045_stage0_7 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 170 22015610 1535957776 = (23353265, 1747986705) := by decide +kernel
private theorem ug_w7_7045_stage0_8 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 144 23353265 1747986705 = (23789267, 1828487998) := by decide +kernel
private theorem ug_w7_7045_stage0_9 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 118 23789267 1828487998 = (23807151, 1832258126) := by decide +kernel
private theorem ug_w7_7045_stage0_10 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 92 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
private theorem ug_w7_7045_stage0_11 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 66 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
private theorem ug_w7_7045_stage0_12 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 40 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
private theorem ug_w7_7045_stage0_13 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 26 14 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
private theorem ug_w7_7045_stage0_14 : pluckerChunk 230 74 74 36 304 29 37 cML_ug_w7_7045_stage0 rIL_ug_w7_7045_stage0 1443 14 0 23807151 1832258126 = (23807151, 1832258126) := by decide +kernel
private theorem ug_w7_7045_stage0 : pluckerUGFast 230 74 74 36 304 29 = (23807151, 1832258126) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_7045_stage0 root_ug_w7_7045_stage0 cm_ug_w7_7045_stage0 rl_ug_w7_7045_stage0
  rw [show 74 + 304 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_0]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_1]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_2]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_3]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_4]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_5]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_6]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_7]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_8]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_9]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_10]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_11]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_12]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_7045_stage0_13]
  exact ug_w7_7045_stage0_14
private def cML_other_w7_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_other_w7_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366, 1424]
private theorem cMF_other_w7_7045_stage0 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem root_other_w7_7045_stage0 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem cm_other_w7_7045_stage0 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_other_w7_7045_stage0 := by decide +kernel
private theorem rl_other_w7_7045_stage0 : buildRInf 36 1443 200 1 = rIL_other_w7_7045_stage0 := by decide +kernel
private theorem other_w7_7045_stage0_0 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 352 0 0 = (316183, 12277103) := by decide +kernel
private theorem other_w7_7045_stage0_1 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 326 316183 12277103 = (2180331, 89468925) := by decide +kernel
private theorem other_w7_7045_stage0_2 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 300 2180331 89468925 = (6619389, 287651416) := by decide +kernel
private theorem other_w7_7045_stage0_3 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 274 6619389 287651416 = (11582900, 594274369) := by decide +kernel
private theorem other_w7_7045_stage0_4 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 248 11582900 594274369 = (15570663, 944412352) := by decide +kernel
private theorem other_w7_7045_stage0_5 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 222 15570663 944412352 = (18582958, 1287311051) := by decide +kernel
private theorem other_w7_7045_stage0_6 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 196 18582958 1287311051 = (20619785, 1572246130) := by decide +kernel
private theorem other_w7_7045_stage0_7 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 170 20619785 1572246130 = (21683545, 1748869470) := by decide +kernel
private theorem other_w7_7045_stage0_8 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 144 21683545 1748869470 = (21927030, 1795645521) := by decide +kernel
private theorem other_w7_7045_stage0_9 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 118 21927030 1795645521 = (21927799, 1795816101) := by decide +kernel
private theorem other_w7_7045_stage0_10 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 92 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w7_7045_stage0_11 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 66 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w7_7045_stage0_12 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 40 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w7_7045_stage0_13 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 26 14 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w7_7045_stage0_14 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w7_7045_stage0 rIL_other_w7_7045_stage0 1443 14 0 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w7_7045_stage0 : pluckerUGFast 230 74 74 36 304 36 = (21927799, 1795816101) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_7045_stage0 root_other_w7_7045_stage0 cm_other_w7_7045_stage0 rl_other_w7_7045_stage0
  rw [show 74 + 304 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_0]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_1]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_2]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_3]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_4]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_5]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_6]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_7]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_8]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_9]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_10]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_11]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_12]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w7_7045_stage0_13]
  exact other_w7_7045_stage0_14
theorem w7_7045_stage0 : skewCheck 391 500 25000 36 ⟨169,230,74,74,36,29,237⟩ = true :=
  skewCheck_of_vals stats_w7_7045_stage0 rank_w7_7045_stage0 other_w7_7045_stage0 ug_w7_7045_stage0 (by decide +kernel)

theorem w7_7045_window_dimensions : windowCheck win704507 = true :=
  windowCheck_of_rows (W := win704507) (by decide) (by decide) (by decide) w7_7045_row0 w7_7045_row0 w7_7045_row0 w7_7045_row0 w7_7045_row0 w7_7045_row0 w7_7045_row6 w7_7045_row7 w7_7045_row8 w7_7045_row9 w7_7045_row10 w7_7045_row10

#print axioms w7_7045_window_dimensions

end Koala7000.MiddleBanks
