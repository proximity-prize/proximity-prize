import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704503 : WindowCert :=
  { lo := 181, hi := 210
    ones := ![
    ⟨192,261,85,85,40,20,7128⟩,
    ⟨192,261,85,85,40,20,7128⟩,
    ⟨192,261,85,85,40,20,7128⟩,
    ⟨192,261,85,85,40,20,7128⟩,
    ⟨192,261,85,85,40,20,7128⟩,
    ⟨192,261,85,85,40,20,7128⟩,
    ⟨244,332,108,108,50,16,133⟩,
    ⟨202,275,88,88,41,6,236⟩,
    ⟨300,408,131,131,62,9,96⟩,
    ⟨285,387,127,127,59,2,89⟩]
    h0 := ⟨162,220,71,71,33,6,166⟩
    h1 := ⟨162,220,71,71,33,6,166⟩
    mI := 0
    skI := ⟨162,340,112,112,54,1,10⟩
    mT := 0
    skT := ⟨162,340,112,112,54,1,7⟩
    mU := 0
    skU := ⟨162,340,112,112,54,1,7⟩
  }

private theorem stats_w3_7045_row0 : triStatsFast 261 85 85 40 = (413977, 62522786, 22757255) := by decide +kernel
private theorem rank_w3_7045_row0_0 : triRankChunk 192 85 85 40 70 192 0 = 757479 := by decide +kernel
private theorem rank_w3_7045_row0_1 : triRankChunk 192 85 85 40 70 122 757479 = 6170065 := by decide +kernel
private theorem rank_w3_7045_row0_2 : triRankChunk 192 85 85 40 70 52 6170065 = 19235240 := by decide +kernel
private theorem rank_w3_7045_row0_3 : triRankChunk 192 85 85 40 52 0 19235240 = 22999848 := by decide +kernel
private theorem rank_w3_7045_row0 : triRankFastB 192 261 85 85 40 = 22999848 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 70 + 192 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row0_0]
  rw [show 192 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row0_1]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row0_2]
  exact rank_w3_7045_row0_3
private def cML_ug_w3_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1106, 1145, 1183, 1220, 1256, 1291, 1325, 1358, 1390, 1421, 1451, 1480, 1508, 1535, 1561, 1586, 1610, 1633, 1655, 1676, 1696, 1715, 1733, 1750, 1766, 1781, 1795, 1808, 1820, 1831, 1841, 1850, 1858, 1865, 1871, 1876, 1880, 1883, 1885]
private def rIL_ug_w3_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970, 1010, 1051, 1092, 1134, 1176, 1219, 1262, 1306, 1350, 1395, 1440, 1486, 1532, 1579, 1626, 1674, 1722, 1771, 1820, 1870]
private theorem cMF_ug_w3_7045_row0 : cFastB 85 85 40 346 85 85 = 1886 := by decide +kernel
private theorem root_ug_w3_7045_row0 : Nat.sqrt 1886 = 43 := by decide +kernel
private theorem cm_ug_w3_7045_row0 : buildCMid 85 85 40 346 (nmin (261 + 1) 85) 0 = cML_ug_w3_7045_row0 := by decide +kernel
private theorem rl_ug_w3_7045_row0 : buildRInf 20 1886 200 1 = rIL_ug_w3_7045_row0 := by decide +kernel
private theorem ug_w3_7045_row0_0 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 405 0 0 = (397446, 9072090) := by decide +kernel
private theorem ug_w3_7045_row0_1 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 379 397446 9072090 = (2779722, 69550215) := by decide +kernel
private theorem ug_w3_7045_row0_2 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 353 2779722 69550215 = (8625409, 235064032) := by decide +kernel
private theorem ug_w3_7045_row0_3 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 327 8625409 235064032 = (17446872, 552658240) := by decide +kernel
private theorem ug_w3_7045_row0_4 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 301 17446872 552658240 = (25326977, 1015939212) := by decide +kernel
private theorem ug_w3_7045_row0_5 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 275 25326977 1015939212 = (31937737, 1575514137) := by decide +kernel
private theorem ug_w3_7045_row0_6 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 249 31937737 1575514137 = (37273561, 2165851794) := by decide +kernel
private theorem ug_w3_7045_row0_7 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 223 37273561 2165851794 = (41334449, 2720655511) := by decide +kernel
private theorem ug_w3_7045_row0_8 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 197 41334449 2720655511 = (44120401, 3173628616) := by decide +kernel
private theorem ug_w3_7045_row0_9 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 171 44120401 3173628616 = (45639562, 3460021447) := by decide +kernel
private theorem ug_w3_7045_row0_10 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 145 45639562 3460021447 = (46108836, 3560728642) := by decide +kernel
private theorem ug_w3_7045_row0_11 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 119 46108836 3560728642 = (46132482, 3566413197) := by decide +kernel
private theorem ug_w3_7045_row0_12 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 93 46132482 3566413197 = (46132482, 3566413197) := by decide +kernel
private theorem ug_w3_7045_row0_13 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 67 46132482 3566413197 = (46132482, 3566413197) := by decide +kernel
private theorem ug_w3_7045_row0_14 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 41 46132482 3566413197 = (46132482, 3566413197) := by decide +kernel
private theorem ug_w3_7045_row0_15 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 26 15 46132482 3566413197 = (46132482, 3566413197) := by decide +kernel
private theorem ug_w3_7045_row0_16 : pluckerChunk 261 85 85 40 346 20 43 cML_ug_w3_7045_row0 rIL_ug_w3_7045_row0 1886 15 0 46132482 3566413197 = (46132482, 3566413197) := by decide +kernel
private theorem ug_w3_7045_row0 : pluckerUGFast 261 85 85 40 346 20 = (46132482, 3566413197) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_7045_row0 root_ug_w3_7045_row0 cm_ug_w3_7045_row0 rl_ug_w3_7045_row0
  rw [show 85 + 346 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_0]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_1]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_2]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_3]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_4]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_5]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_6]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_7]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_8]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_9]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_10]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_11]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_12]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_13]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_14]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row0_15]
  exact ug_w3_7045_row0_16
private theorem w3_7045_row0 : rowCheck 181 210 1 ⟨192,261,85,85,40,20,7128⟩ = true :=
  rowCheck_of_vals stats_w3_7045_row0 rank_w3_7045_row0 ug_w3_7045_row0 (by decide +kernel)

private theorem stats_w3_7045_row6 : triStatsFast 332 108 108 50 = (839511, 161263343, 58630909) := by decide +kernel
private theorem rank_w3_7045_row6_0 : triRankChunk 244 108 108 50 70 263 0 = 940692 := by decide +kernel
private theorem rank_w3_7045_row6_1 : triRankChunk 244 108 108 50 70 193 940692 = 7614153 := by decide +kernel
private theorem rank_w3_7045_row6_2 : triRankChunk 244 108 108 50 70 123 7614153 = 25995973 := by decide +kernel
private theorem rank_w3_7045_row6_3 : triRankChunk 244 108 108 50 70 53 25995973 = 53769723 := by decide +kernel
private theorem rank_w3_7045_row6_4 : triRankChunk 244 108 108 50 53 0 53769723 = 59147129 := by decide +kernel
private theorem rank_w3_7045_row6 : triRankFastB 244 332 108 108 50 = 59147129 := by
  apply triRankFastB_of_chunk
  rw [show 332 + 1 = 70 + 263 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row6_0]
  rw [show 263 = 70 + 193 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row6_1]
  rw [show 193 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row6_2]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row6_3]
  exact rank_w3_7045_row6_4
private def cML_ug_w3_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_ug_w3_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232, 1273, 1314, 1356, 1398, 1441, 1484, 1528, 1572, 1617, 1662, 1708, 1754, 1801, 1848, 1896, 1944, 1993, 2042, 2092, 2142, 2193, 2244, 2296, 2348, 2401, 2454, 2508, 2562, 2617, 2672, 2728, 2784, 2841, 2898, 2956]
private theorem cMF_ug_w3_7045_row6 : cFastB 108 108 50 440 108 108 = 3009 := by decide +kernel
private theorem root_ug_w3_7045_row6 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem cm_ug_w3_7045_row6 : buildCMid 108 108 50 440 (nmin (332 + 1) 108) 0 = cML_ug_w3_7045_row6 := by decide +kernel
private theorem rl_ug_w3_7045_row6 : buildRInf 16 3009 200 1 = rIL_ug_w3_7045_row6 := by decide +kernel
private theorem ug_w3_7045_row6_0 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 522 0 0 = (527121, 9921981) := by decide +kernel
private theorem ug_w3_7045_row6_1 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 496 527121 9921981 = (3736197, 78488277) := by decide +kernel
private theorem ug_w3_7045_row6_2 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 470 3736197 78488277 = (11764909, 273187221) := by decide +kernel
private theorem ug_w3_7045_row6_3 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 444 11764909 273187221 = (26331198, 670400075) := by decide +kernel
private theorem ug_w3_7045_row6_4 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 418 26331198 670400075 = (45305999, 1342151340) := by decide +kernel
private theorem ug_w3_7045_row6_5 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 392 45305999 1342151340 = (62774807, 2316257238) := by decide +kernel
private theorem ug_w3_7045_row6_6 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 366 62774807 2316257238 = (78321064, 3562209295) := by decide +kernel
private theorem ug_w3_7045_row6_7 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 340 78321064 3562209295 = (91838607, 4995569145) := by decide +kernel
private theorem ug_w3_7045_row6_8 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 314 91838607 4995569145 = (103322066, 6511445611) := by decide +kernel
private theorem ug_w3_7045_row6_9 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 288 103322066 6511445611 = (112771441, 8004066325) := by decide +kernel
private theorem ug_w3_7045_row6_10 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 262 112771441 8004066325 = (120186732, 9367658919) := by decide +kernel
private theorem ug_w3_7045_row6_11 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 236 120186732 9367658919 = (125567939, 10496451025) := by decide +kernel
private theorem ug_w3_7045_row6_12 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 210 125567939 10496451025 = (128929668, 11288226439) := by decide +kernel
private theorem ug_w3_7045_row6_13 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 184 128929668 11288226439 = (130518957, 11703660016) := by decide +kernel
private theorem ug_w3_7045_row6_14 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 158 130518957 11703660016 = (130926091, 11820928460) := by decide +kernel
private theorem ug_w3_7045_row6_15 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 132 130926091 11820928460 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w3_7045_row6_16 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 106 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w3_7045_row6_17 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 80 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w3_7045_row6_18 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 54 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w3_7045_row6_19 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 28 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w3_7045_row6_20 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 26 2 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w3_7045_row6_21 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w3_7045_row6 rIL_ug_w3_7045_row6 3009 2 0 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w3_7045_row6 : pluckerUGFast 332 108 108 50 440 16 = (130935306, 11823838472) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_7045_row6 root_ug_w3_7045_row6 cm_ug_w3_7045_row6 rl_ug_w3_7045_row6
  rw [show 108 + 440 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_0]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_1]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_2]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_3]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_4]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_5]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_6]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_7]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_8]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_9]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_10]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_11]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_12]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_13]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_14]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_15]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_16]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_17]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_18]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_19]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row6_20]
  exact ug_w3_7045_row6_21
private theorem w3_7045_row6 : rowCheck 181 210 1 ⟨244,332,108,108,50,16,133⟩ = true :=
  rowCheck_of_vals stats_w3_7045_row6 rank_w3_7045_row6 ug_w3_7045_row6 (by decide +kernel)

private theorem stats_w3_7045_row7 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem rank_w3_7045_row7_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem rank_w3_7045_row7_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem rank_w3_7045_row7_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem rank_w3_7045_row7_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
private theorem rank_w3_7045_row7 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row7_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row7_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row7_2]
  exact rank_w3_7045_row7_3
private def cML_ug_w3_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w3_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem cMF_ug_w3_7045_row7 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_ug_w3_7045_row7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w3_7045_row7 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_ug_w3_7045_row7 := by decide +kernel
private theorem rl_ug_w3_7045_row7 : buildRInf 6 2016 200 1 = rIL_ug_w3_7045_row7 := by decide +kernel
private theorem ug_w3_7045_row7_0 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 425 0 0 = (445858, 3934538) := by decide +kernel
private theorem ug_w3_7045_row7_1 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 399 445858 3934538 = (3136806, 34551195) := by decide +kernel
private theorem ug_w3_7045_row7_2 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 373 3136806 34551195 = (9797489, 129700774) := by decide +kernel
private theorem ug_w3_7045_row7_3 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 347 9797489 129700774 = (20524157, 335592143) := by decide +kernel
private theorem ug_w3_7045_row7_4 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 321 20524157 335592143 = (30875622, 692481571) := by decide +kernel
private theorem ug_w3_7045_row7_5 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 295 30875622 692481571 = (40045188, 1212030054) := by decide +kernel
private theorem ug_w3_7045_row7_6 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 269 40045188 1212030054 = (47874111, 1854569160) := by decide +kernel
private theorem ug_w3_7045_row7_7 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 243 47874111 1854569160 = (54340233, 2552604732) := by decide +kernel
private theorem ug_w3_7045_row7_8 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 217 54340233 2552604732 = (59443539, 3235272120) := by decide +kernel
private theorem ug_w3_7045_row7_9 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 191 59443539 3235272120 = (63184029, 3831704892) := by decide +kernel
private theorem ug_w3_7045_row7_10 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 165 63184029 3831704892 = (65566428, 4271977393) := by decide +kernel
private theorem ug_w3_7045_row7_11 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 139 65566428 4271977393 = (66716421, 4513216257) := by decide +kernel
private theorem ug_w3_7045_row7_12 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 113 66716421 4513216257 = (67009922, 4582156252) := by decide +kernel
private theorem ug_w3_7045_row7_13 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 87 67009922 4582156252 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w3_7045_row7_14 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 61 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w3_7045_row7_15 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 35 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w3_7045_row7_16 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 26 9 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w3_7045_row7_17 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w3_7045_row7 rIL_ug_w3_7045_row7 2016 9 0 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w3_7045_row7 : pluckerUGFast 275 88 88 41 363 6 = (67015647, 4583650102) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_7045_row7 root_ug_w3_7045_row7 cm_ug_w3_7045_row7 rl_ug_w3_7045_row7
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row7_16]
  exact ug_w3_7045_row7_17
private theorem w3_7045_row7 : rowCheck 181 210 1 ⟨202,275,88,88,41,6,236⟩ = true :=
  rowCheck_of_vals stats_w3_7045_row7 rank_w3_7045_row7 ug_w3_7045_row7 (by decide +kernel)

private theorem stats_w3_7045_row8 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w3_7045_row8_0 : triRankChunk 300 131 131 62 70 339 0 = 1091359 := by decide +kernel
private theorem rank_w3_7045_row8_1 : triRankChunk 300 131 131 62 70 269 1091359 = 8854565 := by decide +kernel
private theorem rank_w3_7045_row8_2 : triRankChunk 300 131 131 62 70 199 8854565 = 30818684 := by decide +kernel
private theorem rank_w3_7045_row8_3 : triRankChunk 300 131 131 62 70 129 30818684 = 72969136 := by decide +kernel
private theorem rank_w3_7045_row8_4 : triRankChunk 300 131 131 62 70 59 72969136 = 122284809 := by decide +kernel
private theorem rank_w3_7045_row8_5 : triRankChunk 300 131 131 62 59 0 122284809 = 131516244 := by decide +kernel
private theorem rank_w3_7045_row8 : triRankFastB 300 408 131 131 62 = 131516244 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row8_4]
  exact rank_w3_7045_row8_5
private def cML_ug_w3_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2519, 2580, 2640, 2699, 2757, 2814, 2870, 2925, 2979, 3032, 3084, 3135, 3185, 3234, 3282, 3329, 3375, 3420, 3464, 3507, 3549, 3590, 3630, 3669, 3707, 3744, 3780, 3815, 3849, 3882, 3914, 3945, 3975, 4004, 4032, 4059, 4085, 4110, 4134, 4157, 4179, 4200, 4220, 4239, 4257, 4274, 4290, 4305, 4319, 4332, 4344, 4355, 4365, 4374, 4382, 4389, 4395, 4400, 4404, 4407, 4409]
private def rIL_ug_w3_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354]
private theorem cMF_ug_w3_7045_row8 : cFastB 131 131 62 539 131 131 = 4410 := by decide +kernel
private theorem root_ug_w3_7045_row8 : Nat.sqrt 4410 = 66 := by decide +kernel
private theorem cm_ug_w3_7045_row8 : buildCMid 131 131 62 539 (nmin (408 + 1) 131) 0 = cML_ug_w3_7045_row8 := by decide +kernel
private theorem rl_ug_w3_7045_row8 : buildRInf 9 4410 200 1 = rIL_ug_w3_7045_row8 := by decide +kernel
private theorem ug_w3_7045_row8_0 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 644 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w3_7045_row8_1 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 618 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w3_7045_row8_2 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 592 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w3_7045_row8_3 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 566 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w3_7045_row8_4 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 540 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w3_7045_row8_5 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 514 64459432 1331978930 = (100335867, 2441064180) := by decide +kernel
private theorem ug_w3_7045_row8_6 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 488 100335867 2441064180 = (134324045, 4045684660) := by decide +kernel
private theorem ug_w3_7045_row8_7 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 462 134324045 4045684660 = (165886355, 6192754891) := by decide +kernel
private theorem ug_w3_7045_row8_8 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 436 165886355 6192754891 = (194660219, 8843180259) := by decide +kernel
private theorem ug_w3_7045_row8_9 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 410 194660219 8843180259 = (220476992, 11884570555) := by decide +kernel
private theorem ug_w3_7045_row8_10 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 384 220476992 11884570555 = (243312610, 15166893820) := by decide +kernel
private theorem ug_w3_7045_row8_11 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 358 243312610 15166893820 = (263167068, 18535130601) := by decide +kernel
private theorem ug_w3_7045_row8_12 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 332 263167068 18535130601 = (280040366, 21834260578) := by decide +kernel
private theorem ug_w3_7045_row8_13 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 306 280040366 21834260578 = (293932504, 24909263431) := by decide +kernel
private theorem ug_w3_7045_row8_14 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 280 293932504 24909263431 = (304843482, 27605118840) := by decide +kernel
private theorem ug_w3_7045_row8_15 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 254 304843482 27605118840 = (312778394, 29768267671) := by decide +kernel
private theorem ug_w3_7045_row8_16 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 228 312778394 29768267671 = (317883273, 31289281128) := by decide +kernel
private theorem ug_w3_7045_row8_17 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 202 317883273 31289281128 = (320584296, 32163173802) := by decide +kernel
private theorem ug_w3_7045_row8_18 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 176 320584296 32163173802 = (321540563, 32498226563) := by decide +kernel
private theorem ug_w3_7045_row8_19 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 150 321540563 32498226563 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w3_7045_row8_20 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 124 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w3_7045_row8_21 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 98 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w3_7045_row8_22 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 72 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w3_7045_row8_23 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 46 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w3_7045_row8_24 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 26 20 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w3_7045_row8_25 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w3_7045_row8 rIL_ug_w3_7045_row8 4410 20 0 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w3_7045_row8 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_7045_row8 root_ug_w3_7045_row8 cm_ug_w3_7045_row8 rl_ug_w3_7045_row8
  rw [show 131 + 539 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_0]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_1]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_2]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_3]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_4]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_5]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_6]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_7]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_8]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_9]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_10]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_11]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_12]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_13]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_14]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_15]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_16]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_17]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_18]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_19]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_20]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_21]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_22]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_23]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row8_24]
  exact ug_w3_7045_row8_25
private theorem w3_7045_row8 : rowCheck 181 210 1 ⟨300,408,131,131,62,9,96⟩ = true :=
  rowCheck_of_vals stats_w3_7045_row8 rank_w3_7045_row8 ug_w3_7045_row8 (by decide +kernel)

private theorem stats_w3_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w3_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w3_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w3_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w3_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w3_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w3_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w3_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row9_4]
  exact rank_w3_7045_row9_5
private def cML_ug_w3_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w3_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w3_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w3_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w3_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w3_7045_row9 := by decide +kernel
private theorem rl_ug_w3_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w3_7045_row9 := by decide +kernel
private theorem ug_w3_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w3_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w3_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w3_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w3_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w3_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w3_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w3_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w3_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w3_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w3_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w3_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w3_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w3_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w3_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w3_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w3_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w3_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w3_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w3_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w3_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w3_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w3_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w3_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w3_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w3_7045_row9 rIL_ug_w3_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w3_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_7045_row9 root_ug_w3_7045_row9 cm_ug_w3_7045_row9 rl_ug_w3_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row9_23]
  exact ug_w3_7045_row9_24
private theorem w3_7045_row9 : rowCheck 181 210 1 ⟨285,387,127,127,59,2,89⟩ = true :=
  rowCheck_of_vals stats_w3_7045_row9 rank_w3_7045_row9 ug_w3_7045_row9 (by decide +kernel)

private theorem stats_w3_7045_row10 : triStatsFast 220 71 71 33 = (245973, 31275257, 11280911) := by decide +kernel
private theorem rank_w3_7045_row10_0 : triRankChunk 162 71 71 33 70 151 0 = 629971 := by decide +kernel
private theorem rank_w3_7045_row10_1 : triRankChunk 162 71 71 33 70 81 629971 = 5138216 := by decide +kernel
private theorem rank_w3_7045_row10_2 : triRankChunk 162 71 71 33 70 11 5138216 = 11531538 := by decide +kernel
private theorem rank_w3_7045_row10_3 : triRankChunk 162 71 71 33 11 0 11531538 = 11575725 := by decide +kernel
private theorem rank_w3_7045_row10 : triRankFastB 162 220 71 71 33 = 11575725 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 70 + 151 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row10_0]
  rw [show 151 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row10_1]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_row10_2]
  exact rank_w3_7045_row10_3
private def cML_ug_w3_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_ug_w3_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306]
private theorem cMF_ug_w3_7045_row10 : cFastB 71 71 33 291 71 71 = 1326 := by decide +kernel
private theorem root_ug_w3_7045_row10 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem cm_ug_w3_7045_row10 : buildCMid 71 71 33 291 (nmin (220 + 1) 71) 0 = cML_ug_w3_7045_row10 := by decide +kernel
private theorem rl_ug_w3_7045_row10 : buildRInf 6 1326 200 1 = rIL_ug_w3_7045_row10 := by decide +kernel
private theorem ug_w3_7045_row10_0 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 336 0 0 = (350763, 3096393) := by decide +kernel
private theorem ug_w3_7045_row10_1 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 310 350763 3096393 = (2435391, 26856915) := by decide +kernel
private theorem ug_w3_7045_row10_2 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 284 2435391 26856915 = (7355252, 99357965) := by decide +kernel
private theorem ug_w3_7045_row10_3 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 258 7355252 99357965 = (12806010, 248420488) := by decide +kernel
private theorem ug_w3_7045_row10_4 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 232 12806010 248420488 = (17471731, 480372121) := by decide +kernel
private theorem ug_w3_7045_row10_5 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 206 17471731 480372121 = (21248465, 764862652) := by decide +kernel
private theorem ug_w3_7045_row10_6 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 180 21248465 764862652 = (24128823, 1056159827) := by decide +kernel
private theorem ug_w3_7045_row10_7 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 154 24128823 1056159827 = (26112805, 1307652094) := by decide +kernel
private theorem ug_w3_7045_row10_8 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 128 26112805 1307652094 = (27209046, 1474154351) := by decide +kernel
private theorem ug_w3_7045_row10_9 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 102 27209046 1474154351 = (27570212, 1537860288) := by decide +kernel
private theorem ug_w3_7045_row10_10 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 76 27570212 1537860288 = (27592296, 1542277646) := by decide +kernel
private theorem ug_w3_7045_row10_11 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 50 27592296 1542277646 = (27592296, 1542277646) := by decide +kernel
private theorem ug_w3_7045_row10_12 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 26 24 27592296 1542277646 = (27592296, 1542277646) := by decide +kernel
private theorem ug_w3_7045_row10_13 : pluckerChunk 220 71 71 33 291 6 36 cML_ug_w3_7045_row10 rIL_ug_w3_7045_row10 1326 24 0 27592296 1542277646 = (27592296, 1542277646) := by decide +kernel
private theorem ug_w3_7045_row10 : pluckerUGFast 220 71 71 33 291 6 = (27592296, 1542277646) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_7045_row10 root_ug_w3_7045_row10 cm_ug_w3_7045_row10 rl_ug_w3_7045_row10
  rw [show 71 + 291 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_0]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_1]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_2]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_3]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_4]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_5]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_6]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_7]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_8]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_9]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_10]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_11]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_row10_12]
  exact ug_w3_7045_row10_13
private theorem w3_7045_row10 : rowCheck 181 210 2 ⟨162,220,71,71,33,6,166⟩ = true :=
  rowCheck_of_vals stats_w3_7045_row10 rank_w3_7045_row10 ug_w3_7045_row10 (by decide +kernel)

private theorem stats_w3_7045_stage0 : triStatsFast 227 74 74 37 = (275804, 36232487, 13214291) := by decide +kernel
private theorem rank_w3_7045_stage0_0 : triRankChunk 167 74 74 37 70 158 0 = 670279 := by decide +kernel
private theorem rank_w3_7045_stage0_1 : triRankChunk 167 74 74 37 70 88 670279 = 5430465 := by decide +kernel
private theorem rank_w3_7045_stage0_2 : triRankChunk 167 74 74 37 70 18 5430465 = 13160881 := by decide +kernel
private theorem rank_w3_7045_stage0_3 : triRankChunk 167 74 74 37 18 0 13160881 = 13336726 := by decide +kernel
private theorem rank_w3_7045_stage0 : triRankFastB 167 227 74 74 37 = 13336726 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 70 + 158 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_stage0_0]
  rw [show 158 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_stage0_1]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, rank_w3_7045_stage0_2]
  exact rank_w3_7045_stage0_3
private def cML_ug_w3_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 778, 814, 849, 883, 916, 948, 979, 1009, 1038, 1066, 1093, 1119, 1144, 1168, 1191, 1213, 1234, 1254, 1273, 1291, 1308, 1324, 1339, 1353, 1366, 1378, 1389, 1399, 1408, 1416, 1423, 1429, 1434, 1438, 1441, 1443]
private def rIL_ug_w3_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087, 1127, 1168, 1209, 1251, 1293, 1336, 1379, 1423]
private theorem cMF_ug_w3_7045_stage0 : cFastB 74 74 37 301 74 74 = 1444 := by decide +kernel
private theorem root_ug_w3_7045_stage0 : Nat.sqrt 1444 = 38 := by decide +kernel
private theorem cm_ug_w3_7045_stage0 : buildCMid 74 74 37 301 (nmin (227 + 1) 74) 0 = cML_ug_w3_7045_stage0 := by decide +kernel
private theorem rl_ug_w3_7045_stage0 : buildRInf 18 1444 200 1 = rIL_ug_w3_7045_stage0 := by decide +kernel
private theorem ug_w3_7045_stage0_0 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 349 0 0 = (342118, 7125614) := by decide +kernel
private theorem ug_w3_7045_stage0_1 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 323 342118 7125614 = (2371626, 54616947) := by decide +kernel
private theorem ug_w3_7045_stage0_2 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 297 2371626 54616947 = (7246558, 184027221) := by decide +kernel
private theorem ug_w3_7045_stage0_3 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 271 7246558 184027221 = (12856864, 417151480) := by decide +kernel
private theorem ug_w3_7045_stage0_4 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 245 12856864 417151480 = (17512081, 728467766) := by decide +kernel
private theorem ug_w3_7045_stage0_5 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 219 17512081 728467766 = (21191159, 1070031846) := by decide +kernel
private theorem ug_w3_7045_stage0_6 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 193 21191159 1070031846 = (23894093, 1391084734) := by decide +kernel
private theorem ug_w3_7045_stage0_7 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 167 23894093 1391084734 = (25620883, 1640866921) := by decide +kernel
private theorem ug_w3_7045_stage0_8 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 141 25620883 1640866921 = (26395873, 1772857122) := by decide +kernel
private theorem ug_w3_7045_stage0_9 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 115 26395873 1772857122 = (26522480, 1797583233) := by decide +kernel
private theorem ug_w3_7045_stage0_10 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 89 26522480 1797583233 = (26522480, 1797583233) := by decide +kernel
private theorem ug_w3_7045_stage0_11 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 63 26522480 1797583233 = (26522480, 1797583233) := by decide +kernel
private theorem ug_w3_7045_stage0_12 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 37 26522480 1797583233 = (26522480, 1797583233) := by decide +kernel
private theorem ug_w3_7045_stage0_13 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 26 11 26522480 1797583233 = (26522480, 1797583233) := by decide +kernel
private theorem ug_w3_7045_stage0_14 : pluckerChunk 227 74 74 37 301 18 38 cML_ug_w3_7045_stage0 rIL_ug_w3_7045_stage0 1444 11 0 26522480 1797583233 = (26522480, 1797583233) := by decide +kernel
private theorem ug_w3_7045_stage0 : pluckerUGFast 227 74 74 37 301 18 = (26522480, 1797583233) := by
  apply pluckerUGFast_of_chunk cMF_ug_w3_7045_stage0 root_ug_w3_7045_stage0 cm_ug_w3_7045_stage0 rl_ug_w3_7045_stage0
  rw [show 74 + 301 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_0]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_1]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_2]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_3]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_4]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_5]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_6]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_7]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_8]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_9]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_10]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_11]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_12]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w3_7045_stage0_13]
  exact ug_w3_7045_stage0_14
private def cML_other_w3_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 778, 814, 849, 883, 916, 948, 979, 1009, 1038, 1066, 1093, 1119, 1144, 1168, 1191, 1213, 1234, 1254, 1273, 1291, 1308, 1324, 1339, 1353, 1366, 1378, 1389, 1399, 1408, 1416, 1423, 1429, 1434, 1438, 1441, 1443]
private def rIL_other_w3_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1140, 1197, 1255, 1313, 1372, 1431]
private theorem cMF_other_w3_7045_stage0 : cFastB 74 74 37 301 74 74 = 1444 := by decide +kernel
private theorem root_other_w3_7045_stage0 : Nat.sqrt 1444 = 38 := by decide +kernel
private theorem cm_other_w3_7045_stage0 : buildCMid 74 74 37 301 (nmin (227 + 1) 74) 0 = cML_other_w3_7045_stage0 := by decide +kernel
private theorem rl_other_w3_7045_stage0 : buildRInf 37 1444 200 1 = rIL_other_w3_7045_stage0 := by decide +kernel
private theorem other_w3_7045_stage0_0 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 349 0 0 = (309267, 12317934) := by decide +kernel
private theorem other_w3_7045_stage0_1 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 323 309267 12317934 = (2129319, 89508300) := by decide +kernel
private theorem other_w3_7045_stage0_2 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 297 2129319 89508300 = (6453485, 286916765) := by decide +kernel
private theorem other_w3_7045_stage0_3 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 271 6453485 286916765 = (11269925, 589329106) := by decide +kernel
private theorem other_w3_7045_stage0_4 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 245 11269925 589329106 = (15109943, 930386992) := by decide +kernel
private theorem other_w3_7045_stage0_5 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 219 15109943 930386992 = (17973817, 1259302566) := by decide +kernel
private theorem other_w3_7045_stage0_6 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 193 17973817 1259302566 = (19861547, 1525316340) := by decide +kernel
private theorem other_w3_7045_stage0_7 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 167 19861547 1525316340 = (20779694, 1678728150) := by decide +kernel
private theorem other_w3_7045_stage0_8 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 141 20779694 1678728150 = (20942761, 1710185857) := by decide +kernel
private theorem other_w3_7045_stage0_9 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 115 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem other_w3_7045_stage0_10 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 89 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem other_w3_7045_stage0_11 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 63 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem other_w3_7045_stage0_12 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 37 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem other_w3_7045_stage0_13 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 26 11 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem other_w3_7045_stage0_14 : pluckerChunk 227 74 74 37 301 37 38 cML_other_w3_7045_stage0 rIL_other_w3_7045_stage0 1444 11 0 20942761 1710185857 = (20942761, 1710185857) := by decide +kernel
private theorem other_w3_7045_stage0 : pluckerUGFast 227 74 74 37 301 37 = (20942761, 1710185857) := by
  apply pluckerUGFast_of_chunk cMF_other_w3_7045_stage0 root_other_w3_7045_stage0 cm_other_w3_7045_stage0 rl_other_w3_7045_stage0
  rw [show 74 + 301 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_0]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_1]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_2]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_3]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_4]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_5]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_6]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_7]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_8]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_9]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_10]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_11]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_12]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w3_7045_stage0_13]
  exact other_w3_7045_stage0_14
theorem w3_7045_stage0 : skewCheck 181 210 25000 37 ⟨167,227,74,74,37,18,208⟩ = true :=
  skewCheck_of_vals stats_w3_7045_stage0 rank_w3_7045_stage0 other_w3_7045_stage0 ug_w3_7045_stage0 (by decide +kernel)

theorem w3_7045_window_dimensions : windowCheck win704503 = true :=
  windowCheck_of_rows (W := win704503) (by decide) (by decide) (by decide) w3_7045_row0 w3_7045_row0 w3_7045_row0 w3_7045_row0 w3_7045_row0 w3_7045_row0 w3_7045_row6 w3_7045_row7 w3_7045_row8 w3_7045_row9 w3_7045_row10 w3_7045_row10

#print axioms w3_7045_window_dimensions

end Koala7000.MiddleBanks
