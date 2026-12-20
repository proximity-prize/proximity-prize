import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704508 : WindowCert :=
  { lo := 501, hi := 650
    ones := ![
    ⟨207,281,91,91,43,9,220979⟩,
    ⟨207,281,91,91,43,9,220979⟩,
    ⟨207,281,91,91,43,9,220979⟩,
    ⟨207,281,91,91,43,9,220979⟩,
    ⟨207,281,91,91,43,9,220979⟩,
    ⟨207,281,91,91,43,9,220979⟩,
    ⟨244,332,108,108,50,16,1470⟩,
    ⟨202,275,88,88,41,6,3384⟩,
    ⟨300,408,132,132,62,9,376⟩,
    ⟨285,387,127,127,59,2,293⟩]
    h0 := ⟨132,179,57,57,27,6,200⟩
    h1 := ⟨132,179,57,57,27,6,200⟩
    mI := 0
    skI := ⟨137,229,73,73,34,5,7⟩
    mT := 0
    skT := ⟨137,265,86,86,42,6,7⟩
    mU := 0
    skU := ⟨137,265,86,86,42,6,7⟩
  }

private theorem stats_w8_7045_row0 : triStatsFast 281 91 91 43 = (509894, 82850768, 30028108) := by decide +kernel
private theorem rank_w8_7045_row0_0 : triRankChunk 207 91 91 43 70 212 0 = 804085 := by decide +kernel
private theorem rank_w8_7045_row0_1 : triRankChunk 207 91 91 43 70 142 804085 = 6555989 := by decide +kernel
private theorem rank_w8_7045_row0_2 : triRankChunk 207 91 91 43 70 72 6555989 = 21557759 := by decide +kernel
private theorem rank_w8_7045_row0_3 : triRankChunk 207 91 91 43 70 2 21557759 = 30618609 := by decide +kernel
private theorem rank_w8_7045_row0_4 : triRankChunk 207 91 91 43 2 0 30618609 = 30619434 := by decide +kernel
private theorem rank_w8_7045_row0 : triRankFastB 207 281 91 91 43 = 30619434 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 70 + 212 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row0_0]
  rw [show 212 = 70 + 142 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row0_1]
  rw [show 142 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row0_2]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row0_3]
  exact rank_w8_7045_row0_4
private def cML_ug_w8_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1253, 1295, 1336, 1376, 1415, 1453, 1490, 1526, 1561, 1595, 1628, 1660, 1691, 1721, 1750, 1778, 1805, 1831, 1856, 1880, 1903, 1925, 1946, 1966, 1985, 2003, 2020, 2036, 2051, 2065, 2078, 2090, 2101, 2111, 2120, 2128, 2135, 2141, 2146, 2150, 2153, 2155]
private def rIL_ug_w8_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121]
private theorem cMF_ug_w8_7045_row0 : cFastB 91 91 43 372 91 91 = 2156 := by decide +kernel
private theorem root_ug_w8_7045_row0 : Nat.sqrt 2156 = 46 := by decide +kernel
private theorem cm_ug_w8_7045_row0 : buildCMid 91 91 43 372 (nmin (281 + 1) 91) 0 = cML_ug_w8_7045_row0 := by decide +kernel
private theorem rl_ug_w8_7045_row0 : buildRInf 9 2156 200 1 = rIL_ug_w8_7045_row0 := by decide +kernel
private theorem ug_w8_7045_row0_0 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 437 0 0 = (451045, 5333390) := by decide +kernel
private theorem ug_w8_7045_row0_1 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 411 451045 5333390 = (3175065, 44496078) := by decide +kernel
private theorem ug_w8_7045_row0_2 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 385 3175065 44496078 = (9923069, 161119174) := by decide +kernel
private theorem ug_w8_7045_row0_3 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 359 9923069 161119174 = (21210687, 406312102) := by decide +kernel
private theorem ug_w8_7045_row0_4 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 333 21210687 406312102 = (32387148, 821355929) := by decide +kernel
private theorem ug_w8_7045_row0_5 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 307 32387148 821355929 = (42279707, 1412006188) := by decide +kernel
private theorem ug_w8_7045_row0_6 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 281 42279707 1412006188 = (50734620, 2132504084) := by decide +kernel
private theorem ug_w8_7045_row0_7 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 255 50734620 2132504084 = (57732078, 2910075190) := by decide +kernel
private theorem ug_w8_7045_row0_8 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 229 57732078 2910075190 = (63272080, 3668931912) := by decide +kernel
private theorem ug_w8_7045_row0_9 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 203 63272080 3668931912 = (67354626, 4333286538) := by decide +kernel
private theorem ug_w8_7045_row0_10 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 177 67354626 4333286538 = (69982102, 4827832711) := by decide +kernel
private theorem ug_w8_7045_row0_11 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 151 69982102 4827832711 = (71271390, 5102972693) := by decide +kernel
private theorem ug_w8_7045_row0_12 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 125 71271390 5102972693 = (71619179, 5186026494) := by decide +kernel
private theorem ug_w8_7045_row0_13 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 99 71619179 5186026494 = (71628729, 5188555535) := by decide +kernel
private theorem ug_w8_7045_row0_14 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 73 71628729 5188555535 = (71628729, 5188555535) := by decide +kernel
private theorem ug_w8_7045_row0_15 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 47 71628729 5188555535 = (71628729, 5188555535) := by decide +kernel
private theorem ug_w8_7045_row0_16 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 26 21 71628729 5188555535 = (71628729, 5188555535) := by decide +kernel
private theorem ug_w8_7045_row0_17 : pluckerChunk 281 91 91 43 372 9 46 cML_ug_w8_7045_row0 rIL_ug_w8_7045_row0 2156 21 0 71628729 5188555535 = (71628729, 5188555535) := by decide +kernel
private theorem ug_w8_7045_row0 : pluckerUGFast 281 91 91 43 372 9 = (71628729, 5188555535) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_7045_row0 root_ug_w8_7045_row0 cm_ug_w8_7045_row0 rl_ug_w8_7045_row0
  rw [show 91 + 372 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_0]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_1]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_2]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_3]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_4]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_5]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_6]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_7]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_8]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_9]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_10]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_11]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_12]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_13]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_14]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_15]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row0_16]
  exact ug_w8_7045_row0_17
private theorem w8_7045_row0 : rowCheck 501 650 1 ⟨207,281,91,91,43,9,220979⟩ = true :=
  rowCheck_of_vals stats_w8_7045_row0 rank_w8_7045_row0 ug_w8_7045_row0 (by decide +kernel)

private theorem stats_w8_7045_row6 : triStatsFast 332 108 108 50 = (839511, 161263343, 58630909) := by decide +kernel
private theorem rank_w8_7045_row6_0 : triRankChunk 244 108 108 50 70 263 0 = 940692 := by decide +kernel
private theorem rank_w8_7045_row6_1 : triRankChunk 244 108 108 50 70 193 940692 = 7614153 := by decide +kernel
private theorem rank_w8_7045_row6_2 : triRankChunk 244 108 108 50 70 123 7614153 = 25995973 := by decide +kernel
private theorem rank_w8_7045_row6_3 : triRankChunk 244 108 108 50 70 53 25995973 = 53769723 := by decide +kernel
private theorem rank_w8_7045_row6_4 : triRankChunk 244 108 108 50 53 0 53769723 = 59147129 := by decide +kernel
private theorem rank_w8_7045_row6 : triRankFastB 244 332 108 108 50 = 59147129 := by
  apply triRankFastB_of_chunk
  rw [show 332 + 1 = 70 + 263 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row6_0]
  rw [show 263 = 70 + 193 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row6_1]
  rw [show 193 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row6_2]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row6_3]
  exact rank_w8_7045_row6_4
private def cML_ug_w8_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_ug_w8_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232, 1273, 1314, 1356, 1398, 1441, 1484, 1528, 1572, 1617, 1662, 1708, 1754, 1801, 1848, 1896, 1944, 1993, 2042, 2092, 2142, 2193, 2244, 2296, 2348, 2401, 2454, 2508, 2562, 2617, 2672, 2728, 2784, 2841, 2898, 2956]
private theorem cMF_ug_w8_7045_row6 : cFastB 108 108 50 440 108 108 = 3009 := by decide +kernel
private theorem root_ug_w8_7045_row6 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem cm_ug_w8_7045_row6 : buildCMid 108 108 50 440 (nmin (332 + 1) 108) 0 = cML_ug_w8_7045_row6 := by decide +kernel
private theorem rl_ug_w8_7045_row6 : buildRInf 16 3009 200 1 = rIL_ug_w8_7045_row6 := by decide +kernel
private theorem ug_w8_7045_row6_0 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 522 0 0 = (527121, 9921981) := by decide +kernel
private theorem ug_w8_7045_row6_1 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 496 527121 9921981 = (3736197, 78488277) := by decide +kernel
private theorem ug_w8_7045_row6_2 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 470 3736197 78488277 = (11764909, 273187221) := by decide +kernel
private theorem ug_w8_7045_row6_3 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 444 11764909 273187221 = (26331198, 670400075) := by decide +kernel
private theorem ug_w8_7045_row6_4 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 418 26331198 670400075 = (45305999, 1342151340) := by decide +kernel
private theorem ug_w8_7045_row6_5 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 392 45305999 1342151340 = (62774807, 2316257238) := by decide +kernel
private theorem ug_w8_7045_row6_6 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 366 62774807 2316257238 = (78321064, 3562209295) := by decide +kernel
private theorem ug_w8_7045_row6_7 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 340 78321064 3562209295 = (91838607, 4995569145) := by decide +kernel
private theorem ug_w8_7045_row6_8 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 314 91838607 4995569145 = (103322066, 6511445611) := by decide +kernel
private theorem ug_w8_7045_row6_9 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 288 103322066 6511445611 = (112771441, 8004066325) := by decide +kernel
private theorem ug_w8_7045_row6_10 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 262 112771441 8004066325 = (120186732, 9367658919) := by decide +kernel
private theorem ug_w8_7045_row6_11 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 236 120186732 9367658919 = (125567939, 10496451025) := by decide +kernel
private theorem ug_w8_7045_row6_12 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 210 125567939 10496451025 = (128929668, 11288226439) := by decide +kernel
private theorem ug_w8_7045_row6_13 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 184 128929668 11288226439 = (130518957, 11703660016) := by decide +kernel
private theorem ug_w8_7045_row6_14 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 158 130518957 11703660016 = (130926091, 11820928460) := by decide +kernel
private theorem ug_w8_7045_row6_15 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 132 130926091 11820928460 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w8_7045_row6_16 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 106 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w8_7045_row6_17 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 80 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w8_7045_row6_18 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 54 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w8_7045_row6_19 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 28 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w8_7045_row6_20 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 26 2 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w8_7045_row6_21 : pluckerChunk 332 108 108 50 440 16 54 cML_ug_w8_7045_row6 rIL_ug_w8_7045_row6 3009 2 0 130935306 11823838472 = (130935306, 11823838472) := by decide +kernel
private theorem ug_w8_7045_row6 : pluckerUGFast 332 108 108 50 440 16 = (130935306, 11823838472) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_7045_row6 root_ug_w8_7045_row6 cm_ug_w8_7045_row6 rl_ug_w8_7045_row6
  rw [show 108 + 440 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_0]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_1]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_2]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_3]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_4]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_5]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_6]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_7]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_8]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_9]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_10]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_11]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_12]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_13]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_14]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_15]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_16]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_17]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_18]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_19]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row6_20]
  exact ug_w8_7045_row6_21
private theorem w8_7045_row6 : rowCheck 501 650 1 ⟨244,332,108,108,50,16,1470⟩ = true :=
  rowCheck_of_vals stats_w8_7045_row6 rank_w8_7045_row6 ug_w8_7045_row6 (by decide +kernel)

private theorem stats_w8_7045_row7 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem rank_w8_7045_row7_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem rank_w8_7045_row7_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem rank_w8_7045_row7_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem rank_w8_7045_row7_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
private theorem rank_w8_7045_row7 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row7_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row7_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row7_2]
  exact rank_w8_7045_row7_3
private def cML_ug_w8_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w8_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem cMF_ug_w8_7045_row7 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_ug_w8_7045_row7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w8_7045_row7 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_ug_w8_7045_row7 := by decide +kernel
private theorem rl_ug_w8_7045_row7 : buildRInf 6 2016 200 1 = rIL_ug_w8_7045_row7 := by decide +kernel
private theorem ug_w8_7045_row7_0 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 425 0 0 = (445858, 3934538) := by decide +kernel
private theorem ug_w8_7045_row7_1 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 399 445858 3934538 = (3136806, 34551195) := by decide +kernel
private theorem ug_w8_7045_row7_2 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 373 3136806 34551195 = (9797489, 129700774) := by decide +kernel
private theorem ug_w8_7045_row7_3 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 347 9797489 129700774 = (20524157, 335592143) := by decide +kernel
private theorem ug_w8_7045_row7_4 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 321 20524157 335592143 = (30875622, 692481571) := by decide +kernel
private theorem ug_w8_7045_row7_5 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 295 30875622 692481571 = (40045188, 1212030054) := by decide +kernel
private theorem ug_w8_7045_row7_6 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 269 40045188 1212030054 = (47874111, 1854569160) := by decide +kernel
private theorem ug_w8_7045_row7_7 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 243 47874111 1854569160 = (54340233, 2552604732) := by decide +kernel
private theorem ug_w8_7045_row7_8 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 217 54340233 2552604732 = (59443539, 3235272120) := by decide +kernel
private theorem ug_w8_7045_row7_9 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 191 59443539 3235272120 = (63184029, 3831704892) := by decide +kernel
private theorem ug_w8_7045_row7_10 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 165 63184029 3831704892 = (65566428, 4271977393) := by decide +kernel
private theorem ug_w8_7045_row7_11 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 139 65566428 4271977393 = (66716421, 4513216257) := by decide +kernel
private theorem ug_w8_7045_row7_12 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 113 66716421 4513216257 = (67009922, 4582156252) := by decide +kernel
private theorem ug_w8_7045_row7_13 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 87 67009922 4582156252 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w8_7045_row7_14 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 61 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w8_7045_row7_15 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 35 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w8_7045_row7_16 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 26 9 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w8_7045_row7_17 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w8_7045_row7 rIL_ug_w8_7045_row7 2016 9 0 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w8_7045_row7 : pluckerUGFast 275 88 88 41 363 6 = (67015647, 4583650102) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_7045_row7 root_ug_w8_7045_row7 cm_ug_w8_7045_row7 rl_ug_w8_7045_row7
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row7_16]
  exact ug_w8_7045_row7_17
private theorem w8_7045_row7 : rowCheck 501 650 1 ⟨202,275,88,88,41,6,3384⟩ = true :=
  rowCheck_of_vals stats_w8_7045_row7 rank_w8_7045_row7 ug_w8_7045_row7 (by decide +kernel)

private theorem stats_w8_7045_row8 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w8_7045_row8_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w8_7045_row8_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w8_7045_row8_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w8_7045_row8_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w8_7045_row8_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w8_7045_row8_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w8_7045_row8 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row8_4]
  exact rank_w8_7045_row8_5
private def cML_ug_w8_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w8_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w8_7045_row8 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w8_7045_row8 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w8_7045_row8 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w8_7045_row8 := by decide +kernel
private theorem rl_ug_w8_7045_row8 : buildRInf 9 4473 200 1 = rIL_ug_w8_7045_row8 := by decide +kernel
private theorem ug_w8_7045_row8_0 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w8_7045_row8_1 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w8_7045_row8_2 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w8_7045_row8_3 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w8_7045_row8_4 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w8_7045_row8_5 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem ug_w8_7045_row8_6 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem ug_w8_7045_row8_7 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem ug_w8_7045_row8_8 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem ug_w8_7045_row8_9 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem ug_w8_7045_row8_10 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem ug_w8_7045_row8_11 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem ug_w8_7045_row8_12 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem ug_w8_7045_row8_13 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem ug_w8_7045_row8_14 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem ug_w8_7045_row8_15 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem ug_w8_7045_row8_16 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem ug_w8_7045_row8_17 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem ug_w8_7045_row8_18 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem ug_w8_7045_row8_19 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w8_7045_row8_20 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w8_7045_row8_21 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w8_7045_row8_22 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w8_7045_row8_23 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w8_7045_row8_24 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w8_7045_row8_25 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w8_7045_row8 rIL_ug_w8_7045_row8 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w8_7045_row8 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_7045_row8 root_ug_w8_7045_row8 cm_ug_w8_7045_row8 rl_ug_w8_7045_row8
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row8_24]
  exact ug_w8_7045_row8_25
private theorem w8_7045_row8 : rowCheck 501 650 1 ⟨300,408,132,132,62,9,376⟩ = true :=
  rowCheck_of_vals stats_w8_7045_row8 rank_w8_7045_row8 ug_w8_7045_row8 (by decide +kernel)

private theorem stats_w8_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w8_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w8_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w8_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w8_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w8_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w8_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w8_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row9_4]
  exact rank_w8_7045_row9_5
private def cML_ug_w8_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w8_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w8_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w8_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w8_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w8_7045_row9 := by decide +kernel
private theorem rl_ug_w8_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w8_7045_row9 := by decide +kernel
private theorem ug_w8_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w8_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w8_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w8_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w8_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w8_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w8_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w8_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w8_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w8_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w8_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w8_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w8_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w8_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w8_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w8_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w8_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w8_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w8_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w8_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w8_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w8_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w8_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w8_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w8_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w8_7045_row9 rIL_ug_w8_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w8_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_7045_row9 root_ug_w8_7045_row9 cm_ug_w8_7045_row9 rl_ug_w8_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row9_23]
  exact ug_w8_7045_row9_24
private theorem w8_7045_row9 : rowCheck 501 650 1 ⟨285,387,127,127,59,2,293⟩ = true :=
  rowCheck_of_vals stats_w8_7045_row9 rank_w8_7045_row9 ug_w8_7045_row9 (by decide +kernel)

private theorem stats_w8_7045_row10 : triStatsFast 179 57 57 27 = (131502, 13580294, 4843426) := by decide +kernel
private theorem rank_w8_7045_row10_0 : triRankChunk 132 57 57 27 70 110 0 = 509164 := by decide +kernel
private theorem rank_w8_7045_row10_1 : triRankChunk 132 57 57 27 70 40 509164 = 3942073 := by decide +kernel
private theorem rank_w8_7045_row10_2 : triRankChunk 132 57 57 27 40 0 3942073 = 5071115 := by decide +kernel
private theorem rank_w8_7045_row10 : triRankFastB 132 179 57 57 27 = 5071115 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row10_0]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_row10_1]
  exact rank_w8_7045_row10_2
private def cML_ug_w8_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_ug_w8_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867]
private theorem cMF_ug_w8_7045_row10 : cFastB 57 57 27 236 57 57 = 868 := by decide +kernel
private theorem root_ug_w8_7045_row10 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_ug_w8_7045_row10 : buildCMid 57 57 27 236 (nmin (179 + 1) 57) 0 = cML_ug_w8_7045_row10 := by decide +kernel
private theorem rl_ug_w8_7045_row10 : buildRInf 6 868 200 1 = rIL_ug_w8_7045_row10 := by decide +kernel
private theorem ug_w8_7045_row10_0 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 267 0 0 = (279874, 2471594) := by decide +kernel
private theorem ug_w8_7045_row10_1 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 241 279874 2471594 = (1912518, 21121179) := by decide +kernel
private theorem ug_w8_7045_row10_2 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 215 1912518 21121179 = (4864458, 75722698) := by decide +kernel
private theorem ug_w8_7045_row10_3 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 189 4864458 75722698 = (7383401, 175012178) := by decide +kernel
private theorem ug_w8_7045_row10_4 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 163 7383401 175012178 = (9320999, 300866452) := by decide +kernel
private theorem ug_w8_7045_row10_5 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 137 9320999 300866452 = (10671829, 423324502) := by decide +kernel
private theorem ug_w8_7045_row10_6 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 111 10671829 423324502 = (11436300, 511927509) := by decide +kernel
private theorem ug_w8_7045_row10_7 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 85 11436300 511927509 = (11679569, 545986543) := by decide +kernel
private theorem ug_w8_7045_row10_8 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 59 11679569 545986543 = (11690160, 547709776) := by decide +kernel
private theorem ug_w8_7045_row10_9 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 33 11690160 547709776 = (11690160, 547709776) := by decide +kernel
private theorem ug_w8_7045_row10_10 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 26 7 11690160 547709776 = (11690160, 547709776) := by decide +kernel
private theorem ug_w8_7045_row10_11 : pluckerChunk 179 57 57 27 236 6 29 cML_ug_w8_7045_row10 rIL_ug_w8_7045_row10 868 7 0 11690160 547709776 = (11690160, 547709776) := by decide +kernel
private theorem ug_w8_7045_row10 : pluckerUGFast 179 57 57 27 236 6 = (11690160, 547709776) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_7045_row10 root_ug_w8_7045_row10 cm_ug_w8_7045_row10 rl_ug_w8_7045_row10
  rw [show 57 + 236 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_0]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_1]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_2]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_3]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_4]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_5]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_6]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_7]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_8]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_9]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_row10_10]
  exact ug_w8_7045_row10_11
private theorem w8_7045_row10 : rowCheck 501 650 2 ⟨132,179,57,57,27,6,200⟩ = true :=
  rowCheck_of_vals stats_w8_7045_row10 rank_w8_7045_row10 ug_w8_7045_row10 (by decide +kernel)

private theorem stats_w8_7045_stage0 : triStatsFast 229 73 73 34 = (270900, 35797300, 12782210) := by decide +kernel
private theorem rank_w8_7045_stage0_0 : triRankChunk 168 73 73 34 70 160 0 = 609015 := by decide +kernel
private theorem rank_w8_7045_stage0_1 : triRankChunk 168 73 73 34 70 90 609015 = 5132305 := by decide +kernel
private theorem rank_w8_7045_stage0_2 : triRankChunk 168 73 73 34 70 20 5132305 = 12943430 := by decide +kernel
private theorem rank_w8_7045_stage0_3 : triRankChunk 168 73 73 34 20 0 12943430 = 13180205 := by decide +kernel
private theorem rank_w8_7045_stage0 : triRankFastB 168 229 73 73 34 = 13180205 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_stage0_0]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_stage0_1]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w8_7045_stage0_2]
  exact rank_w8_7045_stage0_3
private def cML_ug_w8_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_ug_w8_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917, 961, 1005, 1050, 1095, 1141, 1187, 1234, 1281, 1329, 1377]
private theorem cMF_ug_w8_7045_stage0 : cFastB 73 73 34 302 73 73 = 1400 := by decide +kernel
private theorem root_ug_w8_7045_stage0 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem cm_ug_w8_7045_stage0 : buildCMid 73 73 34 302 (nmin (229 + 1) 73) 0 = cML_ug_w8_7045_stage0 := by decide +kernel
private theorem rl_ug_w8_7045_stage0 : buildRInf 25 1400 200 1 = rIL_ug_w8_7045_stage0 := by decide +kernel
private theorem ug_w8_7045_stage0_0 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 349 0 0 = (333473, 9279990) := by decide +kernel
private theorem ug_w8_7045_stage0_1 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 323 333473 9279990 = (2307861, 69307314) := by decide +kernel
private theorem ug_w8_7045_stage0_2 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 297 2307861 69307314 = (7004903, 227868050) := by decide +kernel
private theorem ug_w8_7045_stage0_3 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 271 7004903 227868050 = (12195098, 492184752) := by decide +kernel
private theorem ug_w8_7045_stage0_4 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 245 12195098 492184752 = (16440924, 818512520) := by decide +kernel
private theorem ug_w8_7045_stage0_5 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 219 16440924 818512520 = (19740350, 1157888440) := by decide +kernel
private theorem ug_w8_7045_stage0_6 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 193 19740350 1157888440 = (22093376, 1461099712) := by decide +kernel
private theorem ug_w8_7045_stage0_7 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 167 22093376 1461099712 = (23500018, 1678934222) := by decide +kernel
private theorem ug_w8_7045_stage0_8 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 141 23500018 1678934222 = (24010838, 1771311462) := by decide +kernel
private theorem ug_w8_7045_stage0_9 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 115 24010838 1771311462 = (24045570, 1778475134) := by decide +kernel
private theorem ug_w8_7045_stage0_10 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 89 24045570 1778475134 = (24045570, 1778475134) := by decide +kernel
private theorem ug_w8_7045_stage0_11 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 63 24045570 1778475134 = (24045570, 1778475134) := by decide +kernel
private theorem ug_w8_7045_stage0_12 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 37 24045570 1778475134 = (24045570, 1778475134) := by decide +kernel
private theorem ug_w8_7045_stage0_13 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 26 11 24045570 1778475134 = (24045570, 1778475134) := by decide +kernel
private theorem ug_w8_7045_stage0_14 : pluckerChunk 229 73 73 34 302 25 37 cML_ug_w8_7045_stage0 rIL_ug_w8_7045_stage0 1400 11 0 24045570 1778475134 = (24045570, 1778475134) := by decide +kernel
private theorem ug_w8_7045_stage0 : pluckerUGFast 229 73 73 34 302 25 = (24045570, 1778475134) := by
  apply pluckerUGFast_of_chunk cMF_ug_w8_7045_stage0 root_ug_w8_7045_stage0 cm_ug_w8_7045_stage0 rl_ug_w8_7045_stage0
  rw [show 73 + 302 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_0]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_1]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_2]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_3]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_4]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_5]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_6]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_7]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_8]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_9]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_10]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_11]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_12]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w8_7045_stage0_13]
  exact ug_w8_7045_stage0_14
private def cML_other_w8_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_other_w8_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1026, 1080, 1135, 1190, 1246, 1302, 1359]
private theorem cMF_other_w8_7045_stage0 : cFastB 73 73 34 302 73 73 = 1400 := by decide +kernel
private theorem root_other_w8_7045_stage0 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem cm_other_w8_7045_stage0 : buildCMid 73 73 34 302 (nmin (229 + 1) 73) 0 = cML_other_w8_7045_stage0 := by decide +kernel
private theorem rl_other_w8_7045_stage0 : buildRInf 35 1400 200 1 = rIL_other_w8_7045_stage0 := by decide +kernel
private theorem other_w8_7045_stage0_0 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 349 0 0 = (316183, 11960920) := by decide +kernel
private theorem other_w8_7045_stage0_1 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 323 316183 11960920 = (2180331, 87288594) := by decide +kernel
private theorem other_w8_7045_stage0_2 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 297 2180331 87288594 = (6589084, 280497970) := by decide +kernel
private theorem other_w8_7045_stage0_3 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 271 6589084 280497970 = (11388910, 576651973) := by decide +kernel
private theorem other_w8_7045_stage0_4 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 245 11388910 576651973 = (15242188, 914670303) := by decide +kernel
private theorem other_w8_7045_stage0_5 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 219 15242188 914670303 = (18149066, 1245324289) := by decide +kernel
private theorem other_w8_7045_stage0_6 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 193 18149066 1245324289 = (20109544, 1519401131) := by decide +kernel
private theorem other_w8_7045_stage0_7 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 167 20109544 1519401131 = (21126023, 1688064394) := by decide +kernel
private theorem other_w8_7045_stage0_8 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 141 21126023 1688064394 = (21351285, 1731293760) := by decide +kernel
private theorem other_w8_7045_stage0_9 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 115 21351285 1731293760 = (21351758, 1731398717) := by decide +kernel
private theorem other_w8_7045_stage0_10 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 89 21351758 1731398717 = (21351758, 1731398717) := by decide +kernel
private theorem other_w8_7045_stage0_11 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 63 21351758 1731398717 = (21351758, 1731398717) := by decide +kernel
private theorem other_w8_7045_stage0_12 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 37 21351758 1731398717 = (21351758, 1731398717) := by decide +kernel
private theorem other_w8_7045_stage0_13 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 26 11 21351758 1731398717 = (21351758, 1731398717) := by decide +kernel
private theorem other_w8_7045_stage0_14 : pluckerChunk 229 73 73 34 302 35 37 cML_other_w8_7045_stage0 rIL_other_w8_7045_stage0 1400 11 0 21351758 1731398717 = (21351758, 1731398717) := by decide +kernel
private theorem other_w8_7045_stage0 : pluckerUGFast 229 73 73 34 302 35 = (21351758, 1731398717) := by
  apply pluckerUGFast_of_chunk cMF_other_w8_7045_stage0 root_other_w8_7045_stage0 cm_other_w8_7045_stage0 rl_other_w8_7045_stage0
  rw [show 73 + 302 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_0]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_1]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_2]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_3]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_4]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_5]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_6]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_7]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_8]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_9]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_10]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_11]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_12]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w8_7045_stage0_13]
  exact other_w8_7045_stage0_14
theorem w8_7045_stage0 : skewCheck 501 650 25000 35 ⟨168,229,73,73,34,25,207⟩ = true :=
  skewCheck_of_vals stats_w8_7045_stage0 rank_w8_7045_stage0 other_w8_7045_stage0 ug_w8_7045_stage0 (by decide +kernel)

theorem w8_7045_window_dimensions : windowCheck win704508 = true :=
  windowCheck_of_rows (W := win704508) (by decide) (by decide) (by decide) w8_7045_row0 w8_7045_row0 w8_7045_row0 w8_7045_row0 w8_7045_row0 w8_7045_row0 w8_7045_row6 w8_7045_row7 w8_7045_row8 w8_7045_row9 w8_7045_row10 w8_7045_row10

#print axioms w8_7045_window_dimensions

end Koala7000.MiddleBanks
