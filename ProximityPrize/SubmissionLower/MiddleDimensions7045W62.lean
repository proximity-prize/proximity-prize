import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704562 : WindowCert :=
  { lo := 351, hi := 390
    ones := ![
    ⟨197,268,87,87,40,11,8137⟩,
    ⟨197,268,87,87,40,11,8137⟩,
    ⟨197,268,87,87,40,11,8137⟩,
    ⟨197,268,87,87,40,11,8137⟩,
    ⟨197,268,87,87,40,11,8137⟩,
    ⟨197,268,87,87,40,11,8137⟩,
    ⟨244,332,108,108,50,17,366⟩,
    ⟨202,275,88,88,41,6,646⟩,
    ⟨300,408,132,132,61,9,194⟩,
    ⟨285,387,127,127,59,2,170⟩]
    h0 := ⟨143,195,63,63,30,5,179⟩
    h1 := ⟨143,195,63,63,30,5,179⟩
    mI := 0
    skI := ⟨144,300,99,99,48,7,7⟩
    mT := 0
    skT := ⟨144,300,99,99,48,7,8⟩
    mU := 0
    skU := ⟨144,300,99,99,48,7,8⟩
  }

private theorem stats_w62_7045_row0 : triStatsFast 268 87 87 40 = (443784, 68792752, 24938332) := by decide +kernel
private theorem rank_w62_7045_row0_0 : triRankChunk 197 87 87 40 70 199 0 = 759759 := by decide +kernel
private theorem rank_w62_7045_row0_1 : triRankChunk 197 87 87 40 70 129 759759 = 6235362 := by decide +kernel
private theorem rank_w62_7045_row0_2 : triRankChunk 197 87 87 40 70 59 6235362 = 19963062 := by decide +kernel
private theorem rank_w62_7045_row0_3 : triRankChunk 197 87 87 40 59 0 19963062 = 25283753 := by decide +kernel
private theorem rank_w62_7045_row0 : triRankFastB 197 268 87 87 40 = 25283753 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row0_0]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row0_1]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row0_2]
  exact rank_w62_7045_row0_3
private def cML_ug_w62_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1188, 1227, 1265, 1302, 1338, 1373, 1407, 1440, 1472, 1503, 1533, 1562, 1590, 1617, 1643, 1668, 1692, 1715, 1737, 1758, 1778, 1797, 1815, 1832, 1848, 1863, 1877, 1890, 1902, 1913, 1923, 1932, 1940, 1947, 1953, 1958, 1962, 1965, 1967]
private def rIL_ug_w62_7045_row0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964]
private theorem cMF_ug_w62_7045_row0 : cFastB 87 87 40 355 87 87 = 1968 := by decide +kernel
private theorem root_ug_w62_7045_row0 : Nat.sqrt 1968 = 44 := by decide +kernel
private theorem cm_ug_w62_7045_row0 : buildCMid 87 87 40 355 (nmin (268 + 1) 87) 0 = cML_ug_w62_7045_row0 := by decide +kernel
private theorem rl_ug_w62_7045_row0 : buildRInf 11 1968 200 1 = rIL_ug_w62_7045_row0 := by decide +kernel
private theorem ug_w62_7045_row0_0 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 416 0 0 = (425110, 5877220) := by decide +kernel
private theorem ug_w62_7045_row0_1 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 390 425110 5877220 = (2983770, 47791293) := by decide +kernel
private theorem ug_w62_7045_row0_2 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 364 2983770 47791293 = (9295169, 169579847) := by decide +kernel
private theorem ug_w62_7045_row0_3 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 338 9295169 169579847 = (19229816, 419316638) := by decide +kernel
private theorem ug_w62_7045_row0_4 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 312 19229816 419316638 = (28532907, 825104990) := by decide +kernel
private theorem ug_w62_7045_row0_5 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 286 28532907 825104990 = (36583130, 1371392629) := by decide +kernel
private theorem ug_w62_7045_row0_6 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 260 36583130 1371392629 = (43305248, 2001524001) := by decide +kernel
private theorem ug_w62_7045_row0_7 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 234 43305248 2001524001 = (48696998, 2646617957) := by decide +kernel
private theorem ug_w62_7045_row0_8 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 208 48696998 2646617957 = (52758380, 3237495361) := by decide +kernel
private theorem ug_w62_7045_row0_9 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 182 52758380 3237495361 = (55489399, 3704977996) := by decide +kernel
private theorem ug_w62_7045_row0_10 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 156 55489399 3704977996 = (56930369, 3988192012) := by decide +kernel
private theorem ug_w62_7045_row0_11 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 130 56930369 3988192012 = (57383237, 4088690898) := by decide +kernel
private theorem ug_w62_7045_row0_12 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 104 57383237 4088690898 = (57408693, 4094980256) := by decide +kernel
private theorem ug_w62_7045_row0_13 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 78 57408693 4094980256 = (57408693, 4094980256) := by decide +kernel
private theorem ug_w62_7045_row0_14 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 52 57408693 4094980256 = (57408693, 4094980256) := by decide +kernel
private theorem ug_w62_7045_row0_15 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 26 57408693 4094980256 = (57408693, 4094980256) := by decide +kernel
private theorem ug_w62_7045_row0_16 : pluckerChunk 268 87 87 40 355 11 44 cML_ug_w62_7045_row0 rIL_ug_w62_7045_row0 1968 26 0 57408693 4094980256 = (57408693, 4094980256) := by decide +kernel
private theorem ug_w62_7045_row0 : pluckerUGFast 268 87 87 40 355 11 = (57408693, 4094980256) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_row0 root_ug_w62_7045_row0 cm_ug_w62_7045_row0 rl_ug_w62_7045_row0
  rw [show 87 + 355 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_0]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_1]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_2]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_3]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_4]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_5]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_6]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_7]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_8]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_9]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_10]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_11]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_12]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_13]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_14]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row0_15]
  exact ug_w62_7045_row0_16
private theorem w62_7045_row0 : rowCheck 351 390 1 ⟨197,268,87,87,40,11,8137⟩ = true :=
  rowCheck_of_vals stats_w62_7045_row0 rank_w62_7045_row0 ug_w62_7045_row0 (by decide +kernel)

private theorem stats_w62_7045_row6 : triStatsFast 332 108 108 50 = (839511, 161263343, 58630909) := by decide +kernel
private theorem rank_w62_7045_row6_0 : triRankChunk 244 108 108 50 70 263 0 = 940692 := by decide +kernel
private theorem rank_w62_7045_row6_1 : triRankChunk 244 108 108 50 70 193 940692 = 7614153 := by decide +kernel
private theorem rank_w62_7045_row6_2 : triRankChunk 244 108 108 50 70 123 7614153 = 25995973 := by decide +kernel
private theorem rank_w62_7045_row6_3 : triRankChunk 244 108 108 50 70 53 25995973 = 53769723 := by decide +kernel
private theorem rank_w62_7045_row6_4 : triRankChunk 244 108 108 50 53 0 53769723 = 59147129 := by decide +kernel
private theorem rank_w62_7045_row6 : triRankFastB 244 332 108 108 50 = 59147129 := by
  apply triRankFastB_of_chunk
  rw [show 332 + 1 = 70 + 263 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row6_0]
  rw [show 263 = 70 + 193 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row6_1]
  rw [show 193 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row6_2]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row6_3]
  exact rank_w62_7045_row6_4
private def cML_ug_w62_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_ug_w62_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947, 985, 1023, 1062, 1101, 1141, 1181, 1222, 1263, 1305, 1347, 1390, 1433, 1477, 1521, 1566, 1611, 1657, 1703, 1750, 1797, 1845, 1893, 1942, 1991, 2041, 2091, 2142, 2193, 2245, 2297, 2350, 2403, 2457, 2511, 2566, 2621, 2677, 2733, 2790, 2847, 2905, 2963]
private theorem cMF_ug_w62_7045_row6 : cFastB 108 108 50 440 108 108 = 3009 := by decide +kernel
private theorem root_ug_w62_7045_row6 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem cm_ug_w62_7045_row6 : buildCMid 108 108 50 440 (nmin (332 + 1) 108) 0 = cML_ug_w62_7045_row6 := by decide +kernel
private theorem rl_ug_w62_7045_row6 : buildRInf 17 3009 200 1 = rIL_ug_w62_7045_row6 := by decide +kernel
private theorem ug_w62_7045_row6_0 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 522 0 0 = (525392, 10414844) := by decide +kernel
private theorem ug_w62_7045_row6_1 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 496 525392 10414844 = (3723444, 81944295) := by decide +kernel
private theorem ug_w62_7045_row6_2 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 470 3723444 81944295 = (11723049, 283941939) := by decide +kernel
private theorem ug_w62_7045_row6_3 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 444 11723049 283941939 = (26233362, 694158642) := by decide +kernel
private theorem ug_w62_7045_row6_4 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 418 26233362 694158642 = (45118556, 1384482762) := by decide +kernel
private theorem ug_w62_7045_row6_5 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 392 45118556 1384482762 = (62469314, 2378333339) := by decide +kernel
private theorem ug_w62_7045_row6_6 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 366 62469314 2378333339 = (77882043, 3640346982) := by decide +kernel
private theorem ug_w62_7045_row6_7 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 340 77882043 3640346982 = (91264204, 5083042106) := by decide +kernel
private theorem ug_w62_7045_row6_8 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 314 91264204 5083042106 = (102612281, 6601213982) := by decide +kernel
private theorem ug_w62_7045_row6_9 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 288 102612281 6601213982 = (111926274, 8089090242) := by decide +kernel
private theorem ug_w62_7045_row6_10 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 262 111926274 8089090242 = (119206183, 9440898518) := by decide +kernel
private theorem ug_w62_7045_row6_11 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 236 119206183 9440898518 = (124452008, 10550866442) := by decide +kernel
private theorem ug_w62_7045_row6_12 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 210 124452008 10550866442 = (127681204, 11317484096) := by decide +kernel
private theorem ug_w62_7045_row6_13 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 184 127681204 11317484096 = (129160786, 11707181261) := by decide +kernel
private theorem ug_w62_7045_row6_14 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 158 129160786 11707181261 = (129507392, 11807737343) := by decide +kernel
private theorem ug_w62_7045_row6_15 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 132 129507392 11807737343 = (129511904, 11809174902) := by decide +kernel
private theorem ug_w62_7045_row6_16 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 106 129511904 11809174902 = (129511904, 11809174902) := by decide +kernel
private theorem ug_w62_7045_row6_17 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 80 129511904 11809174902 = (129511904, 11809174902) := by decide +kernel
private theorem ug_w62_7045_row6_18 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 54 129511904 11809174902 = (129511904, 11809174902) := by decide +kernel
private theorem ug_w62_7045_row6_19 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 28 129511904 11809174902 = (129511904, 11809174902) := by decide +kernel
private theorem ug_w62_7045_row6_20 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 26 2 129511904 11809174902 = (129511904, 11809174902) := by decide +kernel
private theorem ug_w62_7045_row6_21 : pluckerChunk 332 108 108 50 440 17 54 cML_ug_w62_7045_row6 rIL_ug_w62_7045_row6 3009 2 0 129511904 11809174902 = (129511904, 11809174902) := by decide +kernel
private theorem ug_w62_7045_row6 : pluckerUGFast 332 108 108 50 440 17 = (129511904, 11809174902) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_row6 root_ug_w62_7045_row6 cm_ug_w62_7045_row6 rl_ug_w62_7045_row6
  rw [show 108 + 440 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_0]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_1]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_2]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_3]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_4]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_5]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_6]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_7]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_8]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_9]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_10]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_11]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_12]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_13]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_14]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_15]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_16]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_17]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_18]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_19]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row6_20]
  exact ug_w62_7045_row6_21
private theorem w62_7045_row6 : rowCheck 351 390 1 ⟨244,332,108,108,50,17,366⟩ = true :=
  rowCheck_of_vals stats_w62_7045_row6 rank_w62_7045_row6 ug_w62_7045_row6 (by decide +kernel)

private theorem stats_w62_7045_row7 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem rank_w62_7045_row7_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem rank_w62_7045_row7_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem rank_w62_7045_row7_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem rank_w62_7045_row7_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
private theorem rank_w62_7045_row7 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row7_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row7_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row7_2]
  exact rank_w62_7045_row7_3
private def cML_ug_w62_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w62_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem cMF_ug_w62_7045_row7 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_ug_w62_7045_row7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w62_7045_row7 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_ug_w62_7045_row7 := by decide +kernel
private theorem rl_ug_w62_7045_row7 : buildRInf 6 2016 200 1 = rIL_ug_w62_7045_row7 := by decide +kernel
private theorem ug_w62_7045_row7_0 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 425 0 0 = (445858, 3934538) := by decide +kernel
private theorem ug_w62_7045_row7_1 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 399 445858 3934538 = (3136806, 34551195) := by decide +kernel
private theorem ug_w62_7045_row7_2 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 373 3136806 34551195 = (9797489, 129700774) := by decide +kernel
private theorem ug_w62_7045_row7_3 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 347 9797489 129700774 = (20524157, 335592143) := by decide +kernel
private theorem ug_w62_7045_row7_4 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 321 20524157 335592143 = (30875622, 692481571) := by decide +kernel
private theorem ug_w62_7045_row7_5 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 295 30875622 692481571 = (40045188, 1212030054) := by decide +kernel
private theorem ug_w62_7045_row7_6 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 269 40045188 1212030054 = (47874111, 1854569160) := by decide +kernel
private theorem ug_w62_7045_row7_7 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 243 47874111 1854569160 = (54340233, 2552604732) := by decide +kernel
private theorem ug_w62_7045_row7_8 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 217 54340233 2552604732 = (59443539, 3235272120) := by decide +kernel
private theorem ug_w62_7045_row7_9 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 191 59443539 3235272120 = (63184029, 3831704892) := by decide +kernel
private theorem ug_w62_7045_row7_10 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 165 63184029 3831704892 = (65566428, 4271977393) := by decide +kernel
private theorem ug_w62_7045_row7_11 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 139 65566428 4271977393 = (66716421, 4513216257) := by decide +kernel
private theorem ug_w62_7045_row7_12 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 113 66716421 4513216257 = (67009922, 4582156252) := by decide +kernel
private theorem ug_w62_7045_row7_13 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 87 67009922 4582156252 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w62_7045_row7_14 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 61 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w62_7045_row7_15 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 35 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w62_7045_row7_16 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 26 9 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w62_7045_row7_17 : pluckerChunk 275 88 88 41 363 6 44 cML_ug_w62_7045_row7 rIL_ug_w62_7045_row7 2016 9 0 67015647 4583650102 = (67015647, 4583650102) := by decide +kernel
private theorem ug_w62_7045_row7 : pluckerUGFast 275 88 88 41 363 6 = (67015647, 4583650102) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_row7 root_ug_w62_7045_row7 cm_ug_w62_7045_row7 rl_ug_w62_7045_row7
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row7_16]
  exact ug_w62_7045_row7_17
private theorem w62_7045_row7 : rowCheck 351 390 1 ⟨202,275,88,88,41,6,646⟩ = true :=
  rowCheck_of_vals stats_w62_7045_row7 rank_w62_7045_row7 ug_w62_7045_row7 (by decide +kernel)

private theorem stats_w62_7045_row8 : triStatsFast 408 132 132 61 = (1531152, 361204188, 130777623) := by decide +kernel
private theorem rank_w62_7045_row8_0 : triRankChunk 300 132 132 61 70 339 0 = 1135461 := by decide +kernel
private theorem rank_w62_7045_row8_1 : triRankChunk 300 132 132 61 70 269 1135461 = 9048230 := by decide +kernel
private theorem rank_w62_7045_row8_2 : triRankChunk 300 132 132 61 70 199 9048230 = 31316345 := by decide +kernel
private theorem rank_w62_7045_row8_3 : triRankChunk 300 132 132 61 70 129 31316345 = 73983560 := by decide +kernel
private theorem rank_w62_7045_row8_4 : triRankChunk 300 132 132 61 70 59 73983560 = 123522762 := by decide +kernel
private theorem rank_w62_7045_row8_5 : triRankChunk 300 132 132 61 59 0 123522762 = 132754197 := by decide +kernel
private theorem rank_w62_7045_row8 : triRankFastB 300 408 132 132 61 = 132754197 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row8_4]
  exact rank_w62_7045_row8_5
private def cML_ug_w62_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2511, 2573, 2634, 2694, 2753, 2811, 2868, 2924, 2979, 3033, 3086, 3138, 3189, 3239, 3288, 3336, 3383, 3429, 3474, 3518, 3561, 3603, 3644, 3684, 3723, 3761, 3798, 3834, 3869, 3903, 3936, 3968, 3999, 4029, 4058, 4086, 4113, 4139, 4164, 4188, 4211, 4233, 4254, 4274, 4293, 4311, 4328, 4344, 4359, 4373, 4386, 4398, 4409, 4419, 4428, 4436, 4443, 4449, 4454, 4458, 4461, 4463]
private def rIL_ug_w62_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w62_7045_row8 : cFastB 132 132 61 540 132 132 = 4464 := by decide +kernel
private theorem root_ug_w62_7045_row8 : Nat.sqrt 4464 = 66 := by decide +kernel
private theorem cm_ug_w62_7045_row8 : buildCMid 132 132 61 540 (nmin (408 + 1) 132) 0 = cML_ug_w62_7045_row8 := by decide +kernel
private theorem rl_ug_w62_7045_row8 : buildRInf 9 4464 200 1 = rIL_ug_w62_7045_row8 := by decide +kernel
private theorem ug_w62_7045_row8_0 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w62_7045_row8_1 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w62_7045_row8_2 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w62_7045_row8_3 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w62_7045_row8_4 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 542 34452597 634662015 = (64452180, 1331972990) := by decide +kernel
private theorem ug_w62_7045_row8_5 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 516 64452180 1331972990 = (100715067, 2441677452) := by decide +kernel
private theorem ug_w62_7045_row8_6 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 490 100715067 2441677452 = (135128306, 4047618214) := by decide +kernel
private theorem ug_w62_7045_row8_7 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 464 135128306 4047618214 = (167113896, 6198132695) := by decide +kernel
private theorem ug_w62_7045_row8_8 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 438 167113896 6198132695 = (196294895, 8858052040) := by decide +kernel
private theorem ug_w62_7045_row8_9 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 412 196294895 8858052040 = (222488326, 11917177265) := by decide +kernel
private theorem ug_w62_7045_row8_10 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 386 222488326 11917177265 = (245664128, 15224838609) := by decide +kernel
private theorem ug_w62_7045_row8_11 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 360 245664128 15224838609 = (265822266, 18624123641) := by decide +kernel
private theorem ug_w62_7045_row8_12 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 334 265822266 18624123641 = (282962740, 21958113833) := by decide +kernel
private theorem ug_w62_7045_row8_13 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 308 282962740 21958113833 = (297085550, 25069890657) := by decide +kernel
private theorem ug_w62_7045_row8_14 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 282 297085550 25069890657 = (308190696, 27802535585) := by decide +kernel
private theorem ug_w62_7045_row8_15 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 256 308190696 27802535585 = (316283272, 30000586181) := by decide +kernel
private theorem ug_w62_7045_row8_16 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 230 316283272 30000586181 = (321509311, 31552568784) := by decide +kernel
private theorem ug_w62_7045_row8_17 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 204 321509311 31552568784 = (324294990, 32451173536) := by decide +kernel
private theorem ug_w62_7045_row8_18 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 178 324294990 32451173536 = (325299409, 32802134869) := by decide +kernel
private theorem ug_w62_7045_row8_19 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 152 325299409 32802134869 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w62_7045_row8_20 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 126 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w62_7045_row8_21 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 100 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w62_7045_row8_22 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 74 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w62_7045_row8_23 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 48 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w62_7045_row8_24 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 26 22 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w62_7045_row8_25 : pluckerChunk 408 132 132 61 540 9 66 cML_ug_w62_7045_row8 rIL_ug_w62_7045_row8 4464 22 0 325409222 32843530170 = (325409222, 32843530170) := by decide +kernel
private theorem ug_w62_7045_row8 : pluckerUGFast 408 132 132 61 540 9 = (325409222, 32843530170) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_row8 root_ug_w62_7045_row8 cm_ug_w62_7045_row8 rl_ug_w62_7045_row8
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row8_24]
  exact ug_w62_7045_row8_25
private theorem w62_7045_row8 : rowCheck 351 390 1 ⟨300,408,132,132,61,9,194⟩ = true :=
  rowCheck_of_vals stats_w62_7045_row8 rank_w62_7045_row8 ug_w62_7045_row8 (by decide +kernel)

private theorem stats_w62_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w62_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w62_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w62_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w62_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w62_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w62_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w62_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row9_4]
  exact rank_w62_7045_row9_5
private def cML_ug_w62_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w62_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w62_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w62_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w62_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w62_7045_row9 := by decide +kernel
private theorem rl_ug_w62_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w62_7045_row9 := by decide +kernel
private theorem ug_w62_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w62_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w62_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w62_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w62_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w62_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w62_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w62_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w62_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w62_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w62_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w62_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w62_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w62_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w62_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w62_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w62_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w62_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w62_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w62_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w62_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w62_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w62_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w62_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w62_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w62_7045_row9 rIL_ug_w62_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w62_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_row9 root_ug_w62_7045_row9 cm_ug_w62_7045_row9 rl_ug_w62_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row9_23]
  exact ug_w62_7045_row9_24
private theorem w62_7045_row9 : rowCheck 351 390 1 ⟨285,387,127,127,59,2,170⟩ = true :=
  rowCheck_of_vals stats_w62_7045_row9 rank_w62_7045_row9 ug_w62_7045_row9 (by decide +kernel)

private theorem stats_w62_7045_row10 : triStatsFast 195 63 63 30 = (173383, 19542741, 7060622) := by decide +kernel
private theorem rank_w62_7045_row10_0 : triRankChunk 143 63 63 30 70 126 0 = 554527 := by decide +kernel
private theorem rank_w62_7045_row10_1 : triRankChunk 143 63 63 30 70 56 554527 = 4490500 := by decide +kernel
private theorem rank_w62_7045_row10_2 : triRankChunk 143 63 63 30 56 0 4490500 = 7166410 := by decide +kernel
private theorem rank_w62_7045_row10 : triRankFastB 143 195 63 63 30 = 7166410 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row10_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_row10_1]
  exact rank_w62_7045_row10_2
private def cML_ug_w62_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_ug_w62_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044]
private theorem cMF_ug_w62_7045_row10 : cFastB 63 63 30 258 63 63 = 1054 := by decide +kernel
private theorem root_ug_w62_7045_row10 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_ug_w62_7045_row10 : buildCMid 63 63 30 258 (nmin (195 + 1) 63) 0 = cML_ug_w62_7045_row10 := by decide +kernel
private theorem rl_ug_w62_7045_row10 : buildRInf 5 1054 200 1 = rIL_ug_w62_7045_row10 := by decide +kernel
private theorem ug_w62_7045_row10_0 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 295 0 0 = (309267, 2421390) := by decide +kernel
private theorem ug_w62_7045_row10_1 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 269 309267 2421390 = (2129319, 21370092) := by decide +kernel
private theorem ug_w62_7045_row10_2 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 243 2129319 21370092 = (5955381, 79311076) := by decide +kernel
private theorem ug_w62_7045_row10_3 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 217 5955381 79311076 = (9582965, 194793856) := by decide +kernel
private theorem ug_w62_7045_row10_4 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 191 9582965 194793856 = (12534271, 360588103) := by decide +kernel
private theorem ug_w62_7045_row10_5 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 165 12534271 360588103 = (14773339, 544107816) := by decide +kernel
private theorem ug_w62_7045_row10_6 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 139 14773339 544107816 = (16299903, 708327053) := by decide +kernel
private theorem ug_w62_7045_row10_7 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 113 16299903 708327053 = (17119523, 817009452) := by decide +kernel
private theorem ug_w62_7045_row10_8 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 87 17119523 817009452 = (17358385, 854427995) := by decide +kernel
private theorem ug_w62_7045_row10_9 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 61 17358385 854427995 = (17366010, 855800862) := by decide +kernel
private theorem ug_w62_7045_row10_10 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 35 17366010 855800862 = (17366010, 855800862) := by decide +kernel
private theorem ug_w62_7045_row10_11 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 26 9 17366010 855800862 = (17366010, 855800862) := by decide +kernel
private theorem ug_w62_7045_row10_12 : pluckerChunk 195 63 63 30 258 5 32 cML_ug_w62_7045_row10 rIL_ug_w62_7045_row10 1054 9 0 17366010 855800862 = (17366010, 855800862) := by decide +kernel
private theorem ug_w62_7045_row10 : pluckerUGFast 195 63 63 30 258 5 = (17366010, 855800862) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_row10 root_ug_w62_7045_row10 cm_ug_w62_7045_row10 rl_ug_w62_7045_row10
  rw [show 63 + 258 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_0]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_1]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_2]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_3]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_4]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_5]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_6]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_7]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_8]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_9]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_10]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_row10_11]
  exact ug_w62_7045_row10_12
private theorem w62_7045_row10 : rowCheck 351 390 2 ⟨143,195,63,63,30,5,179⟩ = true :=
  rowCheck_of_vals stats_w62_7045_row10 rank_w62_7045_row10 ug_w62_7045_row10 (by decide +kernel)

private theorem stats_w62_7045_stage0 : triStatsFast 230 74 74 36 = (279942, 37198616, 13412944) := by decide +kernel
private theorem rank_w62_7045_stage0_0 : triRankChunk 169 74 74 36 70 161 0 = 641591 := by decide +kernel
private theorem rank_w62_7045_stage0_1 : triRankChunk 169 74 74 36 70 91 641591 = 5312790 := by decide +kernel
private theorem rank_w62_7045_stage0_2 : triRankChunk 169 74 74 36 70 21 5312790 = 13434468 := by decide +kernel
private theorem rank_w62_7045_stage0_3 : triRankChunk 169 74 74 36 21 0 13434468 = 13707202 := by decide +kernel
private theorem rank_w62_7045_stage0 : triRankFastB 169 230 74 74 36 = 13707202 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_stage0_0]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_stage0_1]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_stage0_2]
  exact rank_w62_7045_stage0_3
private def cML_ug_w62_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_ug_w62_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891, 936, 982, 1028, 1075, 1122, 1170, 1218, 1267, 1316, 1366, 1416]
private theorem cMF_ug_w62_7045_stage0 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem root_ug_w62_7045_stage0 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem cm_ug_w62_7045_stage0 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_ug_w62_7045_stage0 := by decide +kernel
private theorem rl_ug_w62_7045_stage0 : buildRInf 27 1443 200 1 = rIL_ug_w62_7045_stage0 := by decide +kernel
private theorem ug_w62_7045_stage0_0 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 352 0 0 = (331744, 9895388) := by decide +kernel
private theorem ug_w62_7045_stage0_1 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 326 331744 9895388 = (2295108, 73515327) := by decide +kernel
private theorem ug_w62_7045_stage0_2 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 300 2295108 73515327 = (6994773, 240836441) := by decide +kernel
private theorem ug_w62_7045_stage0_3 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 274 6994773 240836441 = (12316054, 518602410) := by decide +kernel
private theorem ug_w62_7045_stage0_4 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 248 12316054 518602410 = (16663215, 858378639) := by decide +kernel
private theorem ug_w62_7045_stage0_5 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 222 16663215 858378639 = (20034908, 1209604280) := by decide +kernel
private theorem ug_w62_7045_stage0_6 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 196 20034908 1209604280 = (22431133, 1521554997) := by decide +kernel
private theorem ug_w62_7045_stage0_7 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 170 22431133 1521554997 = (23851929, 1743510042) := by decide +kernel
private theorem ug_w62_7045_stage0_8 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 144 23851929 1743510042 = (24354894, 1835195297) := by decide +kernel
private theorem ug_w62_7045_stage0_9 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 118 24354894 1835195297 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w62_7045_stage0_10 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 92 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w62_7045_stage0_11 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 66 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w62_7045_stage0_12 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 40 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w62_7045_stage0_13 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 26 14 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w62_7045_stage0_14 : pluckerChunk 230 74 74 36 304 27 37 cML_ug_w62_7045_stage0 rIL_ug_w62_7045_stage0 1443 14 0 24385350 1841529602 = (24385350, 1841529602) := by decide +kernel
private theorem ug_w62_7045_stage0 : pluckerUGFast 230 74 74 36 304 27 = (24385350, 1841529602) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_stage0 root_ug_w62_7045_stage0 cm_ug_w62_7045_stage0 rl_ug_w62_7045_stage0
  rw [show 74 + 304 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_0]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_1]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_2]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_3]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_4]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_5]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_6]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_7]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_8]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_9]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_10]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_11]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_12]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage0_13]
  exact ug_w62_7045_stage0_14
private def cML_other_w62_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_other_w62_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366, 1424]
private theorem cMF_other_w62_7045_stage0 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem root_other_w62_7045_stage0 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem cm_other_w62_7045_stage0 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_other_w62_7045_stage0 := by decide +kernel
private theorem rl_other_w62_7045_stage0 : buildRInf 36 1443 200 1 = rIL_other_w62_7045_stage0 := by decide +kernel
private theorem other_w62_7045_stage0_0 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 352 0 0 = (316183, 12277103) := by decide +kernel
private theorem other_w62_7045_stage0_1 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 326 316183 12277103 = (2180331, 89468925) := by decide +kernel
private theorem other_w62_7045_stage0_2 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 300 2180331 89468925 = (6619389, 287651416) := by decide +kernel
private theorem other_w62_7045_stage0_3 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 274 6619389 287651416 = (11582900, 594274369) := by decide +kernel
private theorem other_w62_7045_stage0_4 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 248 11582900 594274369 = (15570663, 944412352) := by decide +kernel
private theorem other_w62_7045_stage0_5 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 222 15570663 944412352 = (18582958, 1287311051) := by decide +kernel
private theorem other_w62_7045_stage0_6 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 196 18582958 1287311051 = (20619785, 1572246130) := by decide +kernel
private theorem other_w62_7045_stage0_7 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 170 20619785 1572246130 = (21683545, 1748869470) := by decide +kernel
private theorem other_w62_7045_stage0_8 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 144 21683545 1748869470 = (21927030, 1795645521) := by decide +kernel
private theorem other_w62_7045_stage0_9 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 118 21927030 1795645521 = (21927799, 1795816101) := by decide +kernel
private theorem other_w62_7045_stage0_10 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 92 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w62_7045_stage0_11 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 66 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w62_7045_stage0_12 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 40 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w62_7045_stage0_13 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 26 14 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w62_7045_stage0_14 : pluckerChunk 230 74 74 36 304 36 37 cML_other_w62_7045_stage0 rIL_other_w62_7045_stage0 1443 14 0 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem other_w62_7045_stage0 : pluckerUGFast 230 74 74 36 304 36 = (21927799, 1795816101) := by
  apply pluckerUGFast_of_chunk cMF_other_w62_7045_stage0 root_other_w62_7045_stage0 cm_other_w62_7045_stage0 rl_other_w62_7045_stage0
  rw [show 74 + 304 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_0]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_1]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_2]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_3]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_4]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_5]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_6]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_7]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_8]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_9]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_10]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_11]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_12]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage0_13]
  exact other_w62_7045_stage0_14
theorem w62_7045_stage0 : skewCheck 351 390 25000 36 ⟨169,230,74,74,36,27,223⟩ = true :=
  skewCheck_of_vals stats_w62_7045_stage0 rank_w62_7045_stage0 other_w62_7045_stage0 ug_w62_7045_stage0 (by decide +kernel)

private theorem stats_w62_7045_stage1 : triStatsFast 218 70 70 34 = (238280, 30002560, 10797080) := by decide +kernel
private theorem rank_w62_7045_stage1_0 : triRankChunk 160 70 70 34 70 149 0 = 603044 := by decide +kernel
private theorem rank_w62_7045_stage1_1 : triRankChunk 160 70 70 34 70 79 603044 = 4998920 := by decide +kernel
private theorem rank_w62_7045_stage1_2 : triRankChunk 160 70 70 34 70 9 4998920 = 11010800 := by decide +kernel
private theorem rank_w62_7045_stage1_3 : triRankChunk 160 70 70 34 9 0 11010800 = 11036210 := by decide +kernel
private theorem rank_w62_7045_stage1 : triRankFastB 160 218 70 70 34 = 11036210 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_stage1_0]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_stage1_1]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w62_7045_stage1_2]
  exact rank_w62_7045_stage1_3
private def cML_ug_w62_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_ug_w62_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285]
private theorem cMF_ug_w62_7045_stage1 : cFastB 70 70 34 288 70 70 = 1295 := by decide +kernel
private theorem root_ug_w62_7045_stage1 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem cm_ug_w62_7045_stage1 : buildCMid 70 70 34 288 (nmin (218 + 1) 70) 0 = cML_ug_w62_7045_stage1 := by decide +kernel
private theorem rl_ug_w62_7045_stage1 : buildRInf 14 1295 200 1 = rIL_ug_w62_7045_stage1 := by decide +kernel
private theorem ug_w62_7045_stage1_0 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 332 0 0 = (333473, 5611787) := by decide +kernel
private theorem ug_w62_7045_stage1_1 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 306 333473 5611787 = (2307861, 43920843) := by decide +kernel
private theorem ug_w62_7045_stage1_2 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 280 2307861 43920843 = (6904612, 150190477) := by decide +kernel
private theorem ug_w62_7045_stage1_3 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 254 6904612 150190477 = (11754321, 343492564) := by decide +kernel
private theorem ug_w62_7045_stage1_4 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 228 11754321 343492564 = (15749021, 603545506) := by decide +kernel
private theorem ug_w62_7045_stage1_5 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 202 15749021 603545506 = (18868306, 887484421) := by decide +kernel
private theorem ug_w62_7045_stage1_6 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 176 18868306 887484421 = (21112171, 1149787956) := by decide +kernel
private theorem ug_w62_7045_stage1_7 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 150 21112171 1149787956 = (22480632, 1344936515) := by decide +kernel
private theorem ug_w62_7045_stage1_8 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 124 22480632 1344936515 = (23021886, 1435799279) := by decide +kernel
private theorem ug_w62_7045_stage1_9 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 98 23021886 1435799279 = (23081781, 1447297534) := by decide +kernel
private theorem ug_w62_7045_stage1_10 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 72 23081781 1447297534 = (23081781, 1447297534) := by decide +kernel
private theorem ug_w62_7045_stage1_11 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 46 23081781 1447297534 = (23081781, 1447297534) := by decide +kernel
private theorem ug_w62_7045_stage1_12 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 26 20 23081781 1447297534 = (23081781, 1447297534) := by decide +kernel
private theorem ug_w62_7045_stage1_13 : pluckerChunk 218 70 70 34 288 14 35 cML_ug_w62_7045_stage1 rIL_ug_w62_7045_stage1 1295 20 0 23081781 1447297534 = (23081781, 1447297534) := by decide +kernel
private theorem ug_w62_7045_stage1 : pluckerUGFast 218 70 70 34 288 14 = (23081781, 1447297534) := by
  apply pluckerUGFast_of_chunk cMF_ug_w62_7045_stage1 root_ug_w62_7045_stage1 cm_ug_w62_7045_stage1 rl_ug_w62_7045_stage1
  rw [show 70 + 288 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_0]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_1]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_2]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_3]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_4]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_5]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_6]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_7]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_8]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_9]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_10]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_11]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w62_7045_stage1_12]
  exact ug_w62_7045_stage1_13
private def cML_other_w62_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_other_w62_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 971, 1024, 1077, 1131, 1185, 1240]
private theorem cMF_other_w62_7045_stage1 : cFastB 70 70 34 288 70 70 = 1295 := by decide +kernel
private theorem root_other_w62_7045_stage1 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem cm_other_w62_7045_stage1 : buildCMid 70 70 34 288 (nmin (218 + 1) 70) 0 = cML_other_w62_7045_stage1 := by decide +kernel
private theorem rl_other_w62_7045_stage1 : buildRInf 34 1295 200 1 = rIL_other_w62_7045_stage1 := by decide +kernel
private theorem other_w62_7045_stage1_0 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 332 0 0 = (298893, 11008227) := by decide +kernel
private theorem other_w62_7045_stage1_1 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 306 298893 11008227 = (2052801, 80138463) := by decide +kernel
private theorem other_w62_7045_stage1_2 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 280 2052801 80138463 = (6078370, 255246436) := by decide +kernel
private theorem other_w62_7045_stage1_3 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 254 6078370 255246436 = (10143822, 512513140) := by decide +kernel
private theorem other_w62_7045_stage1_4 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 228 10143822 512513140 = (13333827, 797346325) := by decide +kernel
private theorem other_w62_7045_stage1_5 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 202 13333827 797346325 = (15648412, 1064221570) := by decide +kernel
private theorem other_w62_7045_stage1_6 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 176 15648412 1064221570 = (17087577, 1267616979) := by decide +kernel
private theorem other_w62_7045_stage1_7 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 150 17087577 1267616979 = (17672058, 1365440712) := by decide +kernel
private theorem other_w62_7045_stage1_8 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 124 17672058 1365440712 = (17723142, 1375286407) := by decide +kernel
private theorem other_w62_7045_stage1_9 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 98 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
private theorem other_w62_7045_stage1_10 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 72 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
private theorem other_w62_7045_stage1_11 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 46 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
private theorem other_w62_7045_stage1_12 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 26 20 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
private theorem other_w62_7045_stage1_13 : pluckerChunk 218 70 70 34 288 34 35 cML_other_w62_7045_stage1 rIL_other_w62_7045_stage1 1295 20 0 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
private theorem other_w62_7045_stage1 : pluckerUGFast 218 70 70 34 288 34 = (17723142, 1375286407) := by
  apply pluckerUGFast_of_chunk cMF_other_w62_7045_stage1 root_other_w62_7045_stage1 cm_other_w62_7045_stage1 rl_other_w62_7045_stage1
  rw [show 70 + 288 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_0]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_1]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_2]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_3]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_4]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_5]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_6]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_7]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_8]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_9]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_10]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_11]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w62_7045_stage1_12]
  exact other_w62_7045_stage1_13
theorem w62_7045_stage1 : skewCheck 351 390 25000 34 ⟨160,218,70,70,34,14,191⟩ = true :=
  skewCheck_of_vals stats_w62_7045_stage1 rank_w62_7045_stage1 other_w62_7045_stage1 ug_w62_7045_stage1 (by decide +kernel)

theorem w62_7045_window_dimensions : windowCheck win704562 = true :=
  windowCheck_of_rows (W := win704562) (by decide) (by decide) (by decide) w62_7045_row0 w62_7045_row0 w62_7045_row0 w62_7045_row0 w62_7045_row0 w62_7045_row0 w62_7045_row6 w62_7045_row7 w62_7045_row8 w62_7045_row9 w62_7045_row10 w62_7045_row10

#print axioms w62_7045_window_dimensions

end Koala7000.MiddleBanks
