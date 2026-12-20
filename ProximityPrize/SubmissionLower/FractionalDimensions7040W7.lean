import ProximityPrize.SubmissionLower.FractionalDimensions7040W6
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704007 : WindowCert :=
  { lo := 1761, hi := 2030
    ones := ![
    ⟨192,261,84,83,38,3,110658⟩,
    ⟨192,261,84,83,38,3,110658⟩,
    ⟨192,261,84,83,38,3,110658⟩,
    ⟨192,261,84,83,38,3,110658⟩,
    ⟨192,261,84,83,38,3,110658⟩,
    ⟨192,261,84,83,38,3,110658⟩,
    ⟨246,335,108,107,51,8,106903⟩,
    ⟨252,343,110,110,51,8,12362⟩,
    ⟨267,363,117,116,54,10,823232⟩,
    ⟨247,336,110,110,52,1,797⟩]
    h0 := ⟨70,95,30,30,14,2,101⟩
    h1 := ⟨70,95,30,30,14,2,101⟩
    mI := 0
    skI := ⟨70,203,65,65,30,315,1⟩
    mT := 0
    skT := ⟨70,202,69,69,32,300,1⟩
    mU := 0
    skU := ⟨70,202,69,69,32,300,1⟩
  }

private theorem stats_r0 : triStatsFast 261 84 83 38 = (403082, 60778459, 21840856) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 192 84 83 38 70 192 0 = 718413 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 192 84 83 38 70 122 718413 = 5959557 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 192 84 83 38 70 52 5959557 = 18702257 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 192 84 83 38 52 0 18702257 = 22445382 := by decide +kernel
private theorem rank_r0 : triRankFastB 192 261 84 83 38 = 22445382 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 70 + 192 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 192 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1130, 1167, 1203, 1238, 1272, 1305, 1337, 1368, 1398, 1427, 1455, 1482, 1508, 1533, 1557, 1580, 1602, 1623, 1643, 1662, 1680, 1697, 1713, 1728, 1742, 1755, 1767, 1778, 1788, 1797, 1805, 1812, 1818, 1823, 1827, 1830]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831]
private theorem cMF_ug_r0 : cFastB 84 83 38 345 83 84 = 1832 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1832 = 42 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 84 83 38 345 (nmin (261 + 1) 83) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 3 1832 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 403 0 0 = (426839, 2486392) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 377 426839 2486392 = (2996523, 24022770) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 351 2996523 24022770 = (9337029, 95642646) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 325 9337029 95642646 = (18876519, 257004199) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 299 18876519 257004199 = (27821914, 544434113) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 273 27821914 544434113 = (35703018, 970543106) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 247 35703018 970543106 = (42364786, 1500016888) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 221 42364786 1500016888 = (47788126, 2071219702) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 195 47788126 2071219702 = (51973034, 2619753532) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 169 51973034 2619753532 = (54919511, 3081220085) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 143 54919511 3081220085 = (56651020, 3395816145) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 117 56651020 3395816145 = (57357882, 3541757803) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 91 57357882 3541757803 = (57461921, 3565779481) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 65 57461921 3565779481 = (57461921, 3565779481) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 39 57461921 3565779481 = (57461921, 3565779481) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 26 13 57461921 3565779481 = (57461921, 3565779481) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 261 84 83 38 345 3 42 cML_ug_r0 rIL_ug_r0 1832 13 0 57461921 3565779481 = (57461921, 3565779481) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 261 84 83 38 345 3 = (57461921, 3565779481) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 84 + 345 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 1761 2030 1 ⟨192,261,84,83,38,3,110658⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 335 108 107 51 = (850284, 164611788, 59460360) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 246 108 107 51 70 266 0 = 902753 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 246 108 107 51 70 196 902753 = 7463889 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 246 108 107 51 70 126 7463889 = 25682377 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 246 108 107 51 70 56 25682377 = 54112697 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 246 108 107 51 56 0 54112697 = 60426628 := by decide +kernel
private theorem rank_r6 : triRankFastB 246 335 108 107 51 = 60426628 := by
  apply triRankFastB_of_chunk
  rw [show 335 + 1 = 70 + 266 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 266 = 70 + 196 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 196 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  exact rank_r6_4
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1741, 1791, 1840, 1888, 1935, 1981, 2026, 2070, 2113, 2155, 2196, 2236, 2275, 2313, 2350, 2386, 2421, 2455, 2488, 2520, 2551, 2581, 2610, 2638, 2665, 2691, 2716, 2740, 2763, 2785, 2806, 2826, 2845, 2863, 2880, 2896, 2911, 2925, 2938, 2950, 2961, 2971, 2980, 2988, 2995, 3001, 3006, 3010, 3013]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972]
private theorem cMF_ug_r6 : cFastB 108 107 51 443 107 108 = 3015 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 3015 = 54 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 108 107 51 443 (nmin (335 + 1) 107) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 8 3015 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 525 0 0 = (546140, 5910680) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 499 546140 5910680 = (3876480, 50418123) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 473 3876480 50418123 = (12225369, 186035910) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 447 12225369 186035910 = (27408261, 478360722) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 421 27408261 478360722 = (47388821, 997577025) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 395 47388821 997577025 = (66146957, 1799364512) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 369 66146957 1799364512 = (83152217, 2900751640) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 343 83152217 2900751640 = (98176970, 4250834415) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 317 98176970 4250834415 = (111164477, 5754328576) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 291 111164477 5754328576 = (122113844, 7305389477) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 265 122113844 7305389477 = (131025071, 8798033838) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 239 131025071 8798033838 = (137898158, 10126278379) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 213 137898158 10126278379 = (142734019, 11184352746) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 187 142734019 11184352746 = (145619642, 11888597129) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 161 145619642 11888597129 = (146905849, 12235215004) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 135 146905849 12235215004 = (147181436, 12316729255) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 109 147181436 12316729255 = (147183177, 12317294567) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 83 147183177 12317294567 = (147183177, 12317294567) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 57 147183177 12317294567 = (147183177, 12317294567) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 31 147183177 12317294567 = (147183177, 12317294567) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 26 5 147183177 12317294567 = (147183177, 12317294567) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 335 108 107 51 443 8 54 cML_ug_r6 rIL_ug_r6 3015 5 0 147183177 12317294567 = (147183177, 12317294567) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 335 108 107 51 443 8 = (147183177, 12317294567) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 108 + 443 = 26 + 525 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 525 = 26 + 499 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 499 = 26 + 473 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 473 = 26 + 447 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 447 = 26 + 421 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 421 = 26 + 395 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 395 = 26 + 369 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 369 = 26 + 343 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 343 = 26 + 317 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 317 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  exact ug_r6_21
private theorem r6 : rowCheck 1761 2030 1 ⟨246,335,108,107,51,8,106903⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 343 110 110 51 = (901680, 178615060, 64176606) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 252 110 110 51 70 274 0 = 904841 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 252 110 110 51 70 204 904841 = 7514948 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 252 110 110 51 70 134 7514948 = 25976629 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 252 110 110 51 70 64 25976629 = 56443961 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 252 110 110 51 64 0 56443961 = 65739729 := by decide +kernel
private theorem rank_r7 : triRankFastB 252 343 110 110 51 = 65739729 := by
  apply triRankFastB_of_chunk
  rw [show 343 + 1 = 70 + 274 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 274 = 70 + 204 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 204 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  exact rank_r7_4
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1794, 1845, 1895, 1944, 1992, 2039, 2085, 2130, 2174, 2217, 2259, 2300, 2340, 2379, 2417, 2454, 2490, 2525, 2559, 2592, 2624, 2655, 2685, 2714, 2742, 2769, 2795, 2820, 2844, 2867, 2889, 2910, 2930, 2949, 2967, 2984, 3000, 3015, 3029, 3042, 3054, 3065, 3075, 3084, 3092, 3099, 3105, 3110, 3114, 3117, 3119]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084]
private theorem cMF_ug_r7 : cFastB 110 110 51 453 110 110 = 3120 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 3120 = 55 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 110 110 51 453 (nmin (343 + 1) 110) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 8 3120 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 537 0 0 = (559972, 6060256) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 511 559972 6060256 = (3978504, 51741339) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 485 3978504 51741339 = (12560249, 191103518) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 459 12560249 191103518 = (28190965, 491899466) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 433 28190965 491899466 = (49354055, 1027845875) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 407 49354055 1027845875 = (69447555, 1859094755) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 381 69447555 1859094755 = (87769775, 3010809534) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 355 87769775 3010809534 = (104063400, 4439270450) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 329 104063400 4439270450 = (118250560, 6050330030) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 303 118250560 6050330030 = (130328600, 7734749130) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 277 130328600 7734749130 = (140297520, 9382853510) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 251 140297520 9382853510 = (148157320, 10884968930) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 225 148157320 10884968930 = (153908005, 12131422305) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 199 153908005 12131422305 = (157586450, 13021949609) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 173 157586450 13021949609 = (159459334, 13522764673) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 147 159459334 13522764673 = (160045114, 13694715756) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 121 160045114 13694715756 = (160080010, 13705884857) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 95 160080010 13705884857 = (160080010, 13705884857) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 69 160080010 13705884857 = (160080010, 13705884857) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 43 160080010 13705884857 = (160080010, 13705884857) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 26 17 160080010 13705884857 = (160080010, 13705884857) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 343 110 110 51 453 8 55 cML_ug_r7 rIL_ug_r7 3120 17 0 160080010 13705884857 = (160080010, 13705884857) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 343 110 110 51 453 8 = (160080010, 13705884857) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 110 + 453 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  exact ug_r7_21
private theorem r7 : rowCheck 1761 2030 1 ⟨252,343,110,110,51,8,12362⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 363 117 116 54 = (1075113, 225528720, 81357681) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 267 117 116 54 70 294 0 = 990184 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 267 117 116 54 70 224 990184 = 8061436 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 267 117 116 54 70 154 8061436 = 27847191 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 267 117 116 54 70 84 27847191 = 63287342 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 267 117 116 54 70 14 63287342 = 82948177 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 267 117 116 54 14 0 82948177 = 83092237 := by decide +kernel
private theorem rank_r8 : triRankFastB 267 363 117 116 54 = 83092237 := by
  apply triRankFastB_of_chunk
  rw [show 363 + 1 = 70 + 294 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 294 = 70 + 224 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 224 = 70 + 154 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 154 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  exact rank_r8_5
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1980, 2035, 2089, 2142, 2194, 2245, 2295, 2344, 2392, 2439, 2485, 2530, 2574, 2617, 2659, 2700, 2740, 2779, 2817, 2854, 2890, 2925, 2959, 2992, 3024, 3055, 3085, 3114, 3142, 3169, 3195, 3220, 3244, 3267, 3289, 3310, 3330, 3349, 3367, 3384, 3400, 3415, 3429, 3442, 3454, 3465, 3475, 3484, 3492, 3499, 3505, 3510, 3514, 3517]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495]
private theorem cMF_ug_r8 : cFastB 117 116 54 480 116 117 = 3519 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 3519 = 59 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 117 116 54 480 (nmin (363 + 1) 116) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 10 3519 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 571 0 0 = (591094, 7578990) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 545 591094 7578990 = (4208058, 63134691) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 519 4208058 63134691 = (13313729, 229133094) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 493 13313729 229133094 = (29952049, 582265738) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 467 29952049 582265738 = (54340320, 1207588531) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 441 54340320 1207588531 = (78669302, 2176323883) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 415 78669302 2176323883 = (101094947, 3528051594) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 389 101094947 3528051594 = (121293497, 5232421733) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 363 121293497 5232421733 = (139126312, 7196776567) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 337 139126312 7196776567 = (154580283, 9299811449) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 311 154580283 9299811449 = (167655410, 11417826491) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 285 167655410 11417826491 = (178351693, 13427121805) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 259 178351693 13427121805 = (186669132, 15203997503) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 233 186669132 15203997503 = (192608642, 16624985911) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 207 192608642 16624985911 = (196264138, 17592350217) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 181 196264138 17592350217 = (198016694, 18101016402) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 155 198016694 18101016402 = (198490258, 18251129190) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 129 198490258 18251129190 = (198504842, 18256155899) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 103 198504842 18256155899 = (198504842, 18256155899) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 77 198504842 18256155899 = (198504842, 18256155899) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 51 198504842 18256155899 = (198504842, 18256155899) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 26 25 198504842 18256155899 = (198504842, 18256155899) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 363 117 116 54 480 10 59 cML_ug_r8 rIL_ug_r8 3519 25 0 198504842 18256155899 = (198504842, 18256155899) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 363 117 116 54 480 10 = (198504842, 18256155899) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 117 + 480 = 26 + 571 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 571 = 26 + 545 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 545 = 26 + 519 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 519 = 26 + 493 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 493 = 26 + 467 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 467 = 26 + 441 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 441 = 26 + 415 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 415 = 26 + 389 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 389 = 26 + 363 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 363 = 26 + 337 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 337 = 26 + 311 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 311 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  exact ug_r8_22
private theorem r8 : rowCheck 1761 2030 1 ⟨267,363,117,116,54,10,823232⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 336 110 110 52 = (881814, 171575363, 62793658) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 247 110 110 52 70 267 0 = 985281 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 247 110 110 52 70 197 985281 = 7868342 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 247 110 110 52 70 127 7868342 = 26781732 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 247 110 110 52 70 57 26781732 = 56175532 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 247 110 110 52 57 0 56175532 = 62836042 := by decide +kernel
private theorem rank_r9 : triRankFastB 247 336 110 110 52 = 62836042 := by
  apply triRankFastB_of_chunk
  rw [show 336 + 1 = 70 + 267 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 267 = 70 + 197 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 197 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  exact rank_r9_4
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1696, 1749, 1801, 1852, 1902, 1951, 1999, 2046, 2092, 2137, 2181, 2224, 2266, 2307, 2347, 2386, 2424, 2461, 2497, 2532, 2566, 2599, 2631, 2662, 2692, 2721, 2749, 2776, 2802, 2827, 2851, 2874, 2896, 2917, 2937, 2956, 2974, 2991, 3007, 3022, 3036, 3049, 3061, 3072, 3082, 3091, 3099, 3106, 3112, 3117, 3121, 3124, 3126]
private def rIL_ug_r9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206, 2253, 2301, 2349, 2398, 2447, 2497, 2547, 2598, 2649, 2701, 2753, 2806, 2859, 2913, 2967, 3022, 3077]
private theorem cMF_ug_r9 : cFastB 110 110 52 446 110 110 = 3127 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 3127 = 55 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 110 110 52 446 (nmin (336 + 1) 110) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 1 3127 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 530 0 0 = (559972, 2140452) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 504 559972 2140452 = (3978504, 23891811) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 478 3978504 23891811 = (12560249, 103181775) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 452 12560249 103181775 = (28190965, 294562711) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 426 28190965 294562711 = (49480748, 663434422) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 400 49480748 663434422 = (70006776, 1273774704) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 374 70006776 1273774704 = (89055479, 2178133046) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 348 89055479 2178133046 = (106229064, 3383462822) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 322 106229064 3383462822 = (121324024, 4826273081) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 296 121324024 4826273081 = (134305369, 6402932542) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 270 134305369 6402932542 = (145172862, 8003555527) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 244 145172862 8003555527 = (153926503, 9518221732) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 218 153926503 9518221732 = (160566297, 10837011918) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 192 160566297 10837011918 = (165112683, 11854888089) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 166 165112683 11854888089 = (167735173, 12507644449) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 140 167735173 12507644449 = (168829227, 12807801307) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 114 168829227 12807801307 = (169018793, 12864778917) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 88 169018793 12864778917 = (169018843, 12864795537) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 62 169018843 12864795537 = (169018843, 12864795537) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 36 169018843 12864795537 = (169018843, 12864795537) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 26 10 169018843 12864795537 = (169018843, 12864795537) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 336 110 110 52 446 1 55 cML_ug_r9 rIL_ug_r9 3127 10 0 169018843 12864795537 = (169018843, 12864795537) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 336 110 110 52 446 1 = (169018843, 12864795537) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 110 + 446 = 26 + 530 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 530 = 26 + 504 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 504 = 26 + 478 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 478 = 26 + 452 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 452 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  exact ug_r9_21
private theorem r9 : rowCheck 1761 2030 1 ⟨247,336,110,110,52,1,797⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 95 30 30 14 = (20655, 1130585, 398170) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 70 30 30 14 70 26 0 = 278644 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 70 30 30 14 26 0 278644 = 425199 := by decide +kernel
private theorem rank_r10 : triRankFastB 70 95 30 30 14 = 425199 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_ug_r10 : cFastB 30 30 14 125 30 30 = 255 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 30 30 14 125 (nmin (95 + 1) 30) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 2 255 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 95 30 30 14 125 2 15 cML_ug_r10 rIL_ug_r10 255 26 129 0 0 = (141554, 686258) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 95 30 30 14 125 2 15 cML_ug_r10 rIL_ug_r10 255 26 103 141554 686258 = (587863, 6014296) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 95 30 30 14 125 2 15 cML_ug_r10 rIL_ug_r10 255 26 77 587863 6014296 = (888197, 16340777) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 95 30 30 14 125 2 15 cML_ug_r10 rIL_ug_r10 255 26 51 888197 16340777 = (1016861, 23892021) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 95 30 30 14 125 2 15 cML_ug_r10 rIL_ug_r10 255 26 25 1016861 23892021 = (1027485, 24730585) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 95 30 30 14 125 2 15 cML_ug_r10 rIL_ug_r10 255 25 0 1027485 24730585 = (1027485, 24730585) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 95 30 30 14 125 2 = (1027485, 24730585) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 30 + 125 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 1761 2030 2 ⟨70,95,30,30,14,2,101⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w7_stage0 : triStatsFast 203 65 65 30 = (191394, 22431786, 8030860) := by decide +kernel
private theorem rank_w7_stage0_0 : triRankChunk 149 65 65 30 70 134 0 = 559098 := by decide +kernel
private theorem rank_w7_stage0_1 : triRankChunk 149 65 65 30 70 64 559098 = 4599680 := by decide +kernel
private theorem rank_w7_stage0_2 : triRankChunk 149 65 65 30 64 0 4599680 = 8263965 := by decide +kernel
private theorem rank_w7_stage0 : triRankFastB 149 203 65 65 30 = 8263965 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage0_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage0_1]
  exact rank_w7_stage0_2
private def cML_ug_w7_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_ug_w7_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w7_stage0 : cFastB 65 65 30 268 65 65 = 1116 := by decide +kernel
private theorem root_ug_w7_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_ug_w7_stage0 : buildCMid 65 65 30 268 (nmin (203 + 1) 65) 0 = cML_ug_w7_stage0 := by decide +kernel
private theorem rl_ug_w7_stage0 : buildRInf 65 1116 200 1 = rIL_ug_w7_stage0 := by decide +kernel
private theorem ug_w7_stage0_0 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 307 0 0 = (219359, 14880410) := by decide +kernel
private theorem ug_w7_stage0_1 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 281 219359 14880410 = (1466163, 102728436) := by decide +kernel
private theorem ug_w7_stage0_2 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 255 1466163 102728436 = (4008125, 296717662) := by decide +kernel
private theorem ug_w7_stage0_3 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 229 4008125 296717662 = (6117999, 505032418) := by decide +kernel
private theorem ug_w7_stage0_4 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 203 6117999 505032418 = (7473457, 674063462) := by decide +kernel
private theorem ug_w7_stage0_5 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 177 7473457 674063462 = (8081060, 765555546) := by decide +kernel
private theorem ug_w7_stage0_6 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 151 8081060 765555546 = (8153800, 778314554) := by decide +kernel
private theorem ug_w7_stage0_7 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 125 8153800 778314554 = (8153800, 778314554) := by decide +kernel
private theorem ug_w7_stage0_8 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 99 8153800 778314554 = (8153800, 778314554) := by decide +kernel
private theorem ug_w7_stage0_9 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 73 8153800 778314554 = (8153800, 778314554) := by decide +kernel
private theorem ug_w7_stage0_10 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 47 8153800 778314554 = (8153800, 778314554) := by decide +kernel
private theorem ug_w7_stage0_11 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 26 21 8153800 778314554 = (8153800, 778314554) := by decide +kernel
private theorem ug_w7_stage0_12 : pluckerChunk 203 65 65 30 268 65 33 cML_ug_w7_stage0 rIL_ug_w7_stage0 1116 21 0 8153800 778314554 = (8153800, 778314554) := by decide +kernel
private theorem ug_w7_stage0 : pluckerUGFast 203 65 65 30 268 65 = (8153800, 778314554) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage0 root_ug_w7_stage0 cm_ug_w7_stage0 rl_ug_w7_stage0
  rw [show 65 + 268 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage0_11]
  exact ug_w7_stage0_12
private def cML_other_w7_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_other_w7_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w7_stage0 : cFastB 65 65 30 268 65 65 = 1116 := by decide +kernel
private theorem root_other_w7_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_other_w7_stage0 : buildCMid 65 65 30 268 (nmin (203 + 1) 65) 0 = cML_other_w7_stage0 := by decide +kernel
private theorem rl_other_w7_stage0 : buildRInf 4 1116 200 1 = rIL_other_w7_stage0 := by decide +kernel
private theorem other_w7_stage0_0 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 307 0 0 = (324828, 2218152) := by decide +kernel
private theorem other_w7_stage0_1 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 281 324828 2218152 = (2244096, 20270283) := by decide +kernel
private theorem other_w7_stage0_2 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 255 2244096 20270283 = (6431861, 77182213) := by decide +kernel
private theorem other_w7_stage0_3 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 229 6431861 77182213 = (10577485, 195014291) := by decide +kernel
private theorem other_w7_stage0_4 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 203 10577485 195014291 = (14033128, 374046055) := by decide +kernel
private theorem other_w7_stage0_5 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 177 14033128 374046055 = (16736166, 583680233) := by decide +kernel
private theorem other_w7_stage0_6 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 151 16736166 583680233 = (18684788, 784875227) := by decide +kernel
private theorem other_w7_stage0_7 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 125 18684788 784875227 = (19879389, 938457869) := by decide +kernel
private theorem other_w7_stage0_8 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 99 19879389 938457869 = (20376613, 1014562123) := by decide +kernel
private theorem other_w7_stage0_9 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 73 20376613 1014562123 = (20445189, 1026642310) := by decide +kernel
private theorem other_w7_stage0_10 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 47 20445189 1026642310 = (20445189, 1026642310) := by decide +kernel
private theorem other_w7_stage0_11 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 26 21 20445189 1026642310 = (20445189, 1026642310) := by decide +kernel
private theorem other_w7_stage0_12 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w7_stage0 rIL_other_w7_stage0 1116 21 0 20445189 1026642310 = (20445189, 1026642310) := by decide +kernel
private theorem other_w7_stage0 : pluckerUGFast 203 65 65 30 268 4 = (20445189, 1026642310) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage0 root_other_w7_stage0 cm_other_w7_stage0 rl_other_w7_stage0
  rw [show 65 + 268 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage0_11]
  exact other_w7_stage0_12
theorem w7_stage0 : skewCheck 1761 2030 25000 4 ⟨149,203,65,65,30,65,131⟩ = true :=
  skewCheck_of_vals stats_w7_stage0 rank_w7_stage0 other_w7_stage0 ug_w7_stage0 (by decide +kernel)

private theorem stats_w7_stage1 : triStatsFast 198 62 62 29 = (171360, 19533425, 6867130) := by decide +kernel
private theorem rank_w7_stage1_0 : triRankChunk 145 62 62 29 70 129 0 = 503631 := by decide +kernel
private theorem rank_w7_stage1_1 : triRankChunk 145 62 62 29 70 59 503631 = 4249391 := by decide +kernel
private theorem rank_w7_stage1_2 : triRankChunk 145 62 62 29 59 0 4249391 = 7207821 := by decide +kernel
private theorem rank_w7_stage1 : triRankFastB 145 198 62 62 29 = 7207821 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage1_0]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage1_1]
  exact rank_w7_stage1_2
private def cML_ug_w7_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_ug_w7_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_ug_w7_stage1 : cFastB 62 62 29 260 62 62 = 1020 := by decide +kernel
private theorem root_ug_w7_stage1 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem cm_ug_w7_stage1 : buildCMid 62 62 29 260 (nmin (198 + 1) 62) 0 = cML_ug_w7_stage1 := by decide +kernel
private theorem rl_ug_w7_stage1 : buildRInf 48 1020 200 1 = rIL_ug_w7_stage1 := by decide +kernel
private theorem ug_w7_stage1_0 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 296 0 0 = (240107, 12205591) := by decide +kernel
private theorem ug_w7_stage1_1 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 270 240107 12205591 = (1619199, 85909929) := by decide +kernel
private theorem ug_w7_stage1_2 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 244 1619199 85909929 = (4317181, 249386323) := by decide +kernel
private theorem ug_w7_stage1_3 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 218 4317181 249386323 = (6533707, 436280511) := by decide +kernel
private theorem ug_w7_stage1_4 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 192 6533707 436280511 = (8060713, 604667171) := by decide +kernel
private theorem ug_w7_stage1_5 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 166 8060713 604667171 = (8898280, 718699657) := by decide +kernel
private theorem ug_w7_stage1_6 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 140 8898280 718699657 = (9111701, 753144874) := by decide +kernel
private theorem ug_w7_stage1_7 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 114 9111701 753144874 = (9112705, 753334824) := by decide +kernel
private theorem ug_w7_stage1_8 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 88 9112705 753334824 = (9112705, 753334824) := by decide +kernel
private theorem ug_w7_stage1_9 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 62 9112705 753334824 = (9112705, 753334824) := by decide +kernel
private theorem ug_w7_stage1_10 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 36 9112705 753334824 = (9112705, 753334824) := by decide +kernel
private theorem ug_w7_stage1_11 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 26 10 9112705 753334824 = (9112705, 753334824) := by decide +kernel
private theorem ug_w7_stage1_12 : pluckerChunk 198 62 62 29 260 48 31 cML_ug_w7_stage1 rIL_ug_w7_stage1 1020 10 0 9112705 753334824 = (9112705, 753334824) := by decide +kernel
private theorem ug_w7_stage1 : pluckerUGFast 198 62 62 29 260 48 = (9112705, 753334824) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage1 root_ug_w7_stage1 cm_ug_w7_stage1 rl_ug_w7_stage1
  rw [show 62 + 260 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage1_11]
  exact ug_w7_stage1_12
private def cML_other_w7_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_other_w7_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987]
private theorem cMF_other_w7_stage1 : cFastB 62 62 29 260 62 62 = 1020 := by decide +kernel
private theorem root_other_w7_stage1 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem cm_other_w7_stage1 : buildCMid 62 62 29 260 (nmin (198 + 1) 62) 0 = cML_other_w7_stage1 := by decide +kernel
private theorem rl_other_w7_stage1 : buildRInf 9 1020 200 1 = rIL_other_w7_stage1 := by decide +kernel
private theorem other_w7_stage1_0 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 296 0 0 = (307538, 3638032) := by decide +kernel
private theorem other_w7_stage1_1 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 270 307538 3638032 = (2116566, 29709213) := by decide +kernel
private theorem other_w7_stage1_2 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 244 2116566 29709213 = (5824463, 104046508) := by decide +kernel
private theorem other_w7_stage1_3 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 218 5824463 104046508 = (9215584, 239107921) := by decide +kernel
private theorem other_w7_stage1_4 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 192 9215584 239107921 = (11926500, 416140751) := by decide +kernel
private theorem other_w7_stage1_5 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 166 11926500 416140751 = (13947896, 600374333) := by decide +kernel
private theorem other_w7_stage1_6 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 140 13947896 600374333 = (15279772, 755953627) := by decide +kernel
private theorem other_w7_stage1_7 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 114 15279772 755953627 = (15929943, 848216899) := by decide +kernel
private theorem other_w7_stage1_8 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 88 15929943 848216899 = (16065208, 870646158) := by decide +kernel
private theorem other_w7_stage1_9 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 62 16065208 870646158 = (16065538, 870709466) := by decide +kernel
private theorem other_w7_stage1_10 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 36 16065538 870709466 = (16065538, 870709466) := by decide +kernel
private theorem other_w7_stage1_11 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 26 10 16065538 870709466 = (16065538, 870709466) := by decide +kernel
private theorem other_w7_stage1_12 : pluckerChunk 198 62 62 29 260 9 31 cML_other_w7_stage1 rIL_other_w7_stage1 1020 10 0 16065538 870709466 = (16065538, 870709466) := by decide +kernel
private theorem other_w7_stage1 : pluckerUGFast 198 62 62 29 260 9 = (16065538, 870709466) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage1 root_other_w7_stage1 cm_other_w7_stage1 rl_other_w7_stage1
  rw [show 62 + 260 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage1_11]
  exact other_w7_stage1_12
theorem w7_stage1 : skewCheck 1761 2030 25000 9 ⟨145,198,62,62,29,48,146⟩ = true :=
  skewCheck_of_vals stats_w7_stage1 rank_w7_stage1 other_w7_stage1 ug_w7_stage1 (by decide +kernel)

private theorem stats_w7_stage2 : triStatsFast 191 60 60 27 = (154224, 16964878, 5963048) := by decide +kernel
private theorem rank_w7_stage2_0 : triRankChunk 140 60 60 27 70 122 0 = 494237 := by decide +kernel
private theorem rank_w7_stage2_1 : triRankChunk 140 60 60 27 70 52 494237 = 4098099 := by decide +kernel
private theorem rank_w7_stage2_2 : triRankChunk 140 60 60 27 52 0 4098099 = 6269251 := by decide +kernel
private theorem rank_w7_stage2 : triRankFastB 140 191 60 60 27 = 6269251 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage2_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage2_1]
  exact rank_w7_stage2_2
private def cML_ug_w7_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_ug_w7_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug_w7_stage2 : cFastB 60 60 27 251 60 60 = 952 := by decide +kernel
private theorem root_ug_w7_stage2 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_ug_w7_stage2 : buildCMid 60 60 27 251 (nmin (191 + 1) 60) 0 = cML_ug_w7_stage2 := by decide +kernel
private theorem rl_ug_w7_stage2 : buildRInf 37 952 200 1 = rIL_ug_w7_stage2 := by decide +kernel
private theorem ug_w7_stage2_0 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 285 0 0 = (247023, 9839766) := by decide +kernel
private theorem ug_w7_stage2_1 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 259 247023 9839766 = (1670211, 70239696) := by decide +kernel
private theorem ug_w7_stage2_2 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 233 1670211 70239696 = (4328699, 204902389) := by decide +kernel
private theorem ug_w7_stage2_3 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 207 4328699 204902389 = (6475909, 366211329) := by decide +kernel
private theorem ug_w7_stage2_4 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 181 6475909 366211329 = (7979567, 518187413) := by decide +kernel
private theorem ug_w7_stage2_5 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 155 7979567 518187413 = (8839674, 627365615) := by decide +kernel
private theorem ug_w7_stage2_6 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 129 8839674 627365615 = (9094643, 666183972) := by decide +kernel
private theorem ug_w7_stage2_7 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 103 9094643 666183972 = (9098363, 666847674) := by decide +kernel
private theorem ug_w7_stage2_8 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 77 9098363 666847674 = (9098363, 666847674) := by decide +kernel
private theorem ug_w7_stage2_9 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 51 9098363 666847674 = (9098363, 666847674) := by decide +kernel
private theorem ug_w7_stage2_10 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 26 25 9098363 666847674 = (9098363, 666847674) := by decide +kernel
private theorem ug_w7_stage2_11 : pluckerChunk 191 60 60 27 251 37 30 cML_ug_w7_stage2 rIL_ug_w7_stage2 952 25 0 9098363 666847674 = (9098363, 666847674) := by decide +kernel
private theorem ug_w7_stage2 : pluckerUGFast 191 60 60 27 251 37 = (9098363, 666847674) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage2 root_ug_w7_stage2 cm_ug_w7_stage2 rl_ug_w7_stage2
  rw [show 60 + 251 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_0]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_1]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_2]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_3]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_4]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_5]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_6]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_7]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_8]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_9]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage2_10]
  exact ug_w7_stage2_11
private def cML_other_w7_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_other_w7_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917]
private theorem cMF_other_w7_stage2 : cFastB 60 60 27 251 60 60 = 952 := by decide +kernel
private theorem root_other_w7_stage2 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_other_w7_stage2 : buildCMid 60 60 27 251 (nmin (191 + 1) 60) 0 = cML_other_w7_stage2 := by decide +kernel
private theorem rl_other_w7_stage2 : buildRInf 13 952 200 1 = rIL_other_w7_stage2 := by decide +kernel
private theorem other_w7_stage2_0 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 285 0 0 = (288519, 4567422) := by decide +kernel
private theorem other_w7_stage2_1 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 259 288519 4567422 = (1976283, 35654640) := by decide +kernel
private theorem other_w7_stage2_2 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 233 1976283 35654640 = (5232373, 118724905) := by decide +kernel
private theorem other_w7_stage2_3 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 207 5232373 118724905 = (8043596, 254072548) := by decide +kernel
private theorem other_w7_stage2_4 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 181 8043596 254072548 = (10211944, 414583444) := by decide +kernel
private theorem other_w7_stage2_5 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 155 10211944 414583444 = (11736740, 566860660) := by decide +kernel
private theorem other_w7_stage2_6 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 129 11736740 566860660 = (12618000, 677441464) := by decide +kernel
private theorem other_w7_stage2_7 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 103 12618000 677441464 = (12903241, 720317152) := by decide +kernel
private theorem other_w7_stage2_8 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 77 12903241 720317152 = (12915400, 722432767) := by decide +kernel
private theorem other_w7_stage2_9 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 51 12915400 722432767 = (12915400, 722432767) := by decide +kernel
private theorem other_w7_stage2_10 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 26 25 12915400 722432767 = (12915400, 722432767) := by decide +kernel
private theorem other_w7_stage2_11 : pluckerChunk 191 60 60 27 251 13 30 cML_other_w7_stage2 rIL_other_w7_stage2 952 25 0 12915400 722432767 = (12915400, 722432767) := by decide +kernel
private theorem other_w7_stage2 : pluckerUGFast 191 60 60 27 251 13 = (12915400, 722432767) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage2 root_other_w7_stage2 cm_other_w7_stage2 rl_other_w7_stage2
  rw [show 60 + 251 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_0]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_1]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_2]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_3]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_4]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_5]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_6]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_7]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_8]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_9]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage2_10]
  exact other_w7_stage2_11
theorem w7_stage2 : skewCheck 1761 2030 25000 13 ⟨140,191,60,60,27,37,151⟩ = true :=
  skewCheck_of_vals stats_w7_stage2 rank_w7_stage2 other_w7_stage2 ug_w7_stage2 (by decide +kernel)

private theorem stats_w7_stage3 : triStatsFast 176 56 55 26 = (124592, 12647821, 4500595) := by decide +kernel
private theorem rank_w7_stage3_0 : triRankChunk 129 56 55 26 70 107 0 = 481475 := by decide +kernel
private theorem rank_w7_stage3_1 : triRankChunk 129 56 55 26 70 37 481475 = 3753456 := by decide +kernel
private theorem rank_w7_stage3_2 : triRankChunk 129 56 55 26 37 0 3753456 = 4659401 := by decide +kernel
private theorem rank_w7_stage3 : triRankFastB 129 176 56 55 26 = 4659401 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage3_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage3_1]
  exact rank_w7_stage3_2
private def cML_ug_w7_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834]
private def rIL_ug_w7_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811]
private theorem cMF_ug_w7_stage3 : cFastB 56 55 26 232 55 56 = 836 := by decide +kernel
private theorem root_ug_w7_stage3 : Nat.sqrt 836 = 28 := by decide +kernel
private theorem cm_ug_w7_stage3 : buildCMid 56 55 26 232 (nmin (176 + 1) 55) 0 = cML_ug_w7_stage3 := by decide +kernel
private theorem rl_ug_w7_stage3 : buildRInf 29 836 200 1 = rIL_ug_w7_stage3 := by decide +kernel
private theorem ug_w7_stage3_0 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 262 0 0 = (234920, 7478540) := by decide +kernel
private theorem ug_w7_stage3_1 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 236 234920 7478540 = (1580940, 53845503) := by decide +kernel
private theorem ug_w7_stage3_2 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 210 1580940 53845503 = (3814792, 154428932) := by decide +kernel
private theorem ug_w7_stage3_3 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 184 3814792 154428932 = (5515998, 274435676) := by decide +kernel
private theorem ug_w7_stage3_4 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 158 5515998 274435676 = (6652068, 383987404) := by decide +kernel
private theorem ug_w7_stage3_5 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 132 6652068 383987404 = (7223412, 453744796) := by decide +kernel
private theorem ug_w7_stage3_6 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 106 7223412 453744796 = (7322533, 468240960) := by decide +kernel
private theorem ug_w7_stage3_7 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 80 7322533 468240960 = (7322533, 468240960) := by decide +kernel
private theorem ug_w7_stage3_8 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 54 7322533 468240960 = (7322533, 468240960) := by decide +kernel
private theorem ug_w7_stage3_9 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 28 7322533 468240960 = (7322533, 468240960) := by decide +kernel
private theorem ug_w7_stage3_10 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 26 2 7322533 468240960 = (7322533, 468240960) := by decide +kernel
private theorem ug_w7_stage3_11 : pluckerChunk 176 56 55 26 232 29 28 cML_ug_w7_stage3 rIL_ug_w7_stage3 836 2 0 7322533 468240960 = (7322533, 468240960) := by decide +kernel
private theorem ug_w7_stage3 : pluckerUGFast 176 56 55 26 232 29 = (7322533, 468240960) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage3 root_ug_w7_stage3 cm_ug_w7_stage3 rl_ug_w7_stage3
  rw [show 56 + 232 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_0]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_1]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_2]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_3]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_4]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_5]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_6]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_7]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_8]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_9]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage3_10]
  exact ug_w7_stage3_11
private def cML_other_w7_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834]
private def rIL_other_w7_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807]
private theorem cMF_other_w7_stage3 : cFastB 56 55 26 232 55 56 = 836 := by decide +kernel
private theorem root_other_w7_stage3 : Nat.sqrt 836 = 28 := by decide +kernel
private theorem cm_other_w7_stage3 : buildCMid 56 55 26 232 (nmin (176 + 1) 55) 0 = cML_other_w7_stage3 := by decide +kernel
private theorem rl_other_w7_stage3 : buildRInf 14 836 200 1 = rIL_other_w7_stage3 := by decide +kernel
private theorem other_w7_stage3_0 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 262 0 0 = (260855, 4390805) := by decide +kernel
private theorem other_w7_stage3_1 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 236 260855 4390805 = (1772235, 33760203) := by decide +kernel
private theorem other_w7_stage3_2 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 210 1772235 33760203 = (4352940, 108341140) := by decide +kernel
private theorem other_w7_stage3_3 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 184 4352940 108341140 = (6421838, 219060190) := by decide +kernel
private theorem other_w7_stage3_4 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 158 6421838 219060190 = (7925600, 338444208) := by decide +kernel
private theorem other_w7_stage3_5 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 132 7925600 338444208 = (8864226, 437106122) := by decide +kernel
private theorem other_w7_stage3_6 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 106 8864226 437106122 = (9247681, 487024741) := by decide +kernel
private theorem other_w7_stage3_7 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 80 9247681 487024741 = (9282901, 492430062) := by decide +kernel
private theorem other_w7_stage3_8 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 54 9282901 492430062 = (9282901, 492430062) := by decide +kernel
private theorem other_w7_stage3_9 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 28 9282901 492430062 = (9282901, 492430062) := by decide +kernel
private theorem other_w7_stage3_10 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 26 2 9282901 492430062 = (9282901, 492430062) := by decide +kernel
private theorem other_w7_stage3_11 : pluckerChunk 176 56 55 26 232 14 28 cML_other_w7_stage3 rIL_other_w7_stage3 836 2 0 9282901 492430062 = (9282901, 492430062) := by decide +kernel
private theorem other_w7_stage3 : pluckerUGFast 176 56 55 26 232 14 = (9282901, 492430062) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage3 root_other_w7_stage3 cm_other_w7_stage3 rl_other_w7_stage3
  rw [show 56 + 232 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_0]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_1]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_2]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_3]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_4]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_5]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_6]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_7]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_8]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_9]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage3_10]
  exact other_w7_stage3_11
theorem w7_stage3 : skewCheck 1761 2030 25000 14 ⟨129,176,56,55,26,29,149⟩ = true :=
  skewCheck_of_vals stats_w7_stage3 rank_w7_stage3 other_w7_stage3 ug_w7_stage3 (by decide +kernel)

private theorem stats_w7_stage4 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem rank_w7_stage4_0 : triRankChunk 125 54 54 25 70 101 0 = 474609 := by decide +kernel
private theorem rank_w7_stage4_1 : triRankChunk 125 54 54 25 70 31 474609 = 3533336 := by decide +kernel
private theorem rank_w7_stage4_2 : triRankChunk 125 54 54 25 31 0 3533336 = 4089121 := by decide +kernel
private theorem rank_w7_stage4 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage4_0]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage4_1]
  exact rank_w7_stage4_2
private def cML_ug_w7_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_ug_w7_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747]
private theorem cMF_ug_w7_stage4 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem root_ug_w7_stage4 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_ug_w7_stage4 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_ug_w7_stage4 := by decide +kernel
private theorem rl_ug_w7_stage4 : buildRInf 25 780 200 1 = rIL_ug_w7_stage4 := by decide +kernel
private theorem ug_w7_stage4_0 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 252 0 0 = (231462, 6442680) := by decide +kernel
private theorem ug_w7_stage4_1 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 226 231462 6442680 = (1555434, 46757337) := by decide +kernel
private theorem ug_w7_stage4_2 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 200 1555434 46757337 = (3606034, 133619682) := by decide +kernel
private theorem ug_w7_stage4_3 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 174 3606034 133619682 = (5138526, 238081000) := by decide +kernel
private theorem ug_w7_stage4_4 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 148 5138526 238081000 = (6143738, 332594302) := by decide +kernel
private theorem ug_w7_stage4_5 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 122 6143738 332594302 = (6622585, 389848776) := by decide +kernel
private theorem ug_w7_stage4_6 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 96 6622585 389848776 = (6688228, 399256972) := by decide +kernel
private theorem ug_w7_stage4_7 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 70 6688228 399256972 = (6688228, 399256972) := by decide +kernel
private theorem ug_w7_stage4_8 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 44 6688228 399256972 = (6688228, 399256972) := by decide +kernel
private theorem ug_w7_stage4_9 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 26 18 6688228 399256972 = (6688228, 399256972) := by decide +kernel
private theorem ug_w7_stage4_10 : pluckerChunk 170 54 54 25 224 25 27 cML_ug_w7_stage4 rIL_ug_w7_stage4 780 18 0 6688228 399256972 = (6688228, 399256972) := by decide +kernel
private theorem ug_w7_stage4 : pluckerUGFast 170 54 54 25 224 25 = (6688228, 399256972) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage4 root_ug_w7_stage4 cm_ug_w7_stage4 rl_ug_w7_stage4
  rw [show 54 + 224 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage4_9]
  exact ug_w7_stage4_10
private def cML_other_w7_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_other_w7_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem cMF_other_w7_stage4 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem root_other_w7_stage4 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_other_w7_stage4 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_other_w7_stage4 := by decide +kernel
private theorem rl_other_w7_stage4 : buildRInf 16 780 200 1 = rIL_other_w7_stage4 := by decide +kernel
private theorem other_w7_stage4_0 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 252 0 0 = (247023, 4652283) := by decide +kernel
private theorem other_w7_stage4_1 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 226 247023 4652283 = (1670211, 35165265) := by decide +kernel
private theorem other_w7_stage4_2 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 200 1670211 35165265 = (3917840, 108476068) := by decide +kernel
private theorem other_w7_stage4_3 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 174 3917840 108476068 = (5654198, 209273414) := by decide +kernel
private theorem other_w7_stage4_4 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 148 5654198 209273414 = (6863276, 310723776) := by decide +kernel
private theorem other_w7_stage4_5 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 122 6863276 310723776 = (7545075, 385408591) := by decide +kernel
private theorem other_w7_stage4_6 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 96 7545075 385408591 = (7737293, 411184840) := by decide +kernel
private theorem other_w7_stage4_7 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 70 7737293 411184840 = (7740047, 411621779) := by decide +kernel
private theorem other_w7_stage4_8 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 44 7740047 411621779 = (7740047, 411621779) := by decide +kernel
private theorem other_w7_stage4_9 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 26 18 7740047 411621779 = (7740047, 411621779) := by decide +kernel
private theorem other_w7_stage4_10 : pluckerChunk 170 54 54 25 224 16 27 cML_other_w7_stage4 rIL_other_w7_stage4 780 18 0 7740047 411621779 = (7740047, 411621779) := by decide +kernel
private theorem other_w7_stage4 : pluckerUGFast 170 54 54 25 224 16 = (7740047, 411621779) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage4 root_other_w7_stage4 cm_other_w7_stage4 rl_other_w7_stage4
  rw [show 54 + 224 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage4_9]
  exact other_w7_stage4_10
theorem w7_stage4 : skewCheck 1761 2030 25000 16 ⟨125,170,54,54,25,25,155⟩ = true :=
  skewCheck_of_vals stats_w7_stage4 rank_w7_stage4 other_w7_stage4 ug_w7_stage4 (by decide +kernel)

private theorem stats_w7_stage5 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem rank_w7_stage5_0 : triRankChunk 125 54 54 25 70 101 0 = 474609 := by decide +kernel
private theorem rank_w7_stage5_1 : triRankChunk 125 54 54 25 70 31 474609 = 3533336 := by decide +kernel
private theorem rank_w7_stage5_2 : triRankChunk 125 54 54 25 31 0 3533336 = 4089121 := by decide +kernel
private theorem rank_w7_stage5 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage5_0]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage5_1]
  exact rank_w7_stage5_2
private def cML_ug_w7_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_ug_w7_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762]
private theorem cMF_ug_w7_stage5 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem root_ug_w7_stage5 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_ug_w7_stage5 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_ug_w7_stage5 := by decide +kernel
private theorem rl_ug_w7_stage5 : buildRInf 22 780 200 1 = rIL_ug_w7_stage5 := by decide +kernel
private theorem ug_w7_stage5_0 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 252 0 0 = (236649, 5877003) := by decide +kernel
private theorem ug_w7_stage5_1 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 226 236649 5877003 = (1593693, 43122867) := by decide +kernel
private theorem ug_w7_stage5_2 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 200 1593693 43122867 = (3707529, 126049071) := by decide +kernel
private theorem ug_w7_stage5_3 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 174 3707529 126049071 = (5304163, 229820921) := by decide +kernel
private theorem ug_w7_stage5_4 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 148 5304163 229820921 = (6373517, 326980139) := by decide +kernel
private theorem ug_w7_stage5_5 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 122 6373517 326980139 = (6915847, 390136708) := by decide +kernel
private theorem ug_w7_stage5_6 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 96 6915847 390136708 = (7013191, 403807446) := by decide +kernel
private theorem ug_w7_stage5_7 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 70 7013191 403807446 = (7013191, 403807446) := by decide +kernel
private theorem ug_w7_stage5_8 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 44 7013191 403807446 = (7013191, 403807446) := by decide +kernel
private theorem ug_w7_stage5_9 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 26 18 7013191 403807446 = (7013191, 403807446) := by decide +kernel
private theorem ug_w7_stage5_10 : pluckerChunk 170 54 54 25 224 22 27 cML_ug_w7_stage5 rIL_ug_w7_stage5 780 18 0 7013191 403807446 = (7013191, 403807446) := by decide +kernel
private theorem ug_w7_stage5 : pluckerUGFast 170 54 54 25 224 22 = (7013191, 403807446) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage5 root_ug_w7_stage5 cm_ug_w7_stage5 rl_ug_w7_stage5
  rw [show 54 + 224 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage5_9]
  exact ug_w7_stage5_10
private def cML_other_w7_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_other_w7_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762]
private theorem cMF_other_w7_stage5 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem root_other_w7_stage5 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem cm_other_w7_stage5 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_other_w7_stage5 := by decide +kernel
private theorem rl_other_w7_stage5 : buildRInf 19 780 200 1 = rIL_other_w7_stage5 := by decide +kernel
private theorem other_w7_stage5_0 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 252 0 0 = (241836, 5280204) := by decide +kernel
private theorem other_w7_stage5_1 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 226 241836 5280204 = (1631952, 39258843) := by decide +kernel
private theorem other_w7_stage5_2 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 200 1631952 39258843 = (3811244, 117696235) := by decide +kernel
private theorem other_w7_stage5_3 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 174 3811244 117696235 = (5475296, 220284955) := by decide +kernel
private theorem other_w7_stage5_4 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 148 5475296 220284955 = (6612068, 319766779) := by decide +kernel
private theorem other_w7_stage5_5 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 122 6612068 319766779 = (7221599, 388726813) := by decide +kernel
private theorem other_w7_stage5_6 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 96 7221599 388726813 = (7360777, 407857274) := by decide +kernel
private theorem other_w7_stage5_7 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 70 7360777 407857274 = (7361029, 407898695) := by decide +kernel
private theorem other_w7_stage5_8 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 44 7361029 407898695 = (7361029, 407898695) := by decide +kernel
private theorem other_w7_stage5_9 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 26 18 7361029 407898695 = (7361029, 407898695) := by decide +kernel
private theorem other_w7_stage5_10 : pluckerChunk 170 54 54 25 224 19 27 cML_other_w7_stage5 rIL_other_w7_stage5 780 18 0 7361029 407898695 = (7361029, 407898695) := by decide +kernel
private theorem other_w7_stage5 : pluckerUGFast 170 54 54 25 224 19 = (7361029, 407898695) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage5 root_other_w7_stage5 cm_other_w7_stage5 rl_other_w7_stage5
  rw [show 54 + 224 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage5_9]
  exact other_w7_stage5_10
theorem w7_stage5 : skewCheck 1761 2030 25000 19 ⟨125,170,54,54,25,22,160⟩ = true :=
  skewCheck_of_vals stats_w7_stage5 rank_w7_stage5 other_w7_stage5 ug_w7_stage5 (by decide +kernel)

private theorem stats_w7_stage6 : triStatsFast 171 51 51 21 = (99913, 9775447, 3255406) := by decide +kernel
private theorem rank_w7_stage6_0 : triRankChunk 125 51 51 21 70 102 0 = 377242 := by decide +kernel
private theorem rank_w7_stage6_1 : triRankChunk 125 51 51 21 70 32 377242 = 3062737 := by decide +kernel
private theorem rank_w7_stage6_2 : triRankChunk 125 51 51 21 32 0 3062737 = 3650340 := by decide +kernel
private theorem rank_w7_stage6 : triRankFastB 125 171 51 51 21 = 3650340 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage6_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage6_1]
  exact rank_w7_stage6_2
private def cML_ug_w7_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672, 676, 679, 681]
private def rIL_ug_w7_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666]
private theorem cMF_ug_w7_stage6 : cFastB 51 51 21 222 51 51 = 682 := by decide +kernel
private theorem root_ug_w7_stage6 : Nat.sqrt 682 = 26 := by decide +kernel
private theorem cm_ug_w7_stage6 : buildCMid 51 51 21 222 (nmin (171 + 1) 51) 0 = cML_ug_w7_stage6 := by decide +kernel
private theorem rl_ug_w7_stage6 : buildRInf 20 682 200 1 = rIL_ug_w7_stage6 := by decide +kernel
private theorem ug_w7_stage6_0 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 247 0 0 = (241836, 5522040) := by decide +kernel
private theorem ug_w7_stage6_1 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 221 241836 5522040 = (1622582, 40757851) := by decide +kernel
private theorem ug_w7_stage6_2 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 195 1622582 40757851 = (3508351, 116061713) := by decide +kernel
private theorem ug_w7_stage6_3 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 169 3508351 116061713 = (4933333, 209886834) := by decide +kernel
private theorem ug_w7_stage6_4 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 143 4933333 209886834 = (5897283, 298282999) := by decide +kernel
private theorem ug_w7_stage6_5 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 117 5897283 298282999 = (6400240, 357280366) := by decide +kernel
private theorem ug_w7_stage6_6 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 91 6400240 357280366 = (6499312, 371272514) := by decide +kernel
private theorem ug_w7_stage6_7 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 65 6499312 371272514 = (6499312, 371272514) := by decide +kernel
private theorem ug_w7_stage6_8 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 39 6499312 371272514 = (6499312, 371272514) := by decide +kernel
private theorem ug_w7_stage6_9 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 26 13 6499312 371272514 = (6499312, 371272514) := by decide +kernel
private theorem ug_w7_stage6_10 : pluckerChunk 171 51 51 21 222 20 26 cML_ug_w7_stage6 rIL_ug_w7_stage6 682 13 0 6499312 371272514 = (6499312, 371272514) := by decide +kernel
private theorem ug_w7_stage6 : pluckerUGFast 171 51 51 21 222 20 = (6499312, 371272514) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage6 root_ug_w7_stage6 cm_ug_w7_stage6 rl_ug_w7_stage6
  rw [show 51 + 222 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage6_9]
  exact ug_w7_stage6_10
private def cML_other_w7_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672, 676, 679, 681]
private def rIL_other_w7_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem cMF_other_w7_stage6 : cFastB 51 51 21 222 51 51 = 682 := by decide +kernel
private theorem root_other_w7_stage6 : Nat.sqrt 682 = 26 := by decide +kernel
private theorem cm_other_w7_stage6 : buildCMid 51 51 21 222 (nmin (171 + 1) 51) 0 = cML_other_w7_stage6 := by decide +kernel
private theorem rl_other_w7_stage6 : buildRInf 21 682 200 1 = rIL_other_w7_stage6 := by decide +kernel
private theorem other_w7_stage6_0 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 247 0 0 = (240107, 5722702) := by decide +kernel
private theorem other_w7_stage6_1 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 221 240107 5722702 = (1609899, 42050262) := by decide +kernel
private theorem other_w7_stage6_2 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 195 1609899 42050262 = (3476671, 118597642) := by decide +kernel
private theorem other_w7_stage6_3 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 169 3476671 118597642 = (4882491, 212685857) := by decide +kernel
private theorem other_w7_stage6_4 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 143 4882491 212685857 = (5827279, 300348692) := by decide +kernel
private theorem other_w7_stage6_5 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 117 5827279 300348692 = (6311116, 357621116) := by decide +kernel
private theorem other_w7_stage6_6 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 91 6311116 357621116 = (6398800, 370088383) := by decide +kernel
private theorem other_w7_stage6_7 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 65 6398800 370088383 = (6398800, 370088383) := by decide +kernel
private theorem other_w7_stage6_8 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 39 6398800 370088383 = (6398800, 370088383) := by decide +kernel
private theorem other_w7_stage6_9 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 26 13 6398800 370088383 = (6398800, 370088383) := by decide +kernel
private theorem other_w7_stage6_10 : pluckerChunk 171 51 51 21 222 21 26 cML_other_w7_stage6 rIL_other_w7_stage6 682 13 0 6398800 370088383 = (6398800, 370088383) := by decide +kernel
private theorem other_w7_stage6 : pluckerUGFast 171 51 51 21 222 21 = (6398800, 370088383) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage6 root_other_w7_stage6 cm_other_w7_stage6 rl_other_w7_stage6
  rw [show 51 + 222 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage6_9]
  exact other_w7_stage6_10
theorem w7_stage6 : skewCheck 1761 2030 25000 21 ⟨125,171,51,51,21,20,188⟩ = true :=
  skewCheck_of_vals stats_w7_stage6 rank_w7_stage6 other_w7_stage6 ug_w7_stage6 (by decide +kernel)

private theorem stats_w7_stage7 : triStatsFast 158 49 49 20 = (84735, 7696920, 2645930) := by decide +kernel
private theorem rank_w7_stage7_0 : triRankChunk 116 49 49 20 70 89 0 = 404513 := by decide +kernel
private theorem rank_w7_stage7_1 : triRankChunk 116 49 49 20 70 19 404513 = 2735464 := by decide +kernel
private theorem rank_w7_stage7_2 : triRankChunk 116 49 49 20 19 0 2735464 = 2871789 := by decide +kernel
private theorem rank_w7_stage7 : triRankFastB 116 158 49 49 20 = 2871789 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage7_0]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage7_1]
  exact rank_w7_stage7_2
private def cML_ug_w7_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 440, 459, 477, 494, 510, 525, 539, 552, 564, 575, 585, 594, 602, 609, 615, 620, 624, 627, 629]
private def rIL_ug_w7_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601]
private theorem cMF_ug_w7_stage7 : cFastB 49 49 20 207 49 49 = 630 := by decide +kernel
private theorem root_ug_w7_stage7 : Nat.sqrt 630 = 25 := by decide +kernel
private theorem cm_ug_w7_stage7 : buildCMid 49 49 20 207 (nmin (158 + 1) 49) 0 = cML_ug_w7_stage7 := by decide +kernel
private theorem rl_ug_w7_stage7 : buildRInf 15 630 200 1 = rIL_ug_w7_stage7 := by decide +kernel
private theorem ug_w7_stage7_0 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 230 0 0 = (228004, 4066460) := by decide +kernel
private theorem ug_w7_stage7_1 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 204 228004 4066460 = (1506794, 30521345) := by decide +kernel
private theorem ug_w7_stage7_2 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 178 1506794 30521345 = (3113754, 88548941) := by decide +kernel
private theorem ug_w7_stage7_3 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 152 3113754 88548941 = (4295948, 161742022) := by decide +kernel
private theorem ug_w7_stage7_4 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 126 4295948 161742022 = (5052262, 228055451) := by decide +kernel
private theorem ug_w7_stage7_5 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 100 5052262 228055451 = (5384481, 265552894) := by decide +kernel
private theorem ug_w7_stage7_6 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 74 5384481 265552894 = (5417318, 270015774) := by decide +kernel
private theorem ug_w7_stage7_7 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 48 5417318 270015774 = (5417318, 270015774) := by decide +kernel
private theorem ug_w7_stage7_8 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 26 22 5417318 270015774 = (5417318, 270015774) := by decide +kernel
private theorem ug_w7_stage7_9 : pluckerChunk 158 49 49 20 207 15 25 cML_ug_w7_stage7 rIL_ug_w7_stage7 630 22 0 5417318 270015774 = (5417318, 270015774) := by decide +kernel
private theorem ug_w7_stage7 : pluckerUGFast 158 49 49 20 207 15 = (5417318, 270015774) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage7 root_ug_w7_stage7 cm_ug_w7_stage7 rl_ug_w7_stage7
  rw [show 49 + 207 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage7_8]
  exact ug_w7_stage7_9
private def cML_other_w7_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 440, 459, 477, 494, 510, 525, 539, 552, 564, 575, 585, 594, 602, 609, 615, 620, 624, 627, 629]
private def rIL_other_w7_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem cMF_other_w7_stage7 : cFastB 49 49 20 207 49 49 = 630 := by decide +kernel
private theorem root_other_w7_stage7 : Nat.sqrt 630 = 25 := by decide +kernel
private theorem cm_other_w7_stage7 : buildCMid 49 49 20 207 (nmin (158 + 1) 49) 0 = cML_other_w7_stage7 := by decide +kernel
private theorem rl_other_w7_stage7 : buildRInf 20 630 200 1 = rIL_other_w7_stage7 := by decide +kernel
private theorem other_w7_stage7_0 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 230 0 0 = (219359, 5009255) := by decide +kernel
private theorem other_w7_stage7_1 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 204 219359 5009255 = (1443794, 36488280) := by decide +kernel
private theorem other_w7_stage7_2 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 178 1443794 36488280 = (2958914, 99710684) := by decide +kernel
private theorem other_w7_stage7_3 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 152 2958914 99710684 = (4048184, 173364719) := by decide +kernel
private theorem other_w7_stage7_4 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 126 4048184 173364719 = (4711574, 235307054) := by decide +kernel
private theorem other_w7_stage7_5 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 100 4711574 235307054 = (4955645, 264194319) := by decide +kernel
private theorem other_w7_stage7_6 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 74 4955645 264194319 = (4965359, 265573503) := by decide +kernel
private theorem other_w7_stage7_7 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 48 4965359 265573503 = (4965359, 265573503) := by decide +kernel
private theorem other_w7_stage7_8 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 26 22 4965359 265573503 = (4965359, 265573503) := by decide +kernel
private theorem other_w7_stage7_9 : pluckerChunk 158 49 49 20 207 20 25 cML_other_w7_stage7 rIL_other_w7_stage7 630 22 0 4965359 265573503 = (4965359, 265573503) := by decide +kernel
private theorem other_w7_stage7 : pluckerUGFast 158 49 49 20 207 20 = (4965359, 265573503) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage7 root_other_w7_stage7 cm_other_w7_stage7 rl_other_w7_stage7
  rw [show 49 + 207 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage7_8]
  exact other_w7_stage7_9
theorem w7_stage7 : skewCheck 1761 2030 25000 20 ⟨116,158,49,49,20,15,159⟩ = true :=
  skewCheck_of_vals stats_w7_stage7 rank_w7_stage7 other_w7_stage7 ug_w7_stage7 (by decide +kernel)

private theorem stats_w7_stage8 : triStatsFast 152 47 47 20 = (76146, 6651848, 2291534) := by decide +kernel
private theorem rank_w7_stage8_0 : triRankChunk 111 47 47 20 70 83 0 = 383078 := by decide +kernel
private theorem rank_w7_stage8_1 : triRankChunk 111 47 47 20 70 13 383078 = 2406981 := by decide +kernel
private theorem rank_w7_stage8_2 : triRankChunk 111 47 47 20 13 0 2406981 = 2453391 := by decide +kernel
private theorem rank_w7_stage8 : triRankFastB 111 152 47 47 20 = 2453391 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 70 + 83 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage8_0]
  rw [show 83 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, rank_w7_stage8_1]
  exact rank_w7_stage8_2
private def cML_ug_w7_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_ug_w7_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585]
private theorem cMF_ug_w7_stage8 : cFastB 47 47 20 199 47 47 = 588 := by decide +kernel
private theorem root_ug_w7_stage8 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_ug_w7_stage8 : buildCMid 47 47 20 199 (nmin (152 + 1) 47) 0 = cML_ug_w7_stage8 := by decide +kernel
private theorem rl_ug_w7_stage8 : buildRInf 14 588 200 1 = rIL_ug_w7_stage8 := by decide +kernel
private theorem ug_w7_stage8_0 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 220 0 0 = (219359, 3693101) := by decide +kernel
private theorem ug_w7_stage8_1 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 194 219359 3693101 = (1427335, 27754673) := by decide +kernel
private theorem ug_w7_stage8_2 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 168 1427335 27754673 = (2842281, 79540596) := by decide +kernel
private theorem ug_w7_stage8_3 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 142 2842281 79540596 = (3860389, 143072870) := by decide +kernel
private theorem ug_w7_stage8_4 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 116 3860389 143072870 = (4481009, 197737376) := by decide +kernel
private theorem ug_w7_stage8_5 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 90 4481009 197737376 = (4710697, 223649217) := by decide +kernel
private theorem ug_w7_stage8_6 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 64 4710697 223649217 = (4721309, 225089368) := by decide +kernel
private theorem ug_w7_stage8_7 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 38 4721309 225089368 = (4721309, 225089368) := by decide +kernel
private theorem ug_w7_stage8_8 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 26 12 4721309 225089368 = (4721309, 225089368) := by decide +kernel
private theorem ug_w7_stage8_9 : pluckerChunk 152 47 47 20 199 14 24 cML_ug_w7_stage8 rIL_ug_w7_stage8 588 12 0 4721309 225089368 = (4721309, 225089368) := by decide +kernel
private theorem ug_w7_stage8 : pluckerUGFast 152 47 47 20 199 14 = (4721309, 225089368) := by
  apply pluckerUGFast_of_chunk cMF_ug_w7_stage8 root_ug_w7_stage8 cm_ug_w7_stage8 rl_ug_w7_stage8
  rw [show 47 + 199 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w7_stage8_8]
  exact ug_w7_stage8_9
private def cML_other_w7_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_other_w7_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560]
private theorem cMF_other_w7_stage8 : cFastB 47 47 20 199 47 47 = 588 := by decide +kernel
private theorem root_other_w7_stage8 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_other_w7_stage8 : buildCMid 47 47 20 199 (nmin (152 + 1) 47) 0 = cML_other_w7_stage8 := by decide +kernel
private theorem rl_other_w7_stage8 : buildRInf 20 588 200 1 = rIL_other_w7_stage8 := by decide +kernel
private theorem other_w7_stage8_0 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 220 0 0 = (208985, 4772585) := by decide +kernel
private theorem other_w7_stage8_1 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 194 208985 4772585 = (1352184, 34476568) := by decide +kernel
private theorem other_w7_stage8_2 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 168 1352184 34476568 = (2663857, 91367659) := by decide +kernel
private theorem other_w7_stage8_3 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 142 2663857 91367659 = (3578043, 154656339) := by decide +kernel
private theorem other_w7_stage8_4 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 116 3578043 154656339 = (4094741, 203673301) := by decide +kernel
private theorem other_w7_stage8_5 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 90 4094741 203673301 = (4234682, 220336669) := by decide +kernel
private theorem other_w7_stage8_6 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 64 4234682 220336669 = (4235301, 220426167) := by decide +kernel
private theorem other_w7_stage8_7 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 38 4235301 220426167 = (4235301, 220426167) := by decide +kernel
private theorem other_w7_stage8_8 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 26 12 4235301 220426167 = (4235301, 220426167) := by decide +kernel
private theorem other_w7_stage8_9 : pluckerChunk 152 47 47 20 199 20 24 cML_other_w7_stage8 rIL_other_w7_stage8 588 12 0 4235301 220426167 = (4235301, 220426167) := by decide +kernel
private theorem other_w7_stage8 : pluckerUGFast 152 47 47 20 199 20 = (4235301, 220426167) := by
  apply pluckerUGFast_of_chunk cMF_other_w7_stage8 root_other_w7_stage8 cm_other_w7_stage8 rl_other_w7_stage8
  rw [show 47 + 199 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w7_stage8_8]
  exact other_w7_stage8_9
theorem w7_stage8 : skewCheck 1761 2030 25000 20 ⟨111,152,47,47,20,14,164⟩ = true :=
  skewCheck_of_vals stats_w7_stage8 rank_w7_stage8 other_w7_stage8 ug_w7_stage8 (by decide +kernel)

theorem w7_window_dimensions : windowCheck win704007 = true :=
  windowCheck_of_rows (W := win704007) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w7_window_dimensions

end Koala7000.MiddleBanks
