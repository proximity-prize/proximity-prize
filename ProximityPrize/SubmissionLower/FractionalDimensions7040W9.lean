import ProximityPrize.SubmissionLower.FractionalDimensions7040W8
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704009 : WindowCert :=
  { lo := 2341, hi := 2600
    ones := ![
    ⟨203,276,88,88,41,3,110667⟩,
    ⟨203,276,88,88,41,3,110667⟩,
    ⟨203,276,88,88,41,3,110667⟩,
    ⟨203,276,88,88,41,3,110667⟩,
    ⟨203,276,88,88,41,3,110667⟩,
    ⟨203,276,88,88,41,3,110667⟩,
    ⟨273,371,121,121,57,8,79742⟩,
    ⟨273,371,121,121,57,8,79742⟩,
    ⟨273,371,121,121,57,8,79742⟩,
    ⟨265,360,119,119,56,2,1195⟩]
    h0 := ⟨61,83,26,26,12,2,89⟩
    h1 := ⟨61,83,26,26,12,2,89⟩
    mI := 0
    skI := ⟨128,186,59,59,27,228,2⟩
    mT := 0
    skT := ⟨65,202,69,69,32,240,2⟩
    mU := 0
    skU := ⟨65,202,69,69,32,240,2⟩
  }

private theorem stats_r0 : triStatsFast 276 88 88 41 = (469728, 74814936, 26738915) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 203 88 88 41 70 207 0 = 731303 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 203 88 88 41 70 137 731303 = 6151568 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 203 88 88 41 70 67 6151568 = 20247433 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 203 88 88 41 67 0 20247433 = 27683442 := by decide +kernel
private theorem rank_r0 : triRankFastB 203 276 88 88 41 = 27683442 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007]
private theorem cMF_ug_r0 : cFastB 88 88 41 364 88 88 = 2016 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 88 88 41 364 (nmin (276 + 1) 88) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 3 2016 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 426 0 0 = (452774, 2637172) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 400 452774 2637172 = (3187818, 25547325) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 374 3187818 25547325 = (9964929, 102004911) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 348 9964929 102004911 = (20909644, 275559276) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 322 20909644 275559276 = (31585739, 588743917) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 296 31585739 588743917 = (41162891, 1066410947) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 270 41162891 1066410947 = (49424184, 1683938903) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 244 49424184 1683938903 = (56323362, 2378030093) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 218 56323362 2378030093 = (61859724, 3077909195) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 192 61859724 3077909195 = (66033270, 3712709777) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 166 66033270 3712709777 = (68845455, 4211844761) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 140 68845455 4211844761 = (70370459, 4520521853) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 114 70370459 4520521853 = (70897011, 4640229960) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 88 70897011 4640229960 = (70939995, 4651063271) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 62 70939995 4651063271 = (70939995, 4651063271) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 36 70939995 4651063271 = (70939995, 4651063271) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 26 10 70939995 4651063271 = (70939995, 4651063271) := by decide +kernel
private theorem ug_r0_17 : pluckerChunk 276 88 88 41 364 3 44 cML_ug_r0 rIL_ug_r0 2016 10 0 70939995 4651063271 = (70939995, 4651063271) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 276 88 88 41 364 3 = (70939995, 4651063271) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 88 + 364 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_16]
  exact ug_r0_17
private theorem r0 : rowCheck 2341 2600 1 ⟨203,276,88,88,41,3,110667⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 371 121 121 57 = (1174355, 252175300, 92007459) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 273 121 121 57 70 302 0 = 1082589 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 273 121 121 57 70 232 1082589 = 8569509 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 273 121 121 57 70 162 8569509 = 29366628 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 273 121 121 57 70 92 29366628 = 67246079 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 273 121 121 57 70 22 67246079 = 92123750 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 273 121 121 57 22 0 92123750 = 92644424 := by decide +kernel
private theorem rank_r6 : triRankFastB 273 371 121 121 57 = 92644424 := by
  apply triRankFastB_of_chunk
  rw [show 371 + 1 = 70 + 302 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 302 = 70 + 232 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 232 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1885, 1943, 2001, 2059, 2117, 2174, 2230, 2285, 2339, 2392, 2444, 2495, 2545, 2594, 2642, 2689, 2735, 2780, 2824, 2867, 2909, 2950, 2990, 3029, 3067, 3104, 3140, 3175, 3209, 3242, 3274, 3305, 3335, 3364, 3392, 3419, 3445, 3470, 3494, 3517, 3539, 3560, 3580, 3599, 3617, 3634, 3650, 3665, 3679, 3692, 3704, 3715, 3725, 3734, 3742, 3749, 3755, 3760, 3764, 3767, 3769]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736]
private theorem cMF_ug_r6 : cFastB 121 121 57 492 121 121 = 3770 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 3770 = 61 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 121 121 57 492 (nmin (371 + 1) 121) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 8 3770 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 587 0 0 = (608384, 6583772) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 561 608384 6583772 = (4335588, 56372595) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 535 4335588 56372595 = (13732329, 208840146) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 509 13732329 208840146 = (30930429, 539285070) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 483 30930429 539285070 = (56970952, 1134077781) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 457 56970952 1134077781 = (84150492, 2072233500) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 431 84150492 2072233500 = (109487535, 3413612568) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 405 109487535 3413612568 = (132562289, 5160636046) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 379 132562289 5160636046 = (153146442, 7238908422) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 353 153146442 7238908422 = (171183006, 9527325163) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 327 171183006 9527325163 = (186671050, 11893517732) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 301 186671050 11893517732 = (199610574, 14204963089) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 275 199610574 14204963089 = (210001578, 16329138194) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 249 210001578 16329138194 = (217844062, 18133520007) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 223 217844062 18133520007 = (223166396, 19493219054) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 197 223166396 19493219054 = (226213440, 20348734686) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 171 226213440 20348734686 = (227485984, 20739048361) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 145 227485984 20739048361 = (227713432, 20814955096) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 119 227713432 20814955096 = (227713596, 20815015095) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 93 227713596 20815015095 = (227713596, 20815015095) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 67 227713596 20815015095 = (227713596, 20815015095) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 41 227713596 20815015095 = (227713596, 20815015095) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 26 15 227713596 20815015095 = (227713596, 20815015095) := by decide +kernel
private theorem ug_r6_23 : pluckerChunk 371 121 121 57 492 8 61 cML_ug_r6 rIL_ug_r6 3770 15 0 227713596 20815015095 = (227713596, 20815015095) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 371 121 121 57 492 8 = (227713596, 20815015095) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 121 + 492 = 26 + 587 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 587 = 26 + 561 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 561 = 26 + 535 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 535 = 26 + 509 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 509 = 26 + 483 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 483 = 26 + 457 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 457 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_22]
  exact ug_r6_23
private theorem r6 : rowCheck 2341 2600 1 ⟨273,371,121,121,57,8,79742⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r9 : triStatsFast 360 119 119 56 = (1099872, 229582016, 84703444) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 265 119 119 56 70 291 0 = 1124594 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 265 119 119 56 70 221 1124594 = 8691975 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 265 119 119 56 70 151 8691975 = 29466737 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 265 119 119 56 70 81 29466737 = 65916548 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 265 119 119 56 70 11 65916548 = 83999417 := by decide +kernel
private theorem rank_r9_5 : triRankChunk 265 119 119 56 11 0 83999417 = 84073062 := by decide +kernel
private theorem rank_r9 : triRankFastB 265 360 119 119 56 = 84073062 := by
  apply triRankFastB_of_chunk
  rw [show 360 + 1 = 70 + 291 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 291 = 70 + 221 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 221 = 70 + 151 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 151 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, rank_r9_4]
  exact rank_r9_5
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1710, 1767, 1824, 1881, 1938, 1995, 2052, 2108, 2163, 2217, 2270, 2322, 2373, 2423, 2472, 2520, 2567, 2613, 2658, 2702, 2745, 2787, 2828, 2868, 2907, 2945, 2982, 3018, 3053, 3087, 3120, 3152, 3183, 3213, 3242, 3270, 3297, 3323, 3348, 3372, 3395, 3417, 3438, 3458, 3477, 3495, 3512, 3528, 3543, 3557, 3570, 3582, 3593, 3603, 3612, 3620, 3627, 3633, 3638, 3642, 3645, 3647]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591]
private theorem cMF_ug_r9 : cFastB 119 119 56 479 119 119 = 3648 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 3648 = 60 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 119 119 56 479 (nmin (360 + 1) 119) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 2 3648 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 572 0 0 = (599739, 2891853) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 546 599739 2891853 = (4271823, 29914647) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 520 4271823 29914647 = (13523029, 124534717) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 494 13523029 124534717 = (30441239, 348175921) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 468 30441239 348175921 = (55729027, 775587438) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 442 55729027 775587438 = (81788479, 1482043003) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 416 81788479 1482043003 = (106311986, 2534581199) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 390 106311986 2534581199 = (128827259, 3968455927) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 364 128827259 3968455927 = (149004010, 5745776769) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 338 149004010 5745776769 = (166723764, 7763567609) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 312 166723764 7763567609 = (181977470, 9895154937) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 286 181977470 9895154937 = (194765128, 12012304257) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 260 194765128 12012304257 = (205086738, 13986781073) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 234 205086738 13986781073 = (212942376, 15690368521) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 208 212942376 15690368521 = (218365885, 17003539971) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 182 218365885 17003539971 = (221567551, 17859095801) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 156 221567551 17859095801 = (222986774, 18274689974) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 130 222986774 18274689974 = (223291442, 18372079395) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 104 223291442 18372079395 = (223293486, 18372793082) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 78 223293486 18372793082 = (223293486, 18372793082) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 52 223293486 18372793082 = (223293486, 18372793082) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 26 223293486 18372793082 = (223293486, 18372793082) := by decide +kernel
private theorem ug_r9_22 : pluckerChunk 360 119 119 56 479 2 60 cML_ug_r9 rIL_ug_r9 3648 26 0 223293486 18372793082 = (223293486, 18372793082) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 360 119 119 56 479 2 = (223293486, 18372793082) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 119 + 479 = 26 + 572 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 572 = 26 + 546 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 546 = 26 + 520 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 520 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_21]
  exact ug_r9_22
private theorem r9 : rowCheck 2341 2600 1 ⟨265,360,119,119,56,2,1195⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 83 26 26 12 = (13845, 661375, 230841) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 61 26 26 12 70 14 0 = 219677 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 61 26 26 12 14 0 219677 = 248329 := by decide +kernel
private theorem rank_r10 : triRankFastB 61 83 26 26 12 = 248329 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_ug_r10 : cFastB 26 26 12 109 26 26 = 195 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 26 26 12 109 (nmin (83 + 1) 26) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 2 195 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 109 0 0 = (120806, 586382) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 83 120806 586382 = (403828, 4675953) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 57 403828 4675953 = (559737, 10655537) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 31 559737 10655537 = (594001, 12717660) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 26 5 594001 12717660 = (594001, 12717660) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 83 26 26 12 109 2 13 cML_ug_r10 rIL_ug_r10 195 5 0 594001 12717660 = (594001, 12717660) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 83 26 26 12 109 2 = (594001, 12717660) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 2341 2600 2 ⟨61,83,26,26,12,2,89⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w9_stage0 : triStatsFast 186 59 59 27 = (145530, 15608824, 5538218) := by decide +kernel
private theorem rank_w9_stage0_0 : triRankChunk 137 59 59 27 70 117 0 = 514395 := by decide +kernel
private theorem rank_w9_stage0_1 : triRankChunk 137 59 59 27 70 47 514395 = 4109350 := by decide +kernel
private theorem rank_w9_stage0_2 : triRankChunk 137 59 59 27 47 0 4109350 = 5818015 := by decide +kernel
private theorem rank_w9_stage0 : triRankFastB 137 186 59 59 27 = 5818015 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 70 + 117 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage0_0]
  rw [show 117 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage0_1]
  exact rank_w9_stage0_2
private def cML_ug_w9_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_ug_w9_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug_w9_stage0 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem root_ug_w9_stage0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_ug_w9_stage0 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_ug_w9_stage0 := by decide +kernel
private theorem rl_ug_w9_stage0 : buildRInf 44 924 200 1 = rIL_ug_w9_stage0 := by decide +kernel
private theorem ug_w9_stage0_0 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 278 0 0 = (226275, 10597635) := by decide +kernel
private theorem ug_w9_stage0_1 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 252 226275 10597635 = (1517175, 74437053) := by decide +kernel
private theorem ug_w9_stage0_2 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 226 1517175 74437053 = (3835868, 209335690) := by decide +kernel
private theorem ug_w9_stage0_3 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 200 3835868 209335690 = (5623082, 357561404) := by decide +kernel
private theorem ug_w9_stage0_4 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 174 5623082 357561404 = (6785672, 484103742) := by decide +kernel
private theorem ug_w9_stage0_5 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 148 6785672 484103742 = (7326039, 556801689) := by decide +kernel
private theorem ug_w9_stage0_6 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 122 7326039 556801689 = (7395944, 567901650) := by decide +kernel
private theorem ug_w9_stage0_7 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 96 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w9_stage0_8 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 70 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w9_stage0_9 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 44 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w9_stage0_10 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 26 18 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w9_stage0_11 : pluckerChunk 186 59 59 27 245 44 30 cML_ug_w9_stage0 rIL_ug_w9_stage0 924 18 0 7395944 567901650 = (7395944, 567901650) := by decide +kernel
private theorem ug_w9_stage0 : pluckerUGFast 186 59 59 27 245 44 = (7395944, 567901650) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage0 root_ug_w9_stage0 cm_ug_w9_stage0 rl_ug_w9_stage0
  rw [show 59 + 245 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage0_10]
  exact ug_w9_stage0_11
private def cML_other_w9_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_other_w9_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem cMF_other_w9_stage0 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem root_other_w9_stage0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem cm_other_w9_stage0 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_other_w9_stage0 := by decide +kernel
private theorem rl_other_w9_stage0 : buildRInf 8 924 200 1 = rIL_other_w9_stage0 := by decide +kernel
private theorem other_w9_stage0_0 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 278 0 0 = (288519, 3124827) := by decide +kernel
private theorem other_w9_stage0_1 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 252 288519 3124827 = (1976283, 25773225) := by decide +kernel
private theorem other_w9_stage0_2 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 226 1976283 25773225 = (5181146, 90267107) := by decide +kernel
private theorem other_w9_stage0_3 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 200 5181146 90267107 = (7967613, 204864204) := by decide +kernel
private theorem other_w9_stage0_4 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 174 7967613 204864204 = (10134401, 349477322) := by decide +kernel
private theorem other_w9_stage0_5 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 148 10134401 349477322 = (11676565, 492144912) := by decide +kernel
private theorem other_w9_stage0_6 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 122 11676565 492144912 = (12594121, 600388617) := by decide +kernel
private theorem other_w9_stage0_7 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 96 12594121 600388617 = (12928791, 648084041) := by decide +kernel
private theorem other_w9_stage0_8 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 70 12928791 648084041 = (12954411, 652319856) := by decide +kernel
private theorem other_w9_stage0_9 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 44 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem other_w9_stage0_10 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 26 18 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem other_w9_stage0_11 : pluckerChunk 186 59 59 27 245 8 30 cML_other_w9_stage0 rIL_other_w9_stage0 924 18 0 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem other_w9_stage0 : pluckerUGFast 186 59 59 27 245 8 = (12954411, 652319856) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage0 root_other_w9_stage0 cm_other_w9_stage0 rl_other_w9_stage0
  rw [show 59 + 245 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage0_10]
  exact other_w9_stage0_11
theorem w9_stage0 : skewCheck 2341 2600 25000 8 ⟨137,186,59,59,27,44,134⟩ = true :=
  skewCheck_of_vals stats_w9_stage0 rank_w9_stage0 other_w9_stage0 ug_w9_stage0 (by decide +kernel)

private theorem stats_w9_stage1 : triStatsFast 176 55 55 25 = (120497, 12205661, 4272775) := by decide +kernel
private theorem rank_w9_stage1_0 : triRankChunk 129 55 55 25 70 107 0 = 456579 := by decide +kernel
private theorem rank_w9_stage1_1 : triRankChunk 129 55 55 25 70 37 456579 = 3620213 := by decide +kernel
private theorem rank_w9_stage1_2 : triRankChunk 129 55 55 25 37 0 3620213 = 4519800 := by decide +kernel
private theorem rank_w9_stage1 : triRankFastB 129 176 55 55 25 = 4519800 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage1_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage1_1]
  exact rank_w9_stage1_2
private def cML_ug_w9_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_ug_w9_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_ug_w9_stage1 : cFastB 55 55 25 231 55 55 = 806 := by decide +kernel
private theorem root_ug_w9_stage1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_ug_w9_stage1 : buildCMid 55 55 25 231 (nmin (176 + 1) 55) 0 = cML_ug_w9_stage1 := by decide +kernel
private theorem rl_ug_w9_stage1 : buildRInf 33 806 200 1 = rIL_ug_w9_stage1 := by decide +kernel
private theorem ug_w9_stage1_0 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 260 0 0 = (228004, 8170532) := by decide +kernel
private theorem ug_w9_stage1_1 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 234 228004 8170532 = (1529928, 58232355) := by decide +kernel
private theorem ug_w9_stage1_2 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 208 1529928 58232355 = (3604178, 161371019) := by decide +kernel
private theorem ug_w9_stage1_3 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 182 3604178 161371019 = (5151776, 278067456) := by decide +kernel
private theorem ug_w9_stage1_4 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 156 5151776 278067456 = (6154518, 379616761) := by decide +kernel
private theorem ug_w9_stage1_5 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 130 6154518 379616761 = (6614189, 437911543) := by decide +kernel
private theorem ug_w9_stage1_6 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 104 6614189 437911543 = (6667984, 446015066) := by decide +kernel
private theorem ug_w9_stage1_7 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 78 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w9_stage1_8 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 52 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w9_stage1_9 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 26 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w9_stage1_10 : pluckerChunk 176 55 55 25 231 33 28 cML_ug_w9_stage1 rIL_ug_w9_stage1 806 26 0 6667984 446015066 = (6667984, 446015066) := by decide +kernel
private theorem ug_w9_stage1 : pluckerUGFast 176 55 55 25 231 33 = (6667984, 446015066) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage1 root_ug_w9_stage1 cm_ug_w9_stage1 rl_ug_w9_stage1
  rw [show 55 + 231 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_0]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_1]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_2]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_3]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_4]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_5]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_6]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_7]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_8]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage1_9]
  exact ug_w9_stage1_10
private def cML_other_w9_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_other_w9_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794]
private theorem cMF_other_w9_stage1 : cFastB 55 55 25 231 55 55 = 806 := by decide +kernel
private theorem root_other_w9_stage1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_other_w9_stage1 : buildCMid 55 55 25 231 (nmin (176 + 1) 55) 0 = cML_other_w9_stage1 := by decide +kernel
private theorem rl_other_w9_stage1 : buildRInf 11 806 200 1 = rIL_other_w9_stage1 := by decide +kernel
private theorem other_w9_stage1_0 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 260 0 0 = (266042, 3679892) := by decide +kernel
private theorem other_w9_stage1_1 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 234 266042 3679892 = (1810494, 29054481) := by decide +kernel
private theorem other_w9_stage1_2 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 208 1810494 29054481 = (4379745, 95801450) := by decide +kernel
private theorem other_w9_stage1_3 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 182 4379745 95801450 = (6452840, 199826379) := by decide +kernel
private theorem other_w9_stage1_4 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 156 6452840 199826379 = (7981146, 316027776) := by decide +kernel
private theorem other_w9_stage1_5 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 130 7981146 316027776 = (8964596, 416078857) := by decide +kernel
private theorem other_w9_stage1_6 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 104 8964596 416078857 = (9408375, 472349731) := by decide +kernel
private theorem other_w9_stage1_7 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 78 9408375 472349731 = (9469591, 481530572) := by decide +kernel
private theorem other_w9_stage1_8 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 52 9469591 481530572 = (9469591, 481530572) := by decide +kernel
private theorem other_w9_stage1_9 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 26 9469591 481530572 = (9469591, 481530572) := by decide +kernel
private theorem other_w9_stage1_10 : pluckerChunk 176 55 55 25 231 11 28 cML_other_w9_stage1 rIL_other_w9_stage1 806 26 0 9469591 481530572 = (9469591, 481530572) := by decide +kernel
private theorem other_w9_stage1 : pluckerUGFast 176 55 55 25 231 11 = (9469591, 481530572) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage1 root_other_w9_stage1 cm_other_w9_stage1 rl_other_w9_stage1
  rw [show 55 + 231 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_0]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_1]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_2]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_3]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_4]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_5]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_6]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_7]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_8]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage1_9]
  exact other_w9_stage1_10
theorem w9_stage1 : skewCheck 2341 2600 25000 11 ⟨129,176,55,55,25,33,135⟩ = true :=
  skewCheck_of_vals stats_w9_stage1 rank_w9_stage1 other_w9_stage1 ug_w9_stage1 (by decide +kernel)

private theorem stats_w9_stage2 : triStatsFast 165 52 52 25 = (101920, 9689134, 3425968) := by decide +kernel
private theorem rank_w9_stage2_0 : triRankChunk 121 52 52 25 70 96 0 = 448184 := by decide +kernel
private theorem rank_w9_stage2_1 : triRankChunk 121 52 52 25 70 26 448184 = 3249609 := by decide +kernel
private theorem rank_w9_stage2_2 : triRankChunk 121 52 52 25 26 0 3249609 = 3584580 := by decide +kernel
private theorem rank_w9_stage2 : triRankFastB 121 165 52 52 25 = 3584580 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage2_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage2_1]
  exact rank_w9_stage2_2
private def cML_ug_w9_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_ug_w9_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718]
private theorem cMF_ug_w9_stage2 : cFastB 52 52 25 217 52 52 = 728 := by decide +kernel
private theorem root_ug_w9_stage2 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem cm_ug_w9_stage2 : buildCMid 52 52 25 217 (nmin (165 + 1) 52) 0 = cML_ug_w9_stage2 := by decide +kernel
private theorem rl_ug_w9_stage2 : buildRInf 28 728 200 1 = rIL_ug_w9_stage2 := by decide +kernel
private theorem ug_w9_stage2_0 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 243 0 0 = (217630, 6710850) := by decide +kernel
private theorem ug_w9_stage2_1 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 217 217630 6710850 = (1453410, 48059943) := by decide +kernel
private theorem ug_w9_stage2_2 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 191 1453410 48059943 = (3209700, 130537124) := by decide +kernel
private theorem ug_w9_stage2_3 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 165 3209700 130537124 = (4473508, 222657594) := by decide +kernel
private theorem ug_w9_stage2_4 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 139 4473508 222657594 = (5245188, 298802832) := by decide +kernel
private theorem ug_w9_stage2_5 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 113 5245188 298802832 = (5532885, 334418180) := by decide +kernel
private theorem ug_w9_stage2_6 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 87 5532885 334418180 = (5545499, 336281174) := by decide +kernel
private theorem ug_w9_stage2_7 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 61 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w9_stage2_8 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 35 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w9_stage2_9 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 26 9 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w9_stage2_10 : pluckerChunk 165 52 52 25 217 28 26 cML_ug_w9_stage2 rIL_ug_w9_stage2 728 9 0 5545499 336281174 = (5545499, 336281174) := by decide +kernel
private theorem ug_w9_stage2 : pluckerUGFast 165 52 52 25 217 28 = (5545499, 336281174) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage2 root_ug_w9_stage2 cm_ug_w9_stage2 rl_ug_w9_stage2
  rw [show 52 + 217 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_0]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_1]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_2]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_3]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_4]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_5]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_6]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_7]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_8]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage2_9]
  exact ug_w9_stage2_10
private def cML_other_w9_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_other_w9_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719]
private theorem cMF_other_w9_stage2 : cFastB 52 52 25 217 52 52 = 728 := by decide +kernel
private theorem root_other_w9_stage2 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem cm_other_w9_stage2 : buildCMid 52 52 25 217 (nmin (165 + 1) 52) 0 = cML_other_w9_stage2 := by decide +kernel
private theorem rl_other_w9_stage2 : buildRInf 13 728 200 1 = rIL_other_w9_stage2 := by decide +kernel
private theorem other_w9_stage2_0 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 243 0 0 = (243565, 3856530) := by decide +kernel
private theorem other_w9_stage2_1 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 217 243565 3856530 = (1644705, 29696298) := by decide +kernel
private theorem other_w9_stage2_2 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 191 1644705 29696298 = (3710943, 92930574) := by decide +kernel
private theorem other_w9_stage2_3 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 165 3710943 92930574 = (5292913, 181521908) := by decide +kernel
private theorem other_w9_stage2_4 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 139 5292913 181521908 = (6382755, 270682434) := by decide +kernel
private theorem other_w9_stage2_5 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 113 6382755 270682434 = (6980485, 334823164) := by decide +kernel
private theorem other_w9_stage2_6 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 87 6980485 334823164 = (7133620, 354950890) := by decide +kernel
private theorem other_w9_stage2_7 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 61 7133620 354950890 = (7134883, 355147870) := by decide +kernel
private theorem other_w9_stage2_8 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 35 7134883 355147870 = (7134883, 355147870) := by decide +kernel
private theorem other_w9_stage2_9 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 26 9 7134883 355147870 = (7134883, 355147870) := by decide +kernel
private theorem other_w9_stage2_10 : pluckerChunk 165 52 52 25 217 13 26 cML_other_w9_stage2 rIL_other_w9_stage2 728 9 0 7134883 355147870 = (7134883, 355147870) := by decide +kernel
private theorem other_w9_stage2 : pluckerUGFast 165 52 52 25 217 13 = (7134883, 355147870) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage2 root_other_w9_stage2 cm_other_w9_stage2 rl_other_w9_stage2
  rw [show 52 + 217 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_0]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_1]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_2]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_3]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_4]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_5]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_6]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_7]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_8]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage2_9]
  exact other_w9_stage2_10
theorem w9_stage2 : skewCheck 2341 2600 25000 13 ⟨121,165,52,52,25,28,144⟩ = true :=
  skewCheck_of_vals stats_w9_stage2 rank_w9_stage2 other_w9_stage2 ug_w9_stage2 (by decide +kernel)

private theorem stats_w9_stage3 : triStatsFast 156 49 49 24 = (86125, 7737600, 2728700) := by decide +kernel
private theorem rank_w9_stage3_0 : triRankChunk 115 49 49 24 70 87 0 = 436106 := by decide +kernel
private theorem rank_w9_stage3_1 : triRankChunk 115 49 49 24 70 17 436106 = 2802338 := by decide +kernel
private theorem rank_w9_stage3_2 : triRankChunk 115 49 49 24 17 0 2802338 = 2902145 := by decide +kernel
private theorem rank_w9_stage3 : triRankFastB 115 156 49 49 24 = 2902145 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage3_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage3_1]
  exact rank_w9_stage3_2
private def cML_ug_w9_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 374, 397, 419, 440, 460, 479, 497, 514, 530, 545, 559, 572, 584, 595, 605, 614, 622, 629, 635, 640, 644, 647, 649]
private def rIL_ug_w9_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616]
private theorem cMF_ug_w9_stage3 : cFastB 49 49 24 205 49 49 = 650 := by decide +kernel
private theorem root_ug_w9_stage3 : Nat.sqrt 650 = 25 := by decide +kernel
private theorem cm_ug_w9_stage3 : buildCMid 49 49 24 205 (nmin (156 + 1) 49) 0 = cML_ug_w9_stage3 := by decide +kernel
private theorem rl_ug_w9_stage3 : buildRInf 23 650 200 1 = rIL_ug_w9_stage3 := by decide +kernel
private theorem ug_w9_stage3_0 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 228 0 0 = (210714, 5444172) := by decide +kernel
private theorem ug_w9_stage3_1 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 202 210714 5444172 = (1393571, 39288533) := by decide +kernel
private theorem ug_w9_stage3_2 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 176 1393571 39288533 = (2875372, 105246227) := by decide +kernel
private theorem ug_w9_stage3_3 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 150 2875372 105246227 = (3917712, 178614132) := by decide +kernel
private theorem ug_w9_stage3_4 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 124 3917712 178614132 = (4520652, 236538816) := by decide +kernel
private theorem ug_w9_stage3_5 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 98 4520652 236538816 = (4701682, 258371240) := by decide +kernel
private theorem ug_w9_stage3_6 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 72 4701682 258371240 = (4703702, 258665219) := by decide +kernel
private theorem ug_w9_stage3_7 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 46 4703702 258665219 = (4703702, 258665219) := by decide +kernel
private theorem ug_w9_stage3_8 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 26 20 4703702 258665219 = (4703702, 258665219) := by decide +kernel
private theorem ug_w9_stage3_9 : pluckerChunk 156 49 49 24 205 23 25 cML_ug_w9_stage3 rIL_ug_w9_stage3 650 20 0 4703702 258665219 = (4703702, 258665219) := by decide +kernel
private theorem ug_w9_stage3 : pluckerUGFast 156 49 49 24 205 23 = (4703702, 258665219) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage3 root_ug_w9_stage3 cm_ug_w9_stage3 rl_ug_w9_stage3
  rw [show 49 + 205 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage3_8]
  exact ug_w9_stage3_9
private def cML_other_w9_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 374, 397, 419, 440, 460, 479, 497, 514, 530, 545, 559, 572, 584, 595, 605, 614, 622, 629, 635, 640, 644, 647, 649]
private def rIL_other_w9_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646]
private theorem cMF_other_w9_stage3 : cFastB 49 49 24 205 49 49 = 650 := by decide +kernel
private theorem root_other_w9_stage3 : Nat.sqrt 650 = 25 := by decide +kernel
private theorem cm_other_w9_stage3 : buildCMid 49 49 24 205 (nmin (156 + 1) 49) 0 = cML_other_w9_stage3 := by decide +kernel
private theorem rl_other_w9_stage3 : buildRInf 14 650 200 1 = rIL_other_w9_stage3 := by decide +kernel
private theorem other_w9_stage3_0 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 228 0 0 = (226275, 3809385) := by decide +kernel
private theorem other_w9_stage3_1 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 202 226275 3809385 = (1507974, 28894792) := by decide +kernel
private theorem other_w9_stage3_2 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 176 1507974 28894792 = (3158742, 85847318) := by decide +kernel
private theorem other_w9_stage3_3 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 150 3158742 85847318 = (4372006, 158922671) := by decide +kernel
private theorem other_w9_stage3_4 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 124 4372006 158922671 = (5145870, 225442852) := by decide +kernel
private theorem other_w9_stage3_5 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 98 5145870 225442852 = (5482735, 262841228) := by decide +kernel
private theorem other_w9_stage3_6 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 72 5482735 262841228 = (5516150, 267313453) := by decide +kernel
private theorem other_w9_stage3_7 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 46 5516150 267313453 = (5516150, 267313453) := by decide +kernel
private theorem other_w9_stage3_8 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 26 20 5516150 267313453 = (5516150, 267313453) := by decide +kernel
private theorem other_w9_stage3_9 : pluckerChunk 156 49 49 24 205 14 25 cML_other_w9_stage3 rIL_other_w9_stage3 650 20 0 5516150 267313453 = (5516150, 267313453) := by decide +kernel
private theorem other_w9_stage3 : pluckerUGFast 156 49 49 24 205 14 = (5516150, 267313453) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage3 root_other_w9_stage3 cm_other_w9_stage3 rl_other_w9_stage3
  rw [show 49 + 205 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage3_8]
  exact other_w9_stage3_9
theorem w9_stage3 : skewCheck 2341 2600 25000 14 ⟨115,156,49,49,24,23,143⟩ = true :=
  skewCheck_of_vals stats_w9_stage3 rank_w9_stage3 other_w9_stage3 ug_w9_stage3 (by decide +kernel)

private theorem stats_w9_stage4 : triStatsFast 153 46 46 21 = (74932, 6566417, 2223023) := by decide +kernel
private theorem rank_w9_stage4_0 : triRankChunk 112 46 46 21 70 84 0 = 367198 := by decide +kernel
private theorem rank_w9_stage4_1 : triRankChunk 112 46 46 21 70 14 367198 = 2398139 := by decide +kernel
private theorem rank_w9_stage4_2 : triRankChunk 112 46 46 21 14 0 2398139 = 2455399 := by decide +kernel
private theorem rank_w9_stage4 : triRankFastB 112 153 46 46 21 = 2455399 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage4_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage4_1]
  exact rank_w9_stage4_2
private def cML_ug_w9_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_ug_w9_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567]
private theorem cMF_ug_w9_stage4 : cFastB 46 46 21 199 46 46 = 572 := by decide +kernel
private theorem root_ug_w9_stage4 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem cm_ug_w9_stage4 : buildCMid 46 46 21 199 (nmin (153 + 1) 46) 0 = cML_ug_w9_stage4 := by decide +kernel
private theorem rl_ug_w9_stage4 : buildRInf 21 572 200 1 = rIL_ug_w9_stage4 := by decide +kernel
private theorem ug_w9_stage4_0 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 219 0 0 = (208985, 4981570) := by decide +kernel
private theorem ug_w9_stage4_1 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 193 208985 4981570 = (1345010, 35815354) := by decide +kernel
private theorem ug_w9_stage4_2 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 167 1345010 35815354 = (2616232, 93240688) := by decide +kernel
private theorem ug_w9_stage4_3 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 141 2616232 93240688 = (3500778, 156062148) := by decide +kernel
private theorem ug_w9_stage4_4 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 115 3500778 156062148 = (3998652, 204172490) := by decide +kernel
private theorem ug_w9_stage4_5 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 89 3998652 204172490 = (4130589, 220095911) := by decide +kernel
private theorem ug_w9_stage4_6 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 63 4130589 220095911 = (4130988, 220154368) := by decide +kernel
private theorem ug_w9_stage4_7 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 37 4130988 220154368 = (4130988, 220154368) := by decide +kernel
private theorem ug_w9_stage4_8 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 26 11 4130988 220154368 = (4130988, 220154368) := by decide +kernel
private theorem ug_w9_stage4_9 : pluckerChunk 153 46 46 21 199 21 23 cML_ug_w9_stage4 rIL_ug_w9_stage4 572 11 0 4130988 220154368 = (4130988, 220154368) := by decide +kernel
private theorem ug_w9_stage4 : pluckerUGFast 153 46 46 21 199 21 = (4130988, 220154368) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage4 root_ug_w9_stage4 cm_ug_w9_stage4 rl_ug_w9_stage4
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage4_8]
  exact ug_w9_stage4_9
private def cML_other_w9_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_other_w9_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem cMF_other_w9_stage4 : cFastB 46 46 21 199 46 46 = 572 := by decide +kernel
private theorem root_other_w9_stage4 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem cm_other_w9_stage4 : buildCMid 46 46 21 199 (nmin (153 + 1) 46) 0 = cML_other_w9_stage4 := by decide +kernel
private theorem rl_other_w9_stage4 : buildRInf 15 572 200 1 = rIL_other_w9_stage4 := by decide +kernel
private theorem other_w9_stage4_0 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 219 0 0 = (219359, 3912460) := by decide +kernel
private theorem other_w9_stage4_1 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 193 219359 3912460 = (1419926, 29200608) := by decide +kernel
private theorem other_w9_stage4_2 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 167 1419926 29200608 = (2789070, 82014547) := by decide +kernel
private theorem other_w9_stage4_3 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 141 2789070 82014547 = (3771740, 145310143) := by decide +kernel
private theorem other_w9_stage4_4 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 115 3771740 145310143 = (4367738, 198997075) := by decide +kernel
private theorem other_w9_stage4_5 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 89 4367738 198997075 = (4583624, 223766292) := by decide +kernel
private theorem other_w9_stage4_6 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 63 4583624 223766292 = (4592065, 224928428) := by decide +kernel
private theorem other_w9_stage4_7 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 37 4592065 224928428 = (4592065, 224928428) := by decide +kernel
private theorem other_w9_stage4_8 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 26 11 4592065 224928428 = (4592065, 224928428) := by decide +kernel
private theorem other_w9_stage4_9 : pluckerChunk 153 46 46 21 199 15 23 cML_other_w9_stage4 rIL_other_w9_stage4 572 11 0 4592065 224928428 = (4592065, 224928428) := by decide +kernel
private theorem other_w9_stage4 : pluckerUGFast 153 46 46 21 199 15 = (4592065, 224928428) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage4 root_other_w9_stage4 cm_other_w9_stage4 rl_other_w9_stage4
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage4_8]
  exact other_w9_stage4_9
theorem w9_stage4 : skewCheck 2341 2600 25000 15 ⟨112,153,46,46,21,21,153⟩ = true :=
  skewCheck_of_vals stats_w9_stage4 rank_w9_stage4 other_w9_stage4 ug_w9_stage4 (by decide +kernel)

private theorem stats_w9_stage5 : triStatsFast 167 50 50 20 = (93093, 8898953, 2962085) := by decide +kernel
private theorem rank_w9_stage5_0 : triRankChunk 122 50 50 20 70 98 0 = 370890 := by decide +kernel
private theorem rank_w9_stage5_1 : triRankChunk 122 50 50 20 70 28 370890 = 2910628 := by decide +kernel
private theorem rank_w9_stage5_2 : triRankChunk 122 50 50 20 28 0 2910628 = 3315627 := by decide +kernel
private theorem rank_w9_stage5 : triRankFastB 122 167 50 50 20 = 3315627 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 70 + 98 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage5_0]
  rw [show 98 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage5_1]
  exact rank_w9_stage5_2
private def cML_ug_w9_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_ug_w9_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem cMF_ug_w9_stage5 : cFastB 50 50 20 217 50 50 = 651 := by decide +kernel
private theorem root_ug_w9_stage5 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_ug_w9_stage5 : buildCMid 50 50 20 217 (nmin (167 + 1) 50) 0 = cML_ug_w9_stage5 := by decide +kernel
private theorem rl_ug_w9_stage5 : buildRInf 20 651 200 1 = rIL_ug_w9_stage5 := by decide +kernel
private theorem ug_w9_stage5_0 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 241 0 0 = (234920, 5364260) := by decide +kernel
private theorem ug_w9_stage5_1 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 215 234920 5364260 = (1562117, 39367023) := by decide +kernel
private theorem ug_w9_stage5_2 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 189 1562117 39367023 = (3285998, 109906078) := by decide +kernel
private theorem ug_w9_stage5_3 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 163 3285998 109906078 = (4569917, 195709614) := by decide +kernel
private theorem ug_w9_stage5_4 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 137 4569917 195709614 = (5413760, 273904094) := by decide +kernel
private theorem ug_w9_stage5_5 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 111 5413760 273904094 = (5817937, 321653128) := by decide +kernel
private theorem ug_w9_stage5_6 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 85 5817937 321653128 = (5872673, 329403175) := by decide +kernel
private theorem ug_w9_stage5_7 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 59 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w9_stage5_8 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 33 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w9_stage5_9 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 26 7 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w9_stage5_10 : pluckerChunk 167 50 50 20 217 20 25 cML_ug_w9_stage5 rIL_ug_w9_stage5 651 7 0 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem ug_w9_stage5 : pluckerUGFast 167 50 50 20 217 20 = (5872673, 329403175) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage5 root_ug_w9_stage5 cm_ug_w9_stage5 rl_ug_w9_stage5
  rw [show 50 + 217 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_0]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_1]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_2]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_3]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_4]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_5]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_6]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_7]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_8]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage5_9]
  exact ug_w9_stage5_10
private def cML_other_w9_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_other_w9_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem cMF_other_w9_stage5 : cFastB 50 50 20 217 50 50 = 651 := by decide +kernel
private theorem root_other_w9_stage5 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_other_w9_stage5 : buildCMid 50 50 20 217 (nmin (167 + 1) 50) 0 = cML_other_w9_stage5 := by decide +kernel
private theorem rl_other_w9_stage5 : buildRInf 20 651 200 1 = rIL_other_w9_stage5 := by decide +kernel
private theorem other_w9_stage5_0 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 241 0 0 = (234920, 5364260) := by decide +kernel
private theorem other_w9_stage5_1 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 215 234920 5364260 = (1562117, 39367023) := by decide +kernel
private theorem other_w9_stage5_2 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 189 1562117 39367023 = (3285998, 109906078) := by decide +kernel
private theorem other_w9_stage5_3 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 163 3285998 109906078 = (4569917, 195709614) := by decide +kernel
private theorem other_w9_stage5_4 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 137 4569917 195709614 = (5413760, 273904094) := by decide +kernel
private theorem other_w9_stage5_5 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 111 5413760 273904094 = (5817937, 321653128) := by decide +kernel
private theorem other_w9_stage5_6 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 85 5817937 321653128 = (5872673, 329403175) := by decide +kernel
private theorem other_w9_stage5_7 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 59 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w9_stage5_8 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 33 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w9_stage5_9 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 26 7 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w9_stage5_10 : pluckerChunk 167 50 50 20 217 20 25 cML_other_w9_stage5 rIL_other_w9_stage5 651 7 0 5872673 329403175 = (5872673, 329403175) := by decide +kernel
private theorem other_w9_stage5 : pluckerUGFast 167 50 50 20 217 20 = (5872673, 329403175) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage5 root_other_w9_stage5 cm_other_w9_stage5 rl_other_w9_stage5
  rw [show 50 + 217 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_0]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_1]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_2]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_3]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_4]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_5]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_6]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_7]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_8]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage5_9]
  exact other_w9_stage5_10
theorem w9_stage5 : skewCheck 2341 2600 25000 20 ⟨122,167,50,50,20,20,167⟩ = true :=
  skewCheck_of_vals stats_w9_stage5 rank_w9_stage5 other_w9_stage5 ug_w9_stage5 (by decide +kernel)

private theorem stats_w9_stage6 : triStatsFast 156 46 46 19 = (75040, 6688500, 2205420) := by decide +kernel
private theorem rank_w9_stage6_0 : triRankChunk 114 46 46 19 70 87 0 = 343515 := by decide +kernel
private theorem rank_w9_stage6_1 : triRankChunk 114 46 46 19 70 17 343515 = 2407152 := by decide +kernel
private theorem rank_w9_stage6_2 : triRankChunk 114 46 46 19 17 0 2407152 = 2505990 := by decide +kernel
private theorem rank_w9_stage6 : triRankFastB 114 156 46 46 19 = 2505990 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage6_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage6_1]
  exact rank_w9_stage6_2
private def cML_ug_w9_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_ug_w9_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem cMF_ug_w9_stage6 : cFastB 46 46 19 202 46 46 = 560 := by decide +kernel
private theorem root_ug_w9_stage6 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_ug_w9_stage6 : buildCMid 46 46 19 202 (nmin (156 + 1) 46) 0 = cML_ug_w9_stage6 := by decide +kernel
private theorem rl_ug_w9_stage6 : buildRInf 18 560 200 1 = rIL_ug_w9_stage6 := by decide +kernel
private theorem ug_w9_stage6_0 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 222 0 0 = (219359, 4570537) := by decide +kernel
private theorem ug_w9_stage6_1 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 196 219359 4570537 = (1407127, 33313782) := by decide +kernel
private theorem ug_w9_stage6_2 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 170 1407127 33313782 = (2738732, 89534115) := by decide +kernel
private theorem ug_w9_stage6_3 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 144 2738732 89534115 = (3691788, 154427983) := by decide +kernel
private theorem ug_w9_stage6_4 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 118 3691788 154427983 = (4266284, 208311163) := by decide +kernel
private theorem ug_w9_stage6_5 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 92 4266284 208311163 = (4468781, 232310061) := by decide +kernel
private theorem ug_w9_stage6_6 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 66 4468781 232310061 = (4474866, 233173793) := by decide +kernel
private theorem ug_w9_stage6_7 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 40 4474866 233173793 = (4474866, 233173793) := by decide +kernel
private theorem ug_w9_stage6_8 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 26 14 4474866 233173793 = (4474866, 233173793) := by decide +kernel
private theorem ug_w9_stage6_9 : pluckerChunk 156 46 46 19 202 18 23 cML_ug_w9_stage6 rIL_ug_w9_stage6 560 14 0 4474866 233173793 = (4474866, 233173793) := by decide +kernel
private theorem ug_w9_stage6 : pluckerUGFast 156 46 46 19 202 18 = (4474866, 233173793) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage6 root_ug_w9_stage6 cm_ug_w9_stage6 rl_ug_w9_stage6
  rw [show 46 + 202 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_0]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_1]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_2]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_3]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_4]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_5]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_6]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_7]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage6_8]
  exact ug_w9_stage6_9
private def cML_other_w9_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_other_w9_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem cMF_other_w9_stage6 : cFastB 46 46 19 202 46 46 = 560 := by decide +kernel
private theorem root_other_w9_stage6 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_other_w9_stage6 : buildCMid 46 46 19 202 (nmin (156 + 1) 46) 0 = cML_other_w9_stage6 := by decide +kernel
private theorem rl_other_w9_stage6 : buildRInf 19 560 200 1 = rIL_other_w9_stage6 := by decide +kernel
private theorem other_w9_stage6_0 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 222 0 0 = (217630, 4752180) := by decide +kernel
private theorem other_w9_stage6_1 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 196 217630 4752180 = (1394762, 34428606) := by decide +kernel
private theorem other_w9_stage6_2 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 170 1394762 34428606 = (2710647, 91408154) := by decide +kernel
private theorem other_w9_stage6_3 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 144 2710647 91408154 = (3647973, 156244094) := by decide +kernel
private theorem other_w9_stage6_4 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 118 3647973 156244094 = (4206739, 209251386) := by decide +kernel
private theorem other_w9_stage6_5 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 92 4206739 209251386 = (4395090, 231760640) := by decide +kernel
private theorem other_w9_stage6_6 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 66 4395090 231760640 = (4399330, 232368031) := by decide +kernel
private theorem other_w9_stage6_7 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 40 4399330 232368031 = (4399330, 232368031) := by decide +kernel
private theorem other_w9_stage6_8 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 26 14 4399330 232368031 = (4399330, 232368031) := by decide +kernel
private theorem other_w9_stage6_9 : pluckerChunk 156 46 46 19 202 19 23 cML_other_w9_stage6 rIL_other_w9_stage6 560 14 0 4399330 232368031 = (4399330, 232368031) := by decide +kernel
private theorem other_w9_stage6 : pluckerUGFast 156 46 46 19 202 19 = (4399330, 232368031) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage6 root_other_w9_stage6 cm_other_w9_stage6 rl_other_w9_stage6
  rw [show 46 + 202 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_0]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_1]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_2]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_3]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_4]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_5]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_6]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_7]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage6_8]
  exact other_w9_stage6_9
theorem w9_stage6 : skewCheck 2341 2600 25000 19 ⟨114,156,46,46,19,18,170⟩ = true :=
  skewCheck_of_vals stats_w9_stage6 rank_w9_stage6 other_w9_stage6 ug_w9_stage6 (by decide +kernel)

private theorem stats_w9_stage7 : triStatsFast 142 43 43 17 = (59049, 4805973, 1611171) := by decide +kernel
private theorem rank_w9_stage7_0 : triRankChunk 104 43 43 17 70 73 0 = 343163 := by decide +kernel
private theorem rank_w9_stage7_1 : triRankChunk 104 43 43 17 70 3 343163 = 1796776 := by decide +kernel
private theorem rank_w9_stage7_2 : triRankChunk 104 43 43 17 3 0 1796776 = 1797801 := by decide +kernel
private theorem rank_w9_stage7 : triRankFastB 104 142 43 43 17 = 1797801 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage7_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage7_1]
  exact rank_w9_stage7_2
private def cML_ug_w9_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_ug_w9_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481]
private theorem cMF_ug_w9_stage7 : cFastB 43 43 17 185 43 43 = 486 := by decide +kernel
private theorem root_ug_w9_stage7 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem cm_ug_w9_stage7 : buildCMid 43 43 17 185 (nmin (142 + 1) 43) 0 = cML_ug_w9_stage7 := by decide +kernel
private theorem rl_ug_w9_stage7 : buildRInf 15 486 200 1 = rIL_ug_w9_stage7 := by decide +kernel
private theorem ug_w9_stage7_0 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 202 0 0 = (200340, 3573660) := by decide +kernel
private theorem ug_w9_stage7_1 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 176 200340 3573660 = (1210583, 25792379) := by decide +kernel
private theorem ug_w9_stage7_2 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 150 1210583 25792379 = (2213710, 67616167) := by decide +kernel
private theorem ug_w9_stage7_3 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 124 2213710 67616167 = (2888306, 113143402) := by decide +kernel
private theorem ug_w9_stage7_4 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 98 2888306 113143402 = (3234371, 145290852) := by decide +kernel
private theorem ug_w9_stage7_5 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 72 3234371 145290852 = (3294706, 152283177) := by decide +kernel
private theorem ug_w9_stage7_6 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 46 3294706 152283177 = (3294706, 152283177) := by decide +kernel
private theorem ug_w9_stage7_7 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 26 20 3294706 152283177 = (3294706, 152283177) := by decide +kernel
private theorem ug_w9_stage7_8 : pluckerChunk 142 43 43 17 185 15 22 cML_ug_w9_stage7 rIL_ug_w9_stage7 486 20 0 3294706 152283177 = (3294706, 152283177) := by decide +kernel
private theorem ug_w9_stage7 : pluckerUGFast 142 43 43 17 185 15 = (3294706, 152283177) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage7 root_ug_w9_stage7 cm_ug_w9_stage7 rl_ug_w9_stage7
  rw [show 43 + 185 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_0]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_1]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_2]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_3]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_4]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_5]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_6]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage7_7]
  exact ug_w9_stage7_8
private def cML_other_w9_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_other_w9_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471]
private theorem cMF_other_w9_stage7 : cFastB 43 43 17 185 43 43 = 486 := by decide +kernel
private theorem root_other_w9_stage7 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem cm_other_w9_stage7 : buildCMid 43 43 17 185 (nmin (142 + 1) 43) 0 = cML_other_w9_stage7 := by decide +kernel
private theorem rl_other_w9_stage7 : buildRInf 17 486 200 1 = rIL_other_w9_stage7 := by decide +kernel
private theorem other_w9_stage7_0 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 202 0 0 = (196882, 3905824) := by decide +kernel
private theorem other_w9_stage7_1 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 176 196882 3905824 = (1186745, 27705865) := by decide +kernel
private theorem other_w9_stage7_2 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 150 1186745 27705865 = (2161875, 70528112) := by decide +kernel
private theorem other_w9_stage7_3 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 124 2161875 70528112 = (2808469, 115598059) := by decide +kernel
private theorem other_w9_stage7_4 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 98 2808469 115598059 = (3126566, 145835208) := by decide +kernel
private theorem other_w9_stage7_5 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 72 3126566 145835208 = (3171930, 151180739) := by decide +kernel
private theorem other_w9_stage7_6 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 46 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem other_w9_stage7_7 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 26 20 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem other_w9_stage7_8 : pluckerChunk 142 43 43 17 185 17 22 cML_other_w9_stage7 rIL_other_w9_stage7 486 20 0 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem other_w9_stage7 : pluckerUGFast 142 43 43 17 185 17 = (3171930, 151180739) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage7 root_other_w9_stage7 cm_other_w9_stage7 rl_other_w9_stage7
  rw [show 43 + 185 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_0]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_1]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_2]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_3]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_4]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_5]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_6]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage7_7]
  exact other_w9_stage7_8
theorem w9_stage7 : skewCheck 2341 2600 25000 17 ⟨104,142,43,43,17,15,159⟩ = true :=
  skewCheck_of_vals stats_w9_stage7 rank_w9_stage7 other_w9_stage7 ug_w9_stage7 (by decide +kernel)

private theorem stats_w9_stage8 : triStatsFast 142 44 44 19 = (62920, 5136170, 1774510) := by decide +kernel
private theorem rank_w9_stage8_0 : triRankChunk 104 44 44 19 70 73 0 = 371646 := by decide +kernel
private theorem rank_w9_stage8_1 : triRankChunk 104 44 44 19 70 3 371646 = 1906126 := by decide +kernel
private theorem rank_w9_stage8_2 : triRankChunk 104 44 44 19 3 0 1906126 = 1907151 := by decide +kernel
private theorem rank_w9_stage8 : triRankFastB 104 142 44 44 19 = 1907151 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage8_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, rank_w9_stage8_1]
  exact rank_w9_stage8_2
private def cML_ug_w9_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517, 519]
private def rIL_ug_w9_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem cMF_ug_w9_stage8 : cFastB 44 44 19 186 44 44 = 520 := by decide +kernel
private theorem root_ug_w9_stage8 : Nat.sqrt 520 = 22 := by decide +kernel
private theorem cm_ug_w9_stage8 : buildCMid 44 44 19 186 (nmin (142 + 1) 44) 0 = cML_ug_w9_stage8 := by decide +kernel
private theorem rl_ug_w9_stage8 : buildRInf 13 520 200 1 = rIL_ug_w9_stage8 := by decide +kernel
private theorem ug_w9_stage8_0 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 204 0 0 = (203798, 3227664) := by decide +kernel
private theorem ug_w9_stage8_1 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 178 203798 3227664 = (1270309, 24056340) := by decide +kernel
private theorem ug_w9_stage8_2 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 152 1270309 24056340 = (2385021, 66540566) := by decide +kernel
private theorem ug_w9_stage8_3 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 126 2385021 66540566 = (3148381, 115312536) := by decide +kernel
private theorem ug_w9_stage8_4 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 100 3148381 115312536 = (3560221, 152105730) := by decide +kernel
private theorem ug_w9_stage8_5 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 74 3560221 152105730 = (3652391, 162499778) := by decide +kernel
private theorem ug_w9_stage8_6 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 48 3652391 162499778 = (3652446, 162507406) := by decide +kernel
private theorem ug_w9_stage8_7 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 26 22 3652446 162507406 = (3652446, 162507406) := by decide +kernel
private theorem ug_w9_stage8_8 : pluckerChunk 142 44 44 19 186 13 22 cML_ug_w9_stage8 rIL_ug_w9_stage8 520 22 0 3652446 162507406 = (3652446, 162507406) := by decide +kernel
private theorem ug_w9_stage8 : pluckerUGFast 142 44 44 19 186 13 = (3652446, 162507406) := by
  apply pluckerUGFast_of_chunk cMF_ug_w9_stage8 root_ug_w9_stage8 cm_ug_w9_stage8 rl_ug_w9_stage8
  rw [show 44 + 186 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w9_stage8_7]
  exact ug_w9_stage8_8
private def cML_other_w9_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517, 519]
private def rIL_other_w9_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492]
private theorem cMF_other_w9_stage8 : cFastB 44 44 19 186 44 44 = 520 := by decide +kernel
private theorem root_other_w9_stage8 : Nat.sqrt 520 = 22 := by decide +kernel
private theorem cm_other_w9_stage8 : buildCMid 44 44 19 186 (nmin (142 + 1) 44) 0 = cML_other_w9_stage8 := by decide +kernel
private theorem rl_other_w9_stage8 : buildRInf 20 520 200 1 = rIL_other_w9_stage8 := by decide +kernel
private theorem other_w9_stage8_0 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 204 0 0 = (191695, 4378135) := by decide +kernel
private theorem other_w9_stage8_1 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 178 191695 4378135 = (1184748, 30878954) := by decide +kernel
private theorem other_w9_stage8_2 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 152 1184748 30878954 = (2193574, 77246496) := by decide +kernel
private theorem other_w9_stage8_3 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 126 2193574 77246496 = (2850880, 124399550) := by decide +kernel
private theorem other_w9_stage8_4 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 100 2850880 124399550 = (3156922, 154083871) := by decide +kernel
private theorem other_w9_stage8_5 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 74 3156922 154083871 = (3190970, 158158067) := by decide +kernel
private theorem other_w9_stage8_6 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 48 3190970 158158067 = (3190970, 158158067) := by decide +kernel
private theorem other_w9_stage8_7 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 26 22 3190970 158158067 = (3190970, 158158067) := by decide +kernel
private theorem other_w9_stage8_8 : pluckerChunk 142 44 44 19 186 20 22 cML_other_w9_stage8 rIL_other_w9_stage8 520 22 0 3190970 158158067 = (3190970, 158158067) := by decide +kernel
private theorem other_w9_stage8 : pluckerUGFast 142 44 44 19 186 20 = (3190970, 158158067) := by
  apply pluckerUGFast_of_chunk cMF_other_w9_stage8 root_other_w9_stage8 cm_other_w9_stage8 rl_other_w9_stage8
  rw [show 44 + 186 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w9_stage8_7]
  exact other_w9_stage8_8
theorem w9_stage8 : skewCheck 2341 2600 25000 20 ⟨104,142,44,44,19,13,153⟩ = true :=
  skewCheck_of_vals stats_w9_stage8 rank_w9_stage8 other_w9_stage8 ug_w9_stage8 (by decide +kernel)

theorem w9_window_dimensions : windowCheck win704009 = true :=
  windowCheck_of_rows (W := win704009) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r6 r6 r9 r10 r10

#print axioms w9_window_dimensions

end Koala7000.MiddleBanks
