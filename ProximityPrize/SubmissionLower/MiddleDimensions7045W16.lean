import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704516 : WindowCert :=
  { lo := 2601, hi := 2750
    ones := ![
    ⟨191,260,84,84,39,1,310677⟩,
    ⟨191,260,84,84,39,1,310677⟩,
    ⟨191,260,84,84,39,1,310677⟩,
    ⟨191,260,84,84,39,1,310677⟩,
    ⟨211,287,92,92,43,2,284263⟩,
    ⟨211,287,92,92,43,2,284263⟩,
    ⟨323,439,143,143,67,8,19587⟩,
    ⟨366,498,162,162,78,10,12127⟩,
    ⟨368,500,162,162,78,9,6355⟩,
    ⟨304,413,136,136,64,3,1941⟩]
    h0 := ⟨52,71,22,22,10,2,102⟩
    h1 := ⟨52,71,22,22,10,2,102⟩
    mI := 0
    skI := ⟨53,208,66,66,29,5,2⟩
    mT := 0
    skT := ⟨53,229,73,73,35,6,1⟩
    mU := 0
    skU := ⟨53,229,73,73,35,6,1⟩
  }

private theorem stats_w16_7045_row0 : triStatsFast 260 84 84 39 = (402960, 60562220, 21878020) := by decide +kernel
private theorem rank_w16_7045_row0_0 : triRankChunk 191 84 84 39 70 191 0 = 722419 := by decide +kernel
private theorem rank_w16_7045_row0_1 : triRankChunk 191 84 84 39 70 121 722419 = 5986735 := by decide +kernel
private theorem rank_w16_7045_row0_2 : triRankChunk 191 84 84 39 70 51 5986735 = 18711975 := by decide +kernel
private theorem rank_w16_7045_row0_3 : triRankChunk 191 84 84 39 51 0 18711975 = 22261855 := by decide +kernel
private theorem rank_w16_7045_row0 : triRankFastB 191 260 84 84 39 = 22261855 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 70 + 191 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row0_0]
  rw [show 191 = 70 + 121 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row0_1]
  rw [show 121 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row0_2]
  exact rank_w16_7045_row0_3
private def cML_ug_w16_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_ug_w16_7045_row0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803]
private theorem cMF_ug_w16_7045_row0 : cFastB 84 84 39 344 84 84 = 1840 := by decide +kernel
private theorem root_ug_w16_7045_row0 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem cm_ug_w16_7045_row0 : buildCMid 84 84 39 344 (nmin (260 + 1) 84) 0 = cML_ug_w16_7045_row0 := by decide +kernel
private theorem rl_ug_w16_7045_row0 : buildRInf 1 1840 200 1 = rIL_ug_w16_7045_row0 := by decide +kernel
private theorem ug_w16_7045_row0_0 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 402 0 0 = (428568, 1639308) := by decide +kernel
private theorem ug_w16_7045_row0_1 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 376 428568 1639308 = (3009276, 18105855) := by decide +kernel
private theorem ug_w16_7045_row0_2 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 350 3009276 18105855 = (9378889, 77309019) := by decide +kernel
private theorem ug_w16_7045_row0_3 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 324 9378889 77309019 = (19022343, 217048973) := by decide +kernel
private theorem ug_w16_7045_row0_4 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 298 19022343 217048973 = (28145744, 474902731) := by decide +kernel
private theorem ug_w16_7045_row0_5 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 272 28145744 474902731 = (36259096, 871825759) := by decide +kernel
private theorem ug_w16_7045_row0_6 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 246 36259096 871825759 = (43163835, 1382431294) := by decide +kernel
private theorem ug_w16_7045_row0_7 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 220 43163835 1382431294 = (48824971, 1947327028) := by decide +kernel
private theorem ug_w16_7045_row0_8 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 194 48824971 1947327028 = (53242267, 2501861034) := by decide +kernel
private theorem ug_w16_7045_row0_9 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 168 53242267 2501861034 = (56415723, 2981353632) := by decide +kernel
private theorem ug_w16_7045_row0_10 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 142 56415723 2981353632 = (58361004, 3324116295) := by decide +kernel
private theorem ug_w16_7045_row0_11 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 116 58361004 3324116295 = (59231445, 3498997403) := by decide +kernel
private theorem ug_w16_7045_row0_12 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 90 59231445 3498997403 = (59404930, 3538127156) := by decide +kernel
private theorem ug_w16_7045_row0_13 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 64 59404930 3538127156 = (59405320, 3538225994) := by decide +kernel
private theorem ug_w16_7045_row0_14 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 38 59405320 3538225994 = (59405320, 3538225994) := by decide +kernel
private theorem ug_w16_7045_row0_15 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 26 12 59405320 3538225994 = (59405320, 3538225994) := by decide +kernel
private theorem ug_w16_7045_row0_16 : pluckerChunk 260 84 84 39 344 1 42 cML_ug_w16_7045_row0 rIL_ug_w16_7045_row0 1840 12 0 59405320 3538225994 = (59405320, 3538225994) := by decide +kernel
private theorem ug_w16_7045_row0 : pluckerUGFast 260 84 84 39 344 1 = (59405320, 3538225994) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_row0 root_ug_w16_7045_row0 cm_ug_w16_7045_row0 rl_ug_w16_7045_row0
  rw [show 84 + 344 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_0]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_1]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_2]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_3]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_4]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_5]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_6]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_7]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_8]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_9]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_10]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_11]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_12]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_13]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_14]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row0_15]
  exact ug_w16_7045_row0_16
private theorem w16_7045_row0 : rowCheck 2601 2750 1 ⟨191,260,84,84,39,1,310677⟩ = true :=
  rowCheck_of_vals stats_w16_7045_row0 rank_w16_7045_row0 ug_w16_7045_row0 (by decide +kernel)

private theorem stats_w16_7045_row4 : triStatsFast 287 92 92 43 = (532400, 88238150, 31690120) := by decide +kernel
private theorem rank_w16_7045_row4_0 : triRankChunk 211 92 92 43 70 218 0 = 771599 := by decide +kernel
private theorem rank_w16_7045_row4_1 : triRankChunk 211 92 92 43 70 148 771599 = 6445110 := by decide +kernel
private theorem rank_w16_7045_row4_2 : triRankChunk 211 92 92 43 70 78 6445110 = 21553385 := by decide +kernel
private theorem rank_w16_7045_row4_3 : triRankChunk 211 92 92 43 70 8 21553385 = 32532605 := by decide +kernel
private theorem rank_w16_7045_row4_4 : triRankChunk 211 92 92 43 8 0 32532605 = 32557295 := by decide +kernel
private theorem rank_w16_7045_row4 : triRankFastB 211 287 92 92 43 = 32557295 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 70 + 218 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row4_0]
  rw [show 218 = 70 + 148 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row4_1]
  rw [show 148 = 70 + 78 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row4_2]
  rw [show 78 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row4_3]
  exact rank_w16_7045_row4_4
private def cML_ug_w16_7045_row4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_ug_w16_7045_row4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153]
private theorem cMF_ug_w16_7045_row4 : cFastB 92 92 43 379 92 92 = 2200 := by decide +kernel
private theorem root_ug_w16_7045_row4 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem cm_ug_w16_7045_row4 : buildCMid 92 92 43 379 (nmin (287 + 1) 92) 0 = cML_ug_w16_7045_row4 := by decide +kernel
private theorem rl_ug_w16_7045_row4 : buildRInf 2 2200 200 1 = rIL_ug_w16_7045_row4 := by decide +kernel
private theorem ug_w16_7045_row4_0 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 445 0 0 = (473522, 2284274) := by decide +kernel
private theorem ug_w16_7045_row4_1 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 419 473522 2284274 = (3340854, 23426115) := by decide +kernel
private theorem ug_w16_7045_row4_2 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 393 3340854 23426115 = (10467249, 96627474) := by decide +kernel
private theorem ug_w16_7045_row4_3 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 367 10467249 96627474 = (22574165, 267113104) := by decide +kernel
private theorem ug_w16_7045_row4_4 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 341 22574165 267113104 = (34971003, 582144200) := by decide +kernel
private theorem ug_w16_7045_row4_5 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 315 34971003 582144200 = (46288073, 1078410875) := by decide +kernel
private theorem ug_w16_7045_row4_6 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 289 46288073 1078410875 = (56229125, 1750369145) := by decide +kernel
private theorem ug_w16_7045_row4_7 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 263 56229125 1750369145 = (64689551, 2540068835) := by decide +kernel
private theorem ug_w16_7045_row4_8 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 237 64689551 2540068835 = (71662777, 3371141077) := by decide +kernel
private theorem ug_w16_7045_row4_9 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 211 71662777 3371141077 = (77148803, 4166251471) := by decide +kernel
private theorem ug_w16_7045_row4_10 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 185 77148803 4166251471 = (81147629, 4848065617) := by decide +kernel
private theorem ug_w16_7045_row4_11 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 159 81147629 4848065617 = (83677520, 5343093233) := by decide +kernel
private theorem ug_w16_7045_row4_12 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 133 83677520 5343093233 = (84906111, 5614035588) := by decide +kernel
private theorem ug_w16_7045_row4_13 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 107 84906111 5614035588 = (85228862, 5693351477) := by decide +kernel
private theorem ug_w16_7045_row4_14 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 81 85228862 5693351477 = (85236417, 5695405019) := by decide +kernel
private theorem ug_w16_7045_row4_15 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 55 85236417 5695405019 = (85236417, 5695405019) := by decide +kernel
private theorem ug_w16_7045_row4_16 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 29 85236417 5695405019 = (85236417, 5695405019) := by decide +kernel
private theorem ug_w16_7045_row4_17 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 26 3 85236417 5695405019 = (85236417, 5695405019) := by decide +kernel
private theorem ug_w16_7045_row4_18 : pluckerChunk 287 92 92 43 379 2 46 cML_ug_w16_7045_row4 rIL_ug_w16_7045_row4 2200 3 0 85236417 5695405019 = (85236417, 5695405019) := by decide +kernel
private theorem ug_w16_7045_row4 : pluckerUGFast 287 92 92 43 379 2 = (85236417, 5695405019) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_row4 root_ug_w16_7045_row4 cm_ug_w16_7045_row4 rl_ug_w16_7045_row4
  rw [show 92 + 379 = 26 + 445 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_0]
  rw [show 445 = 26 + 419 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_1]
  rw [show 419 = 26 + 393 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_2]
  rw [show 393 = 26 + 367 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_3]
  rw [show 367 = 26 + 341 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_4]
  rw [show 341 = 26 + 315 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_5]
  rw [show 315 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_6]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_7]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_8]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_9]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_10]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_11]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_12]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_13]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_14]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_15]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_16]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row4_17]
  exact ug_w16_7045_row4_18
private theorem w16_7045_row4 : rowCheck 2601 2750 1 ⟨211,287,92,92,43,2,284263⟩ = true :=
  rowCheck_of_vals stats_w16_7045_row4 rank_w16_7045_row4 ug_w16_7045_row4 (by decide +kernel)

private theorem stats_w16_7045_row6 : triStatsFast 439 143 143 67 = (1929466, 490194320, 178682988) := by decide +kernel
private theorem rank_w16_7045_row6_0 : triRankChunk 323 143 143 67 70 370 0 = 1288406 := by decide +kernel
private theorem rank_w16_7045_row6_1 : triRankChunk 323 143 143 67 70 300 1288406 = 9961752 := by decide +kernel
private theorem rank_w16_7045_row6_2 : triRankChunk 323 143 143 67 70 230 9961752 = 34240453 := by decide +kernel
private theorem rank_w16_7045_row6_3 : triRankChunk 323 143 143 67 70 160 34240453 = 81435734 := by decide +kernel
private theorem rank_w16_7045_row6_4 : triRankChunk 323 143 143 67 70 90 81435734 = 148418254 := by decide +kernel
private theorem rank_w16_7045_row6_5 : triRankChunk 323 143 143 67 70 20 148418254 = 179530577 := by decide +kernel
private theorem rank_w16_7045_row6_6 : triRankChunk 323 143 143 67 20 0 179530577 = 180006052 := by decide +kernel
private theorem rank_w16_7045_row6 : triRankFastB 323 439 143 143 67 = 180006052 := by
  apply triRankFastB_of_chunk
  rw [show 439 + 1 = 70 + 370 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row6_0]
  rw [show 370 = 70 + 300 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row6_1]
  rw [show 300 = 70 + 230 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row6_2]
  rw [show 230 = 70 + 160 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row6_3]
  rw [show 160 = 70 + 90 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row6_4]
  rw [show 90 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row6_5]
  exact rank_w16_7045_row6_6
private def cML_ug_w16_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3025, 3091, 3156, 3220, 3283, 3345, 3406, 3466, 3525, 3583, 3640, 3696, 3751, 3805, 3858, 3910, 3961, 4011, 4060, 4108, 4155, 4201, 4246, 4290, 4333, 4375, 4416, 4456, 4495, 4533, 4570, 4606, 4641, 4675, 4708, 4740, 4771, 4801, 4830, 4858, 4885, 4911, 4936, 4960, 4983, 5005, 5026, 5046, 5065, 5083, 5100, 5116, 5131, 5145, 5158, 5170, 5181, 5191, 5200, 5208, 5215, 5221, 5226, 5230, 5233, 5235]
private def rIL_ug_w16_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792, 4862, 4933, 5004, 5076, 5148, 5221]
private theorem cMF_ug_w16_7045_row6 : cFastB 143 143 67 582 143 143 = 5236 := by decide +kernel
private theorem root_ug_w16_7045_row6 : Nat.sqrt 5236 = 72 := by decide +kernel
private theorem cm_ug_w16_7045_row6 : buildCMid 143 143 67 582 (nmin (439 + 1) 143) 0 = cML_ug_w16_7045_row6 := by decide +kernel
private theorem rl_ug_w16_7045_row6 : buildRInf 8 5236 200 1 = rIL_ug_w16_7045_row6 := by decide +kernel
private theorem ug_w16_7045_row6_0 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 699 0 0 = (725956, 7855168) := by decide +kernel
private theorem ug_w16_7045_row6_1 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 673 725956 7855168 = (5202792, 67619931) := by decide +kernel
private theorem ug_w16_7045_row6_2 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 647 5202792 67619931 = (16578809, 251914814) := by decide +kernel
private theorem ug_w16_7045_row6_3 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 621 16578809 251914814 = (37583413, 654364394) := by decide +kernel
private theorem ug_w16_7045_row6_4 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 595 37583413 654364394 = (70527116, 1385526394) := by decide +kernel
private theorem ug_w16_7045_row6_5 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 569 70527116 1385526394 = (115272245, 2566582080) := by decide +kernel
private theorem ug_w16_7045_row6_6 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 543 115272245 2566582080 = (160228325, 4304899708) := by decide +kernel
private theorem ug_w16_7045_row6_7 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 517 160228325 4304899708 = (202760201, 6691466789) := by decide +kernel
private theorem ug_w16_7045_row6_8 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 491 202760201 6691466789 = (242317993, 9761974009) := by decide +kernel
private theorem ug_w16_7045_row6_9 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 465 242317993 9761974009 = (278531296, 13454524761) := by decide +kernel
private theorem ug_w16_7045_row6_10 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 439 278531296 13454524761 = (311230051, 17629711867) := by decide +kernel
private theorem ug_w16_7045_row6_11 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 413 311230051 17629711867 = (340389285, 22108885319) := by decide +kernel
private theorem ug_w16_7045_row6_12 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 387 340389285 22108885319 = (366008983, 26707991987) := by decide +kernel
private theorem ug_w16_7045_row6_13 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 361 366008983 26707991987 = (388089145, 31242975999) := by decide +kernel
private theorem ug_w16_7045_row6_14 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 335 388089145 31242975999 = (406629771, 35529781483) := by decide +kernel
private theorem ug_w16_7045_row6_15 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 309 406629771 35529781483 = (421630861, 39384352567) := by decide +kernel
private theorem ug_w16_7045_row6_16 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 283 421630861 39384352567 = (433093329, 42622904837) := by decide +kernel
private theorem ug_w16_7045_row6_17 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 257 433093329 42622904837 = (441104163, 45089427992) := by decide +kernel
private theorem ug_w16_7045_row6_18 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 231 441104163 45089427992 = (446014185, 46725897532) := by decide +kernel
private theorem ug_w16_7045_row6_19 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 205 446014185 46725897532 = (448412191, 47587729270) := by decide +kernel
private theorem ug_w16_7045_row6_20 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 179 448412191 47587729270 = (449115465, 47860074201) := by decide +kernel
private theorem ug_w16_7045_row6_21 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 153 449115465 47860074201 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w16_7045_row6_22 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 127 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w16_7045_row6_23 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 101 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w16_7045_row6_24 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 75 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w16_7045_row6_25 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 49 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w16_7045_row6_26 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 26 23 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w16_7045_row6_27 : pluckerChunk 439 143 143 67 582 8 72 cML_ug_w16_7045_row6 rIL_ug_w16_7045_row6 5236 23 0 449149471 47874218080 = (449149471, 47874218080) := by decide +kernel
private theorem ug_w16_7045_row6 : pluckerUGFast 439 143 143 67 582 8 = (449149471, 47874218080) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_row6 root_ug_w16_7045_row6 cm_ug_w16_7045_row6 rl_ug_w16_7045_row6
  rw [show 143 + 582 = 26 + 699 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_0]
  rw [show 699 = 26 + 673 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_1]
  rw [show 673 = 26 + 647 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_2]
  rw [show 647 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_3]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_4]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_5]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_6]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_7]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_8]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_9]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_10]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_11]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_12]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_13]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_14]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_15]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_16]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_17]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_18]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_19]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_20]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_21]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_22]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_23]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_24]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_25]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row6_26]
  exact ug_w16_7045_row6_27
private theorem w16_7045_row6 : rowCheck 2601 2750 1 ⟨323,439,143,143,67,8,19587⟩ = true :=
  rowCheck_of_vals stats_w16_7045_row6 rank_w16_7045_row6 ug_w16_7045_row6 (by decide +kernel)

private theorem stats_w16_7045_row7 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem rank_w16_7045_row7_0 : triRankChunk 366 162 162 78 70 429 0 = 1456922 := by decide +kernel
private theorem rank_w16_7045_row7_1 : triRankChunk 366 162 162 78 70 359 1456922 = 11091061 := by decide +kernel
private theorem rank_w16_7045_row7_2 : triRankChunk 366 162 162 78 70 289 11091061 = 38181449 := by decide +kernel
private theorem rank_w16_7045_row7_3 : triRankChunk 366 162 162 78 70 219 38181449 = 91837920 := by decide +kernel
private theorem rank_w16_7045_row7_4 : triRankChunk 366 162 162 78 70 149 91837920 = 177525680 := by decide +kernel
private theorem rank_w16_7045_row7_5 : triRankChunk 366 162 162 78 70 79 177525680 = 269994195 := by decide +kernel
private theorem rank_w16_7045_row7_6 : triRankChunk 366 162 162 78 70 9 269994195 = 296170695 := by decide +kernel
private theorem rank_w16_7045_row7_7 : triRankChunk 366 162 162 78 9 0 296170695 = 296230095 := by decide +kernel
private theorem rank_w16_7045_row7 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 70 + 429 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row7_0]
  rw [show 429 = 70 + 359 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row7_1]
  rw [show 359 = 70 + 289 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row7_2]
  rw [show 289 = 70 + 219 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row7_3]
  rw [show 219 = 70 + 149 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row7_4]
  rw [show 149 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row7_5]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row7_6]
  exact rank_w16_7045_row7_7
private def cML_ug_w16_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_ug_w16_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091, 5164, 5237, 5311, 5385, 5460, 5535, 5611, 5687, 5764, 5841, 5919, 5997, 6076, 6155, 6235, 6315, 6396, 6477, 6559, 6641]
private theorem cMF_ug_w16_7045_row7 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem root_ug_w16_7045_row7 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_ug_w16_7045_row7 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_ug_w16_7045_row7 := by decide +kernel
private theorem rl_ug_w16_7045_row7 : buildRInf 10 6715 200 1 = rIL_ug_w16_7045_row7 := by decide +kernel
private theorem ug_w16_7045_row7_0 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 796 0 0 = (824509, 10569915) := by decide +kernel
private theorem ug_w16_7045_row7_1 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 770 824509 10569915 = (5929713, 88907271) := by decide +kernel
private theorem ug_w16_7045_row7_2 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 744 5929713 88907271 = (18964829, 325951179) := by decide +kernel
private theorem ug_w16_7045_row7_3 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 718 18964829 325951179 = (43160179, 837148303) := by decide +kernel
private theorem ug_w16_7045_row7_4 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 692 43160179 837148303 = (81327191, 1758381899) := by decide +kernel
private theorem ug_w16_7045_row7_5 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 666 81327191 1758381899 = (135858398, 3241901759) := by decide +kernel
private theorem ug_w16_7045_row7_6 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 640 135858398 3241901759 = (202621792, 5443530707) := by decide +kernel
private theorem ug_w16_7045_row7_7 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 614 202621792 5443530707 = (267457226, 8493618864) := by decide +kernel
private theorem ug_w16_7045_row7_8 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 588 267457226 8493618864 = (329077746, 12505192629) := by decide +kernel
private theorem ug_w16_7045_row7_9 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 562 329077746 12505192629 = (386862304, 17518194421) := by decide +kernel
private theorem ug_w16_7045_row7_10 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 536 386862304 17518194421 = (440386913, 23455746889) := by decide +kernel
private theorem ug_w16_7045_row7_11 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 510 440386913 23455746889 = (489426045, 30150456875) := by decide +kernel
private theorem ug_w16_7045_row7_12 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 484 489426045 30150456875 = (533926332, 37379653486) := by decide +kernel
private theorem ug_w16_7045_row7_13 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 458 533926332 37379653486 = (573887279, 44907398061) := by decide +kernel
private theorem ug_w16_7045_row7_14 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 432 573887279 44907398061 = (609308886, 52497644920) := by decide +kernel
private theorem ug_w16_7045_row7_15 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 406 609308886 52497644920 = (640191153, 59914348383) := by decide +kernel
private theorem ug_w16_7045_row7_16 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 380 640191153 59914348383 = (666534080, 66921462770) := by decide +kernel
private theorem ug_w16_7045_row7_17 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 354 666534080 66921462770 = (688337667, 73282942401) := by decide +kernel
private theorem ug_w16_7045_row7_18 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 328 688337667 73282942401 = (705601995, 78762768488) := by decide +kernel
private theorem ug_w16_7045_row7_19 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 302 705601995 78762768488 = (718383502, 83145063057) := by decide +kernel
private theorem ug_w16_7045_row7_20 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 276 718383502 83145063057 = (727007793, 86321086926) := by decide +kernel
private theorem ug_w16_7045_row7_21 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 250 727007793 86321086926 = (732054861, 88309945441) := by decide +kernel
private theorem ug_w16_7045_row7_22 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 224 732054861 88309945441 = (734333202, 89269463295) := by decide +kernel
private theorem ug_w16_7045_row7_23 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 198 734333202 89269463295 = (734879800, 89515599524) := by decide +kernel
private theorem ug_w16_7045_row7_24 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 172 734879800 89515599524 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7_25 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 146 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7_26 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 120 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7_27 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 94 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7_28 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 68 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7_29 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 42 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7_30 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 26 16 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7_31 : pluckerChunk 498 162 162 78 660 10 81 cML_ug_w16_7045_row7 rIL_ug_w16_7045_row7 6715 16 0 734889306 89520174648 = (734889306, 89520174648) := by decide +kernel
private theorem ug_w16_7045_row7 : pluckerUGFast 498 162 162 78 660 10 = (734889306, 89520174648) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_row7 root_ug_w16_7045_row7 cm_ug_w16_7045_row7 rl_ug_w16_7045_row7
  rw [show 162 + 660 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row7_30]
  exact ug_w16_7045_row7_31
private theorem w16_7045_row7 : rowCheck 2601 2750 1 ⟨366,498,162,162,78,10,12127⟩ = true :=
  rowCheck_of_vals stats_w16_7045_row7 rank_w16_7045_row7 ug_w16_7045_row7 (by decide +kernel)

private theorem stats_w16_7045_row8 : triStatsFast 500 162 162 78 = (2820300, 815530035, 296394570) := by decide +kernel
private theorem rank_w16_7045_row8_0 : triRankChunk 368 162 162 78 70 431 0 = 1456922 := by decide +kernel
private theorem rank_w16_7045_row8_1 : triRankChunk 368 162 162 78 70 361 1456922 = 11091061 := by decide +kernel
private theorem rank_w16_7045_row8_2 : triRankChunk 368 162 162 78 70 291 11091061 = 38181449 := by decide +kernel
private theorem rank_w16_7045_row8_3 : triRankChunk 368 162 162 78 70 221 38181449 = 91837920 := by decide +kernel
private theorem rank_w16_7045_row8_4 : triRankChunk 368 162 162 78 70 151 91837920 = 177561703 := by decide +kernel
private theorem rank_w16_7045_row8_5 : triRankChunk 368 162 162 78 70 81 177561703 = 271779595 := by decide +kernel
private theorem rank_w16_7045_row8_6 : triRankChunk 368 162 162 78 70 11 271779595 = 299974687 := by decide +kernel
private theorem rank_w16_7045_row8_7 : triRankChunk 368 162 162 78 11 0 299974687 = 300077790 := by decide +kernel
private theorem rank_w16_7045_row8 : triRankFastB 368 500 162 162 78 = 300077790 := by
  apply triRankFastB_of_chunk
  rw [show 500 + 1 = 70 + 431 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row8_0]
  rw [show 431 = 70 + 361 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row8_1]
  rw [show 361 = 70 + 291 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row8_2]
  rw [show 291 = 70 + 221 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row8_3]
  rw [show 221 = 70 + 151 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row8_4]
  rw [show 151 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row8_5]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row8_6]
  exact rank_w16_7045_row8_7
private def cML_ug_w16_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_ug_w16_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671]
private theorem cMF_ug_w16_7045_row8 : cFastB 162 162 78 662 162 162 = 6715 := by decide +kernel
private theorem root_ug_w16_7045_row8 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem cm_ug_w16_7045_row8 : buildCMid 162 162 78 662 (nmin (500 + 1) 162) 0 = cML_ug_w16_7045_row8 := by decide +kernel
private theorem rl_ug_w16_7045_row8 : buildRInf 9 6715 200 1 = rIL_ug_w16_7045_row8 := by decide +kernel
private theorem ug_w16_7045_row8_0 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 798 0 0 = (829696, 9806684) := by decide +kernel
private theorem ug_w16_7045_row8_1 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 772 829696 9806684 = (5967972, 83512023) := by decide +kernel
private theorem ug_w16_7045_row8_2 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 746 5967972 83512023 = (19090409, 309012283) := by decide +kernel
private theorem ug_w16_7045_row8_3 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 720 19090409 309012283 = (43453693, 799358667) := by decide +kernel
private theorem ug_w16_7045_row8_4 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 694 43453693 799358667 = (81895616, 1688686350) := by decide +kernel
private theorem ug_w16_7045_row8_5 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 668 81895616 1688686350 = (136835075, 3128144427) := by decide +kernel
private theorem ug_w16_7045_row8_6 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 642 136835075 3128144427 = (204133650, 5273672208) := by decide +kernel
private theorem ug_w16_7045_row8_7 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 616 204133650 5273672208 = (269569605, 8258288614) := by decide +kernel
private theorem ug_w16_7045_row8_8 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 590 269569605 8258288614 = (331858449, 12199793696) := by decide +kernel
private theorem ug_w16_7045_row8_9 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 564 331858449 12199793696 = (390364312, 17150323682) := by decide +kernel
private theorem ug_w16_7045_row8_10 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 538 390364312 17150323682 = (444638729, 23045611059) := by decide +kernel
private theorem ug_w16_7045_row8_11 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 512 444638729 23045611059 = (494440423, 29725123677) := by decide +kernel
private theorem ug_w16_7045_row8_12 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 486 494440423 29725123677 = (539704070, 36969560084) := by decide +kernel
private theorem ug_w16_7045_row8_13 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 460 539704070 36969560084 = (580428377, 44543160495) := by decide +kernel
private theorem ug_w16_7045_row8_14 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 434 580428377 44543160495 = (616613344, 52209879230) := by decide +kernel
private theorem ug_w16_7045_row8_15 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 408 616613344 52209879230 = (648258971, 59733670609) := by decide +kernel
private theorem ug_w16_7045_row8_16 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 382 648258971 59733670609 = (675365258, 66878488952) := by decide +kernel
private theorem ug_w16_7045_row8_17 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 356 675365258 66878488952 = (697932205, 73408288579) := by decide +kernel
private theorem ug_w16_7045_row8_18 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 330 697932205 73408288579 = (715959817, 79087025460) := by decide +kernel
private theorem ug_w16_7045_row8_19 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 304 715959817 79087025460 = (729486299, 83692229429) := by decide +kernel
private theorem ug_w16_7045_row8_20 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 278 729486299 83692229429 = (738790555, 87095872583) := by decide +kernel
private theorem ug_w16_7045_row8_21 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 252 738790555 87095872583 = (744408583, 89295161399) := by decide +kernel
private theorem ug_w16_7045_row8_22 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 226 744408583 89295161399 = (747104939, 90422811381) := by decide +kernel
private theorem ug_w16_7045_row8_23 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 200 747104939 90422811381 = (747872667, 90766035767) := by decide +kernel
private theorem ug_w16_7045_row8_24 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 174 747872667 90766035767 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8_25 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 148 747906099 90781978462 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8_26 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 122 747906099 90781978462 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8_27 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 96 747906099 90781978462 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8_28 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 70 747906099 90781978462 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8_29 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 44 747906099 90781978462 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8_30 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 26 18 747906099 90781978462 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8_31 : pluckerChunk 500 162 162 78 662 9 81 cML_ug_w16_7045_row8 rIL_ug_w16_7045_row8 6715 18 0 747906099 90781978462 = (747906099, 90781978462) := by decide +kernel
private theorem ug_w16_7045_row8 : pluckerUGFast 500 162 162 78 662 9 = (747906099, 90781978462) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_row8 root_ug_w16_7045_row8 cm_ug_w16_7045_row8 rl_ug_w16_7045_row8
  rw [show 162 + 662 = 26 + 798 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_0]
  rw [show 798 = 26 + 772 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_1]
  rw [show 772 = 26 + 746 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_2]
  rw [show 746 = 26 + 720 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_3]
  rw [show 720 = 26 + 694 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_4]
  rw [show 694 = 26 + 668 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_5]
  rw [show 668 = 26 + 642 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_6]
  rw [show 642 = 26 + 616 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_7]
  rw [show 616 = 26 + 590 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_8]
  rw [show 590 = 26 + 564 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_9]
  rw [show 564 = 26 + 538 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_10]
  rw [show 538 = 26 + 512 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_11]
  rw [show 512 = 26 + 486 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_12]
  rw [show 486 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_13]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_14]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_15]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_16]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_17]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_18]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_19]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_20]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_21]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_22]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_23]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_24]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_25]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_26]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_27]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_28]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_29]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row8_30]
  exact ug_w16_7045_row8_31
private theorem w16_7045_row8 : rowCheck 2601 2750 1 ⟨368,500,162,162,78,9,6355⟩ = true :=
  rowCheck_of_vals stats_w16_7045_row8 rank_w16_7045_row8 ug_w16_7045_row8 (by decide +kernel)

private theorem stats_w16_7045_row9 : triStatsFast 413 136 136 64 = (1641770, 392957175, 144567020) := by decide +kernel
private theorem rank_w16_7045_row9_0 : triRankChunk 304 136 136 64 70 344 0 = 1284075 := by decide +kernel
private theorem rank_w16_7045_row9_1 : triRankChunk 304 136 136 64 70 274 1284075 = 9786450 := by decide +kernel
private theorem rank_w16_7045_row9_2 : triRankChunk 304 136 136 64 70 204 9786450 = 33333141 := by decide +kernel
private theorem rank_w16_7045_row9_3 : triRankChunk 304 136 136 64 70 134 33333141 = 78366126 := by decide +kernel
private theorem rank_w16_7045_row9_4 : triRankChunk 304 136 136 64 70 64 78366126 = 132236530 := by decide +kernel
private theorem rank_w16_7045_row9_5 : triRankChunk 304 136 136 64 64 0 132236530 = 143985410 := by decide +kernel
private theorem rank_w16_7045_row9 : triRankFastB 304 413 136 136 64 = 143985410 := by
  apply triRankFastB_of_chunk
  rw [show 413 + 1 = 70 + 344 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row9_0]
  rw [show 344 = 70 + 274 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row9_1]
  rw [show 274 = 70 + 204 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row9_2]
  rw [show 204 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row9_3]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row9_4]
  exact rank_w16_7045_row9_5
private def cML_ug_w16_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2729, 2792, 2854, 2915, 2975, 3034, 3092, 3149, 3205, 3260, 3314, 3367, 3419, 3470, 3520, 3569, 3617, 3664, 3710, 3755, 3799, 3842, 3884, 3925, 3965, 4004, 4042, 4079, 4115, 4150, 4184, 4217, 4249, 4280, 4310, 4339, 4367, 4394, 4420, 4445, 4469, 4492, 4514, 4535, 4555, 4574, 4592, 4609, 4625, 4640, 4654, 4667, 4679, 4690, 4700, 4709, 4717, 4724, 4730, 4735, 4739, 4742, 4744]
private def rIL_ug_w16_7045_row9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743]
private theorem cMF_ug_w16_7045_row9 : cFastB 136 136 64 549 136 136 = 4745 := by decide +kernel
private theorem root_ug_w16_7045_row9 : Nat.sqrt 4745 = 68 := by decide +kernel
private theorem cm_ug_w16_7045_row9 : buildCMid 136 136 64 549 (nmin (413 + 1) 136) 0 = cML_ug_w16_7045_row9 := by decide +kernel
private theorem rl_ug_w16_7045_row9 : buildRInf 3 4745 200 1 = rIL_ug_w16_7045_row9 := by decide +kernel
private theorem ug_w16_7045_row9_0 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 659 0 0 = (689647, 4014296) := by decide +kernel
private theorem ug_w16_7045_row9_1 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 633 689647 4014296 = (4934979, 39471594) := by decide +kernel
private theorem ug_w16_7045_row9_2 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 607 4934979 39471594 = (15699749, 160113598) := by decide +kernel
private theorem ug_w16_7045_row9_3 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 581 15699749 160113598 = (35528815, 441181116) := by decide +kernel
private theorem ug_w16_7045_row9_4 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 555 35528815 441181116 = (66548141, 975343170) := by decide +kernel
private theorem ug_w16_7045_row9_5 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 529 66548141 975343170 = (106135432, 1865136752) := by decide +kernel
private theorem ug_w16_7045_row9_6 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 503 106135432 1865136752 = (144558008, 3206121164) := by decide +kernel
private theorem ug_w16_7045_row9_7 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 477 144558008 3206121164 = (180862709, 5082153208) := by decide +kernel
private theorem ug_w16_7045_row9_8 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 451 180862709 5082153208 = (214512521, 7532319195) := by decide +kernel
private theorem ug_w16_7045_row9_9 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 425 214512521 7532319195 = (245131794, 10506530313) := by decide +kernel
private theorem ug_w16_7045_row9_10 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 399 245131794 10506530313 = (272562967, 13876800876) := by decide +kernel
private theorem ug_w16_7045_row9_11 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 373 272562967 13876800876 = (296786530, 17480256641) := by decide +kernel
private theorem ug_w16_7045_row9_12 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 347 296786530 17480256641 = (317802473, 21150103042) := by decide +kernel
private theorem ug_w16_7045_row9_13 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 321 317802473 21150103042 = (335610796, 24719543839) := by decide +kernel
private theorem ug_w16_7045_row9_14 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 295 335610796 24719543839 = (350211499, 28021782792) := by decide +kernel
private theorem ug_w16_7045_row9_15 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 269 350211499 28021782792 = (361604662, 30890045021) := by decide +kernel
private theorem ug_w16_7045_row9_16 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 243 361604662 30890045021 = (369828176, 33168612837) := by decide +kernel
private theorem ug_w16_7045_row9_17 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 217 369828176 33168612837 = (375107879, 34764455880) := by decide +kernel
private theorem ug_w16_7045_row9_18 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 191 375107879 34764455880 = (377900747, 35680009831) := by decide +kernel
private theorem ug_w16_7045_row9_19 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 165 377900747 35680009831 = (378892244, 36031760435) := by decide +kernel
private theorem ug_w16_7045_row9_20 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 139 378892244 36031760435 = (378994951, 36071041510) := by decide +kernel
private theorem ug_w16_7045_row9_21 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 113 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem ug_w16_7045_row9_22 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 87 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem ug_w16_7045_row9_23 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 61 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem ug_w16_7045_row9_24 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 35 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem ug_w16_7045_row9_25 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 26 9 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem ug_w16_7045_row9_26 : pluckerChunk 413 136 136 64 549 3 68 cML_ug_w16_7045_row9 rIL_ug_w16_7045_row9 4745 9 0 378994951 36071041510 = (378994951, 36071041510) := by decide +kernel
private theorem ug_w16_7045_row9 : pluckerUGFast 413 136 136 64 549 3 = (378994951, 36071041510) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_row9 root_ug_w16_7045_row9 cm_ug_w16_7045_row9 rl_ug_w16_7045_row9
  rw [show 136 + 549 = 26 + 659 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_0]
  rw [show 659 = 26 + 633 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_1]
  rw [show 633 = 26 + 607 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_2]
  rw [show 607 = 26 + 581 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_3]
  rw [show 581 = 26 + 555 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_4]
  rw [show 555 = 26 + 529 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_5]
  rw [show 529 = 26 + 503 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_6]
  rw [show 503 = 26 + 477 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_7]
  rw [show 477 = 26 + 451 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_8]
  rw [show 451 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_9]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_10]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_11]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_12]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_13]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_14]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_15]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_16]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_17]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_18]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_19]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_20]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_21]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_22]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_23]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_24]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row9_25]
  exact ug_w16_7045_row9_26
private theorem w16_7045_row9 : rowCheck 2601 2750 1 ⟨304,413,136,136,64,3,1941⟩ = true :=
  rowCheck_of_vals stats_w16_7045_row9 rank_w16_7045_row9 ug_w16_7045_row9 (by decide +kernel)

private theorem stats_w16_7045_row10 : triStatsFast 71 22 22 10 = (8723, 355927, 122716) := by decide +kernel
private theorem rank_w16_7045_row10_0 : triRankChunk 52 22 22 10 70 2 0 = 133144 := by decide +kernel
private theorem rank_w16_7045_row10_1 : triRankChunk 52 22 22 10 2 0 133144 = 133349 := by decide +kernel
private theorem rank_w16_7045_row10 : triRankFastB 52 71 22 22 10 = 133349 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_row10_0]
  exact rank_w16_7045_row10_1
private def cML_ug_w16_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_ug_w16_7045_row10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem cMF_ug_w16_7045_row10 : cFastB 22 22 10 93 22 22 = 143 := by decide +kernel
private theorem root_ug_w16_7045_row10 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_ug_w16_7045_row10 : buildCMid 22 22 10 93 (nmin (71 + 1) 22) 0 = cML_ug_w16_7045_row10 := by decide +kernel
private theorem rl_ug_w16_7045_row10 : buildRInf 2 143 200 1 = rIL_ug_w16_7045_row10 := by decide +kernel
private theorem ug_w16_7045_row10_0 : pluckerChunk 71 22 22 10 93 2 11 cML_ug_w16_7045_row10 rIL_ug_w16_7045_row10 143 26 89 0 0 = (95759, 485117) := by decide +kernel
private theorem ug_w16_7045_row10_1 : pluckerChunk 71 22 22 10 93 2 11 cML_ug_w16_7045_row10 rIL_ug_w16_7045_row10 143 26 63 95759 485117 = (251952, 3258405) := by decide +kernel
private theorem ug_w16_7045_row10_2 : pluckerChunk 71 22 22 10 93 2 11 cML_ug_w16_7045_row10 rIL_ug_w16_7045_row10 143 26 37 251952 3258405 = (312651, 5767215) := by decide +kernel
private theorem ug_w16_7045_row10_3 : pluckerChunk 71 22 22 10 93 2 11 cML_ug_w16_7045_row10 rIL_ug_w16_7045_row10 143 26 11 312651 5767215 = (314871, 5902108) := by decide +kernel
private theorem ug_w16_7045_row10_4 : pluckerChunk 71 22 22 10 93 2 11 cML_ug_w16_7045_row10 rIL_ug_w16_7045_row10 143 11 0 314871 5902108 = (314871, 5902108) := by decide +kernel
private theorem ug_w16_7045_row10 : pluckerUGFast 71 22 22 10 93 2 = (314871, 5902108) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_row10 root_ug_w16_7045_row10 cm_ug_w16_7045_row10 rl_ug_w16_7045_row10
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row10_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row10_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row10_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_row10_3]
  exact ug_w16_7045_row10_4
private theorem w16_7045_row10 : rowCheck 2601 2750 2 ⟨52,71,22,22,10,2,102⟩ = true :=
  rowCheck_of_vals stats_w16_7045_row10 rank_w16_7045_row10 ug_w16_7045_row10 (by decide +kernel)

private theorem stats_w16_7045_stage0 : triStatsFast 208 66 66 29 = (200640, 24065875, 8516790) := by decide +kernel
private theorem rank_w16_7045_stage0_0 : triRankChunk 153 66 66 29 70 139 0 = 557369 := by decide +kernel
private theorem rank_w16_7045_stage0_1 : triRankChunk 153 66 66 29 70 69 557369 = 4617840 := by decide +kernel
private theorem rank_w16_7045_stage0_2 : triRankChunk 153 66 66 29 69 0 4617840 = 8935685 := by decide +kernel
private theorem rank_w16_7045_stage0 : triRankFastB 153 208 66 66 29 = 8935685 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 70 + 139 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage0_0]
  rw [show 139 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage0_1]
  exact rank_w16_7045_stage0_2
private def cML_ug_w16_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_ug_w16_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w16_7045_stage0 : cFastB 66 66 29 274 66 66 = 1140 := by decide +kernel
private theorem root_ug_w16_7045_stage0 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem cm_ug_w16_7045_stage0 : buildCMid 66 66 29 274 (nmin (208 + 1) 66) 0 = cML_ug_w16_7045_stage0 := by decide +kernel
private theorem rl_ug_w16_7045_stage0 : buildRInf 48 1140 200 1 = rIL_ug_w16_7045_stage0 := by decide +kernel
private theorem ug_w16_7045_stage0_0 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 314 0 0 = (257397, 13084161) := by decide +kernel
private theorem ug_w16_7045_stage0_1 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 288 257397 13084161 = (1746729, 92665149) := by decide +kernel
private theorem ug_w16_7045_stage0_2 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 262 1746729 92665149 = (4899870, 278570884) := by decide +kernel
private theorem ug_w16_7045_stage0_3 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 236 4899870 278570884 = (7715176, 506626972) := by decide +kernel
private theorem ug_w16_7045_stage0_4 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 210 7715176 506626972 = (9759842, 725409692) := by decide +kernel
private theorem ug_w16_7045_stage0_5 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 184 9759842 725409692 = (11033868, 894845758) := by decide +kernel
private theorem ug_w16_7045_stage0_6 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 158 11033868 894845758 = (11551895, 977165143) := by decide +kernel
private theorem ug_w16_7045_stage0_7 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 132 11551895 977165143 = (11594311, 984968181) := by decide +kernel
private theorem ug_w16_7045_stage0_8 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 106 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem ug_w16_7045_stage0_9 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 80 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem ug_w16_7045_stage0_10 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 54 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem ug_w16_7045_stage0_11 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 28 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem ug_w16_7045_stage0_12 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 26 2 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem ug_w16_7045_stage0_13 : pluckerChunk 208 66 66 29 274 48 33 cML_ug_w16_7045_stage0 rIL_ug_w16_7045_stage0 1140 2 0 11594311 984968181 = (11594311, 984968181) := by decide +kernel
private theorem ug_w16_7045_stage0 : pluckerUGFast 208 66 66 29 274 48 = (11594311, 984968181) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage0 root_ug_w16_7045_stage0 cm_ug_w16_7045_stage0 rl_ug_w16_7045_stage0
  rw [show 66 + 274 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_0]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_1]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_2]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_3]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_4]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_5]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_6]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_7]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_8]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_9]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_10]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_11]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage0_12]
  exact ug_w16_7045_stage0_13
private def cML_other_w16_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_other_w16_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125]
private theorem cMF_other_w16_7045_stage0 : cFastB 66 66 29 274 66 66 = 1140 := by decide +kernel
private theorem root_other_w16_7045_stage0 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem cm_other_w16_7045_stage0 : buildCMid 66 66 29 274 (nmin (208 + 1) 66) 0 = cML_other_w16_7045_stage0 := by decide +kernel
private theorem rl_other_w16_7045_stage0 : buildRInf 9 1140 200 1 = rIL_other_w16_7045_stage0 := by decide +kernel
private theorem other_w16_7045_stage0_0 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 314 0 0 = (324828, 3842292) := by decide +kernel
private theorem other_w16_7045_stage0_1 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 288 324828 3842292 = (2244096, 31490763) := by decide +kernel
private theorem other_w16_7045_stage0_2 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 262 2244096 31490763 = (6458395, 111213943) := by decide +kernel
private theorem other_w16_7045_stage0_3 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 236 6458395 111213943 = (10593274, 261327783) := by decide +kernel
private theorem other_w16_7045_stage0_4 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 210 10593274 261327783 = (13983509, 468806175) := by decide +kernel
private theorem other_w16_7045_stage0_5 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 184 13983509 468806175 = (16603139, 696905995) := by decide +kernel
private theorem other_w16_7045_stage0_6 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 158 16603139 696905995 = (18452129, 905557295) := by decide +kernel
private theorem other_w16_7045_stage0_7 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 132 18452129 905557295 = (19530889, 1054748238) := by decide +kernel
private theorem other_w16_7045_stage0_8 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 106 19530889 1054748238 = (19914428, 1117291955) := by decide +kernel
private theorem other_w16_7045_stage0_9 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 80 19914428 1117291955 = (19943939, 1122794809) := by decide +kernel
private theorem other_w16_7045_stage0_10 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 54 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem other_w16_7045_stage0_11 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 28 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem other_w16_7045_stage0_12 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 26 2 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem other_w16_7045_stage0_13 : pluckerChunk 208 66 66 29 274 9 33 cML_other_w16_7045_stage0 rIL_other_w16_7045_stage0 1140 2 0 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem other_w16_7045_stage0 : pluckerUGFast 208 66 66 29 274 9 = (19943939, 1122794809) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage0 root_other_w16_7045_stage0 cm_other_w16_7045_stage0 rl_other_w16_7045_stage0
  rw [show 66 + 274 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_0]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_1]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_2]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_3]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_4]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_5]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_6]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_7]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_8]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_9]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_10]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_11]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage0_12]
  exact other_w16_7045_stage0_13
theorem w16_7045_stage0 : skewCheck 2601 2750 25000 9 ⟨153,208,66,66,29,48,146⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage0 rank_w16_7045_stage0 other_w16_7045_stage0 ug_w16_7045_stage0 (by decide +kernel)

private theorem stats_w16_7045_stage1 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem rank_w16_7045_stage1_0 : triRankChunk 135 58 58 26 70 115 0 = 487084 := by decide +kernel
private theorem rank_w16_7045_stage1_1 : triRankChunk 135 58 58 26 70 45 487084 = 3942459 := by decide +kernel
private theorem rank_w16_7045_stage1_2 : triRankChunk 135 58 58 26 45 0 3942459 = 5453679 := by decide +kernel
private theorem rank_w16_7045_stage1 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage1_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage1_1]
  exact rank_w16_7045_stage1_2
private def cML_ug_w16_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_ug_w16_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w16_7045_stage1 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_ug_w16_7045_stage1 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_ug_w16_7045_stage1 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_ug_w16_7045_stage1 := by decide +kernel
private theorem rl_ug_w16_7045_stage1 : buildRInf 34 891 200 1 = rIL_ug_w16_7045_stage1 := by decide +kernel
private theorem ug_w16_7045_stage1_0 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 274 0 0 = (240107, 8844093) := by decide +kernel
private theorem ug_w16_7045_stage1_1 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 248 240107 8844093 = (1619199, 63241143) := by decide +kernel
private theorem ug_w16_7045_stage1_2 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 222 1619199 63241143 = (4048768, 181793276) := by decide +kernel
private theorem ug_w16_7045_stage1_3 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 196 4048768 181793276 = (5947821, 322049197) := by decide +kernel
private theorem ug_w16_7045_stage1_4 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 170 5947821 322049197 = (7244558, 451434362) := by decide +kernel
private theorem ug_w16_7045_stage1_5 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 144 7244558 451434362 = (7939060, 538636595) := by decide +kernel
private theorem ug_w16_7045_stage1_6 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 118 7939060 538636595 = (8096620, 562322284) := by decide +kernel
private theorem ug_w16_7045_stage1_7 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 92 8096620 562322284 = (8096742, 562344171) := by decide +kernel
private theorem ug_w16_7045_stage1_8 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 66 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w16_7045_stage1_9 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 40 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w16_7045_stage1_10 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 26 14 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w16_7045_stage1_11 : pluckerChunk 184 58 58 26 242 34 29 cML_ug_w16_7045_stage1 rIL_ug_w16_7045_stage1 891 14 0 8096742 562344171 = (8096742, 562344171) := by decide +kernel
private theorem ug_w16_7045_stage1 : pluckerUGFast 184 58 58 26 242 34 = (8096742, 562344171) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage1 root_ug_w16_7045_stage1 cm_ug_w16_7045_stage1 rl_ug_w16_7045_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage1_10]
  exact ug_w16_7045_stage1_11
private def cML_other_w16_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_other_w16_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858]
private theorem cMF_other_w16_7045_stage1 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem root_other_w16_7045_stage1 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_other_w16_7045_stage1 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_other_w16_7045_stage1 := by decide +kernel
private theorem rl_other_w16_7045_stage1 : buildRInf 11 891 200 1 = rIL_other_w16_7045_stage1 := by decide +kernel
private theorem other_w16_7045_stage1_0 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 274 0 0 = (279874, 3870964) := by decide +kernel
private theorem other_w16_7045_stage1_1 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 248 279874 3870964 = (1912518, 30683769) := by decide +kernel
private theorem other_w16_7045_stage1_2 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 222 1912518 30683769 = (4898398, 103027407) := by decide +kernel
private theorem other_w16_7045_stage1_3 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 196 4898398 103027407 = (7411808, 221547643) := by decide +kernel
private theorem other_w16_7045_stage1_4 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 170 7411808 221547643 = (9323575, 361114356) := by decide +kernel
private theorem other_w16_7045_stage1_5 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 144 9323575 361114356 = (10633026, 490471441) := by decide +kernel
private theorem other_w16_7045_stage1_6 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 118 10633026 490471441 = (11340571, 578352641) := by decide +kernel
private theorem other_w16_7045_stage1_7 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 92 11340571 578352641 = (11526119, 605914298) := by decide +kernel
private theorem other_w16_7045_stage1_8 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 66 11526119 605914298 = (11528811, 606379345) := by decide +kernel
private theorem other_w16_7045_stage1_9 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 40 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem other_w16_7045_stage1_10 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 26 14 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem other_w16_7045_stage1_11 : pluckerChunk 184 58 58 26 242 11 29 cML_other_w16_7045_stage1 rIL_other_w16_7045_stage1 891 14 0 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem other_w16_7045_stage1 : pluckerUGFast 184 58 58 26 242 11 = (11528811, 606379345) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage1 root_other_w16_7045_stage1 cm_other_w16_7045_stage1 rl_other_w16_7045_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage1_10]
  exact other_w16_7045_stage1_11
theorem w16_7045_stage1 : skewCheck 2601 2750 25000 11 ⟨135,184,58,58,26,34,139⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage1 rank_w16_7045_stage1 other_w16_7045_stage1 ug_w16_7045_stage1 (by decide +kernel)

private theorem stats_w16_7045_stage2 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem rank_w16_7045_stage2_0 : triRankChunk 134 57 57 26 70 114 0 = 463879 := by decide +kernel
private theorem rank_w16_7045_stage2_1 : triRankChunk 134 57 57 26 70 44 463879 = 3811140 := by decide +kernel
private theorem rank_w16_7045_stage2_2 : triRankChunk 134 57 57 26 44 0 3811140 = 5229525 := by decide +kernel
private theorem rank_w16_7045_stage2 : triRankFastB 134 183 57 57 26 = 5229525 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage2_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage2_1]
  exact rank_w16_7045_stage2_2
private def cML_ug_w16_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w16_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem cMF_ug_w16_7045_stage2 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_ug_w16_7045_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w16_7045_stage2 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_ug_w16_7045_stage2 := by decide +kernel
private theorem rl_ug_w16_7045_stage2 : buildRInf 28 864 200 1 = rIL_ug_w16_7045_stage2 := by decide +kernel
private theorem ug_w16_7045_stage2_0 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 271 0 0 = (248752, 7669836) := by decide +kernel
private theorem ug_w16_7045_stage2_1 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 245 248752 7669836 = (1682964, 55628259) := by decide +kernel
private theorem ug_w16_7045_stage2_2 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 219 1682964 55628259 = (4160483, 163048890) := by decide +kernel
private theorem ug_w16_7045_stage2_3 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 193 4160483 163048890 = (6107129, 296708000) := by decide +kernel
private theorem ug_w16_7045_stage2_4 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 167 6107129 296708000 = (7469711, 425585086) := by decide +kernel
private theorem ug_w16_7045_stage2_5 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 141 7469711 425585086 = (8248229, 519308568) := by decide +kernel
private theorem ug_w16_7045_stage2_6 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 115 8248229 519308568 = (8475898, 552422597) := by decide +kernel
private theorem ug_w16_7045_stage2_7 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 89 8475898 552422597 = (8478730, 552907970) := by decide +kernel
private theorem ug_w16_7045_stage2_8 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 63 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w16_7045_stage2_9 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 37 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w16_7045_stage2_10 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 26 11 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w16_7045_stage2_11 : pluckerChunk 183 57 57 26 240 28 29 cML_ug_w16_7045_stage2 rIL_ug_w16_7045_stage2 864 11 0 8478730 552907970 = (8478730, 552907970) := by decide +kernel
private theorem ug_w16_7045_stage2 : pluckerUGFast 183 57 57 26 240 28 = (8478730, 552907970) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage2 root_ug_w16_7045_stage2 cm_ug_w16_7045_stage2 rl_ug_w16_7045_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage2_10]
  exact ug_w16_7045_stage2_11
private def cML_other_w16_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w16_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841]
private theorem cMF_other_w16_7045_stage2 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem root_other_w16_7045_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w16_7045_stage2 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_other_w16_7045_stage2 := by decide +kernel
private theorem rl_other_w16_7045_stage2 : buildRInf 14 864 200 1 = rIL_other_w16_7045_stage2 := by decide +kernel
private theorem other_w16_7045_stage2_0 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 271 0 0 = (272958, 4594302) := by decide +kernel
private theorem other_w16_7045_stage2_1 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 245 272958 4594302 = (1861506, 35453643) := by decide +kernel
private theorem other_w16_7045_stage2_2 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 219 1861506 35453643 = (4672311, 114931134) := by decide +kernel
private theorem other_w16_7045_stage2_3 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 193 4672311 114931134 = (6978756, 236079139) := by decide +kernel
private theorem other_w16_7045_stage2_4 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 167 6978756 236079139 = (8701152, 371154131) := by decide +kernel
private theorem other_w16_7045_stage2_5 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 141 8701152 371154131 = (9839484, 489786099) := by decide +kernel
private theorem other_w16_7045_stage2_6 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 115 9839484 489786099 = (10395537, 561845251) := by decide +kernel
private theorem other_w16_7045_stage2_7 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 89 10395537 561845251 = (10493596, 576895103) := by decide +kernel
private theorem other_w16_7045_stage2_8 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 63 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w16_7045_stage2_9 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 37 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w16_7045_stage2_10 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 26 11 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w16_7045_stage2_11 : pluckerChunk 183 57 57 26 240 14 29 cML_other_w16_7045_stage2 rIL_other_w16_7045_stage2 864 11 0 10493596 576895103 = (10493596, 576895103) := by decide +kernel
private theorem other_w16_7045_stage2 : pluckerUGFast 183 57 57 26 240 14 = (10493596, 576895103) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage2 root_other_w16_7045_stage2 cm_other_w16_7045_stage2 rl_other_w16_7045_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage2_10]
  exact other_w16_7045_stage2_11
theorem w16_7045_stage2 : skewCheck 2601 2750 25000 14 ⟨134,183,57,57,26,28,140⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage2 rank_w16_7045_stage2 other_w16_7045_stage2 ug_w16_7045_stage2 (by decide +kernel)

private theorem stats_w16_7045_stage3 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w16_7045_stage3_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem rank_w16_7045_stage3_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem rank_w16_7045_stage3_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
private theorem rank_w16_7045_stage3 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage3_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage3_1]
  exact rank_w16_7045_stage3_2
private def cML_ug_w16_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w16_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883]
private theorem cMF_ug_w16_7045_stage3 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_ug_w16_7045_stage3 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w16_7045_stage3 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_ug_w16_7045_stage3 := by decide +kernel
private theorem rl_ug_w16_7045_stage3 : buildRInf 26 896 200 1 = rIL_ug_w16_7045_stage3 := by decide +kernel
private theorem ug_w16_7045_stage3_0 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 274 0 0 = (253939, 7321789) := by decide +kernel
private theorem ug_w16_7045_stage3_1 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 248 253939 7321789 = (1721223, 53447199) := by decide +kernel
private theorem ug_w16_7045_stage3_2 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 222 1721223 53447199 = (4347277, 160223817) := by decide +kernel
private theorem ug_w16_7045_stage3_3 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 196 4347277 160223817 = (6447375, 298158627) := by decide +kernel
private theorem ug_w16_7045_stage3_4 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 170 6447375 298158627 = (7941777, 435061861) := by decide +kernel
private theorem ug_w16_7045_stage3_5 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 144 7941777 435061861 = (8830483, 539437306) := by decide +kernel
private theorem ug_w16_7045_stage3_6 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 118 8830483 539437306 = (9134229, 582794614) := by decide +kernel
private theorem ug_w16_7045_stage3_7 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 92 9134229 582794614 = (9144471, 584511061) := by decide +kernel
private theorem ug_w16_7045_stage3_8 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 66 9144471 584511061 = (9144471, 584511061) := by decide +kernel
private theorem ug_w16_7045_stage3_9 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 40 9144471 584511061 = (9144471, 584511061) := by decide +kernel
private theorem ug_w16_7045_stage3_10 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 26 14 9144471 584511061 = (9144471, 584511061) := by decide +kernel
private theorem ug_w16_7045_stage3_11 : pluckerChunk 184 58 58 27 242 26 29 cML_ug_w16_7045_stage3 rIL_ug_w16_7045_stage3 896 14 0 9144471 584511061 = (9144471, 584511061) := by decide +kernel
private theorem ug_w16_7045_stage3 : pluckerUGFast 184 58 58 27 242 26 = (9144471, 584511061) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage3 root_ug_w16_7045_stage3 cm_ug_w16_7045_stage3 rl_ug_w16_7045_stage3
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage3_10]
  exact ug_w16_7045_stage3_11
private def cML_other_w16_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w16_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874]
private theorem cMF_other_w16_7045_stage3 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_other_w16_7045_stage3 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w16_7045_stage3 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_other_w16_7045_stage3 := by decide +kernel
private theorem rl_other_w16_7045_stage3 : buildRInf 19 896 200 1 = rIL_other_w16_7045_stage3 := by decide +kernel
private theorem other_w16_7045_stage3_0 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 274 0 0 = (266042, 5808228) := by decide +kernel
private theorem other_w16_7045_stage3_1 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 248 266042 5808228 = (1810494, 43538433) := by decide +kernel
private theorem other_w16_7045_stage3_2 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 222 1810494 43538433 = (4604983, 136454665) := by decide +kernel
private theorem other_w16_7045_stage3_3 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 196 4604983 136454665 = (6884845, 268496445) := by decide +kernel
private theorem other_w16_7045_stage3_4 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 170 6884845 268496445 = (8559011, 408854377) := by decide +kernel
private theorem other_w16_7045_stage3_5 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 144 8559011 408854377 = (9627481, 526032269) := by decide +kernel
private theorem other_w16_7045_stage3_6 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 118 9627481 526032269 = (10095475, 589255634) := by decide +kernel
private theorem other_w16_7045_stage3_7 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 92 10095475 589255634 = (10147334, 597499606) := by decide +kernel
private theorem other_w16_7045_stage3_8 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 66 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w16_7045_stage3_9 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 40 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w16_7045_stage3_10 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 26 14 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w16_7045_stage3_11 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w16_7045_stage3 rIL_other_w16_7045_stage3 896 14 0 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w16_7045_stage3 : pluckerUGFast 184 58 58 27 242 19 = (10147334, 597499606) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage3 root_other_w16_7045_stage3 cm_other_w16_7045_stage3 rl_other_w16_7045_stage3
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage3_10]
  exact other_w16_7045_stage3_11
theorem w16_7045_stage3 : skewCheck 2601 2750 25000 19 ⟨135,184,58,58,27,26,161⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage3 rank_w16_7045_stage3 other_w16_7045_stage3 ug_w16_7045_stage3 (by decide +kernel)

private theorem stats_w16_7045_stage4 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w16_7045_stage4_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem rank_w16_7045_stage4_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem rank_w16_7045_stage4_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
private theorem rank_w16_7045_stage4 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage4_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage4_1]
  exact rank_w16_7045_stage4_2
private def cML_ug_w16_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w16_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841]
private theorem cMF_ug_w16_7045_stage4 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_ug_w16_7045_stage4 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w16_7045_stage4 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_ug_w16_7045_stage4 := by decide +kernel
private theorem rl_ug_w16_7045_stage4 : buildRInf 22 864 200 1 = rIL_ug_w16_7045_stage4 := by decide +kernel
private theorem ug_w16_7045_stage4_0 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 272 0 0 = (260855, 6477645) := by decide +kernel
private theorem ug_w16_7045_stage4_1 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 246 260855 6477645 = (1772235, 47938083) := by decide +kernel
private theorem ug_w16_7045_stage4_2 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 220 1772235 47938083 = (4408937, 145878740) := by decide +kernel
private theorem ug_w16_7045_stage4_3 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 194 4408937 145878740 = (6519955, 277457902) := by decide +kernel
private theorem ug_w16_7045_stage4_4 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 168 6519955 277457902 = (8046909, 412218320) := by decide +kernel
private theorem ug_w16_7045_stage4_5 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 142 8046909 412218320 = (8989799, 519788666) := by decide +kernel
private theorem ug_w16_7045_stage4_6 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 116 8989799 519788666 = (9358625, 571216429) := by decide +kernel
private theorem ug_w16_7045_stage4_7 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 90 9358625 571216429 = (9382748, 575160309) := by decide +kernel
private theorem ug_w16_7045_stage4_8 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 64 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w16_7045_stage4_9 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 38 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w16_7045_stage4_10 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 26 12 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w16_7045_stage4_11 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w16_7045_stage4 rIL_ug_w16_7045_stage4 864 12 0 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w16_7045_stage4 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage4 root_ug_w16_7045_stage4 cm_ug_w16_7045_stage4 rl_ug_w16_7045_stage4
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage4_10]
  exact ug_w16_7045_stage4_11
private def cML_other_w16_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w16_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_other_w16_7045_stage4 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_other_w16_7045_stage4 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w16_7045_stage4 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_other_w16_7045_stage4 := by decide +kernel
private theorem rl_other_w16_7045_stage4 : buildRInf 21 864 200 1 = rIL_other_w16_7045_stage4 := by decide +kernel
private theorem other_w16_7045_stage4_0 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem other_w16_7045_stage4_1 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem other_w16_7045_stage4_2 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem other_w16_7045_stage4_3 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem other_w16_7045_stage4_4 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem other_w16_7045_stage4_5 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem other_w16_7045_stage4_6 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem other_w16_7045_stage4_7 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem other_w16_7045_stage4_8 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w16_7045_stage4_9 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w16_7045_stage4_10 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w16_7045_stage4_11 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w16_7045_stage4 rIL_other_w16_7045_stage4 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w16_7045_stage4 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage4 root_other_w16_7045_stage4 cm_other_w16_7045_stage4 rl_other_w16_7045_stage4
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage4_10]
  exact other_w16_7045_stage4_11
theorem w16_7045_stage4 : skewCheck 2601 2750 25000 21 ⟨135,184,57,57,26,22,155⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage4 rank_w16_7045_stage4 other_w16_7045_stage4 ug_w16_7045_stage4 (by decide +kernel)

private theorem stats_w16_7045_stage5 : triStatsFast 176 53 53 20 = (107457, 10832570, 3595508) := by decide +kernel
private theorem rank_w16_7045_stage5_0 : triRankChunk 129 53 53 20 70 107 0 = 391373 := by decide +kernel
private theorem rank_w16_7045_stage5_1 : triRankChunk 129 53 53 20 70 37 391373 = 3208436 := by decide +kernel
private theorem rank_w16_7045_stage5_2 : triRankChunk 129 53 53 20 37 0 3208436 = 4060731 := by decide +kernel
private theorem rank_w16_7045_stage5 : triRankFastB 129 176 53 53 20 = 4060731 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage5_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage5_1]
  exact rank_w16_7045_stage5_2
private def cML_ug_w16_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_ug_w16_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem cMF_ug_w16_7045_stage5 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem root_ug_w16_7045_stage5 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem cm_ug_w16_7045_stage5 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_ug_w16_7045_stage5 := by decide +kernel
private theorem rl_ug_w16_7045_stage5 : buildRInf 22 714 200 1 = rIL_ug_w16_7045_stage5 := by decide +kernel
private theorem ug_w16_7045_stage5_0 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 256 0 0 = (247023, 6134421) := by decide +kernel
private theorem ug_w16_7045_stage5_1 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 230 247023 6134421 = (1653125, 44903662) := by decide +kernel
private theorem ug_w16_7045_stage5_2 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 204 1653125 44903662 = (3687008, 127642291) := by decide +kernel
private theorem ug_w16_7045_stage5_3 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 178 3687008 127642291 = (5241210, 231100620) := by decide +kernel
private theorem ug_w16_7045_stage5_4 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 152 5241210 231100620 = (6312748, 330187257) := by decide +kernel
private theorem ug_w16_7045_stage5_5 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 126 6312748 330187257 = (6901623, 399803344) := by decide +kernel
private theorem ug_w16_7045_stage5_6 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 100 6901623 399803344 = (7046213, 420454717) := by decide +kernel
private theorem ug_w16_7045_stage5_7 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 74 7046213 420454717 = (7046538, 420509915) := by decide +kernel
private theorem ug_w16_7045_stage5_8 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 48 7046538 420509915 = (7046538, 420509915) := by decide +kernel
private theorem ug_w16_7045_stage5_9 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 26 22 7046538 420509915 = (7046538, 420509915) := by decide +kernel
private theorem ug_w16_7045_stage5_10 : pluckerChunk 176 53 53 20 229 22 26 cML_ug_w16_7045_stage5 rIL_ug_w16_7045_stage5 714 22 0 7046538 420509915 = (7046538, 420509915) := by decide +kernel
private theorem ug_w16_7045_stage5 : pluckerUGFast 176 53 53 20 229 22 = (7046538, 420509915) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage5 root_ug_w16_7045_stage5 cm_ug_w16_7045_stage5 rl_ug_w16_7045_stage5
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage5_9]
  exact ug_w16_7045_stage5_10
private def cML_other_w16_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_other_w16_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem cMF_other_w16_7045_stage5 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem root_other_w16_7045_stage5 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem cm_other_w16_7045_stage5 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_other_w16_7045_stage5 := by decide +kernel
private theorem rl_other_w16_7045_stage5 : buildRInf 20 714 200 1 = rIL_other_w16_7045_stage5 := by decide +kernel
private theorem other_w16_7045_stage5_0 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 256 0 0 = (250481, 5719265) := by decide +kernel
private theorem other_w16_7045_stage5_1 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 230 250481 5719265 = (1678381, 42230790) := by decide +kernel
private theorem other_w16_7045_stage5_2 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 204 1678381 42230790 = (3751684, 122165462) := by decide +kernel
private theorem other_w16_7045_stage5_3 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 178 3751684 122165462 = (5345926, 224837317) := by decide +kernel
private theorem other_w16_7045_stage5_4 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 152 5345926 224837317 = (6457504, 325219560) := by decide +kernel
private theorem other_w16_7045_stage5_5 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 126 6457504 325219560 = (7086418, 398213537) := by decide +kernel
private theorem other_w16_7045_stage5_6 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 100 7086418 398213537 = (7261194, 422831004) := by decide +kernel
private theorem other_w16_7045_stage5_7 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 74 7261194 422831004 = (7262695, 423080784) := by decide +kernel
private theorem other_w16_7045_stage5_8 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 48 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem other_w16_7045_stage5_9 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 26 22 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem other_w16_7045_stage5_10 : pluckerChunk 176 53 53 20 229 20 26 cML_other_w16_7045_stage5 rIL_other_w16_7045_stage5 714 22 0 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem other_w16_7045_stage5 : pluckerUGFast 176 53 53 20 229 20 = (7262695, 423080784) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage5 root_other_w16_7045_stage5 cm_other_w16_7045_stage5 rl_other_w16_7045_stage5
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage5_9]
  exact other_w16_7045_stage5_10
theorem w16_7045_stage5 : skewCheck 2601 2750 25000 20 ⟨129,176,53,53,20,22,182⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage5 rank_w16_7045_stage5 other_w16_7045_stage5 ug_w16_7045_stage5 (by decide +kernel)

private theorem stats_w16_7045_stage6 : triStatsFast 160 48 48 19 = (82200, 7529950, 2506590) := by decide +kernel
private theorem rank_w16_7045_stage6_0 : triRankChunk 117 48 48 19 70 91 0 = 362794 := by decide +kernel
private theorem rank_w16_7045_stage6_1 : triRankChunk 117 48 48 19 70 21 362794 = 2630884 := by decide +kernel
private theorem rank_w16_7045_stage6_2 : triRankChunk 117 48 48 19 21 0 2630884 = 2811429 := by decide +kernel
private theorem rank_w16_7045_stage6 : triRankFastB 117 160 48 48 19 = 2811429 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage6_0]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage6_1]
  exact rank_w16_7045_stage6_2
private def cML_ug_w16_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_ug_w16_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem cMF_ug_w16_7045_stage6 : cFastB 48 48 19 208 48 48 = 600 := by decide +kernel
private theorem root_ug_w16_7045_stage6 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_ug_w16_7045_stage6 : buildCMid 48 48 19 208 (nmin (160 + 1) 48) 0 = cML_ug_w16_7045_stage6 := by decide +kernel
private theorem rl_ug_w16_7045_stage6 : buildRInf 17 600 200 1 = rIL_ug_w16_7045_stage6 := by decide +kernel
private theorem ug_w16_7045_stage6_0 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 230 0 0 = (228004, 4522468) := by decide +kernel
private theorem ug_w16_7045_stage6_1 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 204 228004 4522468 = (1490157, 33389807) := by decide +kernel
private theorem ug_w16_7045_stage6_2 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 178 1490157 33389807 = (3007546, 93252915) := by decide +kernel
private theorem ug_w16_7045_stage6_3 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 152 3007546 93252915 = (4119540, 165900087) := by decide +kernel
private theorem ug_w16_7045_stage6_4 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 126 4119540 165900087 = (4825934, 230258147) := by decide +kernel
private theorem ug_w16_7045_stage6_5 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 100 4825934 230258147 = (5128513, 265449023) := by decide +kernel
private theorem ug_w16_7045_stage6_6 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 74 5128513 265449023 = (5153725, 268963206) := by decide +kernel
private theorem ug_w16_7045_stage6_7 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 48 5153725 268963206 = (5153725, 268963206) := by decide +kernel
private theorem ug_w16_7045_stage6_8 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 26 22 5153725 268963206 = (5153725, 268963206) := by decide +kernel
private theorem ug_w16_7045_stage6_9 : pluckerChunk 160 48 48 19 208 17 24 cML_ug_w16_7045_stage6 rIL_ug_w16_7045_stage6 600 22 0 5153725 268963206 = (5153725, 268963206) := by decide +kernel
private theorem ug_w16_7045_stage6 : pluckerUGFast 160 48 48 19 208 17 = (5153725, 268963206) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage6 root_ug_w16_7045_stage6 cm_ug_w16_7045_stage6 rl_ug_w16_7045_stage6
  rw [show 48 + 208 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage6_8]
  exact ug_w16_7045_stage6_9
private def cML_other_w16_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_other_w16_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_other_w16_7045_stage6 : cFastB 48 48 19 208 48 48 = 600 := by decide +kernel
private theorem root_other_w16_7045_stage6 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_other_w16_7045_stage6 : buildCMid 48 48 19 208 (nmin (160 + 1) 48) 0 = cML_other_w16_7045_stage6 := by decide +kernel
private theorem rl_other_w16_7045_stage6 : buildRInf 19 600 200 1 = rIL_other_w16_7045_stage6 := by decide +kernel
private theorem other_w16_7045_stage6_0 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 230 0 0 = (224546, 4903044) := by decide +kernel
private theorem other_w16_7045_stage6_1 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 204 224546 4903044 = (1465179, 35775353) := by decide +kernel
private theorem other_w16_7045_stage6_2 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 178 1465179 35775353 = (2948306, 97550847) := by decide +kernel
private theorem other_w16_7045_stage6_3 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 152 2948306 97550847 = (4025876, 170334727) := by decide +kernel
private theorem other_w16_7045_stage6_4 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 126 4025876 170334727 = (4697846, 233039447) := by decide +kernel
private theorem other_w16_7045_stage6_5 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 100 4697846 233039447 = (4967380, 264959192) := by decide +kernel
private theorem other_w16_7045_stage6_6 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 74 4967380 264959192 = (4983521, 267245996) := by decide +kernel
private theorem other_w16_7045_stage6_7 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 48 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem other_w16_7045_stage6_8 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 26 22 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem other_w16_7045_stage6_9 : pluckerChunk 160 48 48 19 208 19 24 cML_other_w16_7045_stage6 rIL_other_w16_7045_stage6 600 22 0 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem other_w16_7045_stage6 : pluckerUGFast 160 48 48 19 208 19 = (4983521, 267245996) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage6 root_other_w16_7045_stage6 cm_other_w16_7045_stage6 rl_other_w16_7045_stage6
  rw [show 48 + 208 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_0]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_1]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_2]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_3]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_4]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_5]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_6]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_7]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage6_8]
  exact other_w16_7045_stage6_9
theorem w16_7045_stage6 : skewCheck 2601 2750 25000 19 ⟨117,160,48,48,19,17,161⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage6 rank_w16_7045_stage6 other_w16_7045_stage6 ug_w16_7045_stage6 (by decide +kernel)

private theorem stats_w16_7045_stage7 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem rank_w16_7045_stage7_0 : triRankChunk 109 45 45 18 70 80 0 = 352560 := by decide +kernel
private theorem rank_w16_7045_stage7_1 : triRankChunk 109 45 45 18 70 10 352560 = 2138544 := by decide +kernel
private theorem rank_w16_7045_stage7_2 : triRankChunk 109 45 45 18 10 0 2138544 = 2161039 := by decide +kernel
private theorem rank_w16_7045_stage7 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage7_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage7_1]
  exact rank_w16_7045_stage7_2
private def cML_ug_w16_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_ug_w16_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem cMF_ug_w16_7045_stage7 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_ug_w16_7045_stage7 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_ug_w16_7045_stage7 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_ug_w16_7045_stage7 := by decide +kernel
private theorem rl_ug_w16_7045_stage7 : buildRInf 14 532 200 1 = rIL_ug_w16_7045_stage7 := by decide +kernel
private theorem ug_w16_7045_stage7_0 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 213 0 0 = (214172, 3605888) := by decide +kernel
private theorem ug_w16_7045_stage7_1 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 187 214172 3605888 = (1347809, 26742800) := by decide +kernel
private theorem ug_w16_7045_stage7_2 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 161 1347809 26742800 = (2571577, 74046748) := by decide +kernel
private theorem ug_w16_7045_stage7_3 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 135 2571577 74046748 = (3435869, 129778632) := by decide +kernel
private theorem ug_w16_7045_stage7_4 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 109 3435869 129778632 = (3940529, 175250188) := by decide +kernel
private theorem ug_w16_7045_stage7_5 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 83 3940529 175250188 = (4097642, 193228494) := by decide +kernel
private theorem ug_w16_7045_stage7_6 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 57 4097642 193228494 = (4100214, 193583388) := by decide +kernel
private theorem ug_w16_7045_stage7_7 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 31 4100214 193583388 = (4100214, 193583388) := by decide +kernel
private theorem ug_w16_7045_stage7_8 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 26 5 4100214 193583388 = (4100214, 193583388) := by decide +kernel
private theorem ug_w16_7045_stage7_9 : pluckerChunk 149 45 45 18 194 14 23 cML_ug_w16_7045_stage7 rIL_ug_w16_7045_stage7 532 5 0 4100214 193583388 = (4100214, 193583388) := by decide +kernel
private theorem ug_w16_7045_stage7 : pluckerUGFast 149 45 45 18 194 14 = (4100214, 193583388) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage7 root_ug_w16_7045_stage7 cm_ug_w16_7045_stage7 rl_ug_w16_7045_stage7
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage7_8]
  exact ug_w16_7045_stage7_9
private def cML_other_w16_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_other_w16_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_other_w16_7045_stage7 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_other_w16_7045_stage7 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_other_w16_7045_stage7 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_other_w16_7045_stage7 := by decide +kernel
private theorem rl_other_w16_7045_stage7 : buildRInf 18 532 200 1 = rIL_other_w16_7045_stage7 := by decide +kernel
private theorem other_w16_7045_stage7_0 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 213 0 0 = (207256, 4318628) := by decide +kernel
private theorem other_w16_7045_stage7_1 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 187 207256 4318628 = (1298832, 31047040) := by decide +kernel
private theorem other_w16_7045_stage7_2 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 161 1298832 31047040 = (2460017, 81204676) := by decide +kernel
private theorem other_w16_7045_stage7_3 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 135 2460017 81204676 = (3261571, 136540398) := by decide +kernel
private theorem other_w16_7045_stage7_4 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 109 3261571 136540398 = (3703493, 178353395) := by decide +kernel
private theorem other_w16_7045_stage7_5 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 83 3703493 178353395 = (3810127, 190983224) := by decide +kernel
private theorem other_w16_7045_stage7_6 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 57 3810127 190983224 = (3810222, 190996991) := by decide +kernel
private theorem other_w16_7045_stage7_7 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 31 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem other_w16_7045_stage7_8 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 26 5 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem other_w16_7045_stage7_9 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w16_7045_stage7 rIL_other_w16_7045_stage7 532 5 0 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem other_w16_7045_stage7 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage7 root_other_w16_7045_stage7 cm_other_w16_7045_stage7 rl_other_w16_7045_stage7
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage7_8]
  exact other_w16_7045_stage7_9
theorem w16_7045_stage7 : skewCheck 2601 2750 25000 18 ⟨109,149,45,45,18,14,148⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage7 rank_w16_7045_stage7 other_w16_7045_stage7 ug_w16_7045_stage7 (by decide +kernel)

private theorem stats_w16_7045_stage8 : triStatsFast 140 42 42 16 = (55080, 4414509, 1460538) := by decide +kernel
private theorem rank_w16_7045_stage8_0 : triRankChunk 102 42 42 16 70 71 0 = 320149 := by decide +kernel
private theorem rank_w16_7045_stage8_1 : triRankChunk 102 42 42 16 70 1 320149 = 1636478 := by decide +kernel
private theorem rank_w16_7045_stage8_2 : triRankChunk 102 42 42 16 1 0 1636478 = 1636580 := by decide +kernel
private theorem rank_w16_7045_stage8 : triRankFastB 102 140 42 42 16 = 1636580 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage8_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage8_1]
  exact rank_w16_7045_stage8_2
private def cML_ug_w16_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_ug_w16_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441]
private theorem cMF_ug_w16_7045_stage8 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem root_ug_w16_7045_stage8 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem cm_ug_w16_7045_stage8 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_ug_w16_7045_stage8 := by decide +kernel
private theorem rl_ug_w16_7045_stage8 : buildRInf 14 459 200 1 = rIL_ug_w16_7045_stage8 := by decide +kernel
private theorem ug_w16_7045_stage8_0 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 198 0 0 = (198611, 3344249) := by decide +kernel
private theorem ug_w16_7045_stage8_1 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 172 198611 3344249 = (1168978, 24048929) := by decide +kernel
private theorem ug_w16_7045_stage8_2 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 146 1168978 24048929 = (2099634, 62743824) := by decide +kernel
private theorem ug_w16_7045_stage8_3 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 120 2099634 62743824 = (2720007, 104531349) := by decide +kernel
private theorem ug_w16_7045_stage8_4 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 94 2720007 104531349 = (3030112, 133278056) := by decide +kernel
private theorem ug_w16_7045_stage8_5 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 68 3030112 133278056 = (3077973, 138804251) := by decide +kernel
private theorem ug_w16_7045_stage8_6 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 42 3077973 138804251 = (3077973, 138804251) := by decide +kernel
private theorem ug_w16_7045_stage8_7 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 26 16 3077973 138804251 = (3077973, 138804251) := by decide +kernel
private theorem ug_w16_7045_stage8_8 : pluckerChunk 140 42 42 16 182 14 21 cML_ug_w16_7045_stage8 rIL_ug_w16_7045_stage8 459 16 0 3077973 138804251 = (3077973, 138804251) := by decide +kernel
private theorem ug_w16_7045_stage8 : pluckerUGFast 140 42 42 16 182 14 = (3077973, 138804251) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage8 root_ug_w16_7045_stage8 cm_ug_w16_7045_stage8 rl_ug_w16_7045_stage8
  rw [show 42 + 182 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage8_7]
  exact ug_w16_7045_stage8_8
private def cML_other_w16_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_other_w16_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem cMF_other_w16_7045_stage8 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem root_other_w16_7045_stage8 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem cm_other_w16_7045_stage8 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_other_w16_7045_stage8 := by decide +kernel
private theorem rl_other_w16_7045_stage8 : buildRInf 16 459 200 1 = rIL_other_w16_7045_stage8 := by decide +kernel
private theorem other_w16_7045_stage8_0 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 198 0 0 = (195153, 3676413) := by decide +kernel
private theorem other_w16_7045_stage8_1 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 172 195153 3676413 = (1145568, 25918497) := by decide +kernel
private theorem other_w16_7045_stage8_2 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 146 1145568 25918497 = (2049289, 65539832) := by decide +kernel
private theorem other_w16_7045_stage8_3 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 120 2049289 65539832 = (2642726, 106853195) := by decide +kernel
private theorem other_w16_7045_stage8_4 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 94 2642726 106853195 = (2925960, 133731243) := by decide +kernel
private theorem other_w16_7045_stage8_5 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 68 2925960 133731243 = (2960780, 137822348) := by decide +kernel
private theorem other_w16_7045_stage8_6 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 42 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem other_w16_7045_stage8_7 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 26 16 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem other_w16_7045_stage8_8 : pluckerChunk 140 42 42 16 182 16 21 cML_other_w16_7045_stage8 rIL_other_w16_7045_stage8 459 16 0 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem other_w16_7045_stage8 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage8 root_other_w16_7045_stage8 cm_other_w16_7045_stage8 rl_other_w16_7045_stage8
  rw [show 42 + 182 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage8_7]
  exact other_w16_7045_stage8_8
theorem w16_7045_stage8 : skewCheck 2601 2750 25000 16 ⟨102,140,42,42,16,14,161⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage8 rank_w16_7045_stage8 other_w16_7045_stage8 ug_w16_7045_stage8 (by decide +kernel)

private theorem stats_w16_7045_stage9 : triStatsFast 131 39 39 15 = (45000, 3371600, 1109200) := by decide +kernel
private theorem rank_w16_7045_stage9_0 : triRankChunk 96 39 39 15 70 62 0 = 308129 := by decide +kernel
private theorem rank_w16_7045_stage9_1 : triRankChunk 96 39 39 15 62 0 308129 = 1270550 := by decide +kernel
private theorem rank_w16_7045_stage9 : triRankFastB 96 131 39 39 15 = 1270550 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage9_0]
  exact rank_w16_7045_stage9_1
private def cML_ug_w16_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_ug_w16_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem cMF_ug_w16_7045_stage9 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem root_ug_w16_7045_stage9 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_ug_w16_7045_stage9 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_ug_w16_7045_stage9 := by decide +kernel
private theorem rl_ug_w16_7045_stage9 : buildRInf 11 400 200 1 = rIL_ug_w16_7045_stage9 := by decide +kernel
private theorem ug_w16_7045_stage9_0 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 183 0 0 = (188237, 2605112) := by decide +kernel
private theorem ug_w16_7045_stage9_1 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 157 188237 2605112 = (1034379, 18858576) := by decide +kernel
private theorem ug_w16_7045_stage9_2 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 131 1034379 18858576 = (1775587, 49009190) := by decide +kernel
private theorem ug_w16_7045_stage9_3 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 105 1775587 49009190 = (2246395, 80252220) := by decide +kernel
private theorem ug_w16_7045_stage9_4 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 79 2246395 80252220 = (2447428, 98588384) := by decide +kernel
private theorem ug_w16_7045_stage9_5 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 53 2447428 98588384 = (2462472, 100291013) := by decide +kernel
private theorem ug_w16_7045_stage9_6 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 27 2462472 100291013 = (2462472, 100291013) := by decide +kernel
private theorem ug_w16_7045_stage9_7 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 26 1 2462472 100291013 = (2462472, 100291013) := by decide +kernel
private theorem ug_w16_7045_stage9_8 : pluckerChunk 131 39 39 15 170 11 20 cML_ug_w16_7045_stage9 rIL_ug_w16_7045_stage9 400 1 0 2462472 100291013 = (2462472, 100291013) := by decide +kernel
private theorem ug_w16_7045_stage9 : pluckerUGFast 131 39 39 15 170 11 = (2462472, 100291013) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage9 root_ug_w16_7045_stage9 cm_ug_w16_7045_stage9 rl_ug_w16_7045_stage9
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage9_7]
  exact ug_w16_7045_stage9_8
private def cML_other_w16_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_other_w16_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_other_w16_7045_stage9 : cFastB 39 39 15 170 39 39 = 400 := by decide +kernel
private theorem root_other_w16_7045_stage9 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_other_w16_7045_stage9 : buildCMid 39 39 15 170 (nmin (131 + 1) 39) 0 = cML_other_w16_7045_stage9 := by decide +kernel
private theorem rl_other_w16_7045_stage9 : buildRInf 15 400 200 1 = rIL_other_w16_7045_stage9 := by decide +kernel
private theorem other_w16_7045_stage9_0 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 183 0 0 = (181321, 3234860) := by decide +kernel
private theorem other_w16_7045_stage9_1 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 157 181321 3234860 = (989441, 22175234) := by decide +kernel
private theorem other_w16_7045_stage9_2 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 131 989441 22175234 = (1682133, 53592490) := by decide +kernel
private theorem other_w16_7045_stage9_3 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 105 1682133 53592490 = (2104425, 83579330) := by decide +kernel
private theorem other_w16_7045_stage9_4 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 79 2104425 83579330 = (2258718, 98320016) := by decide +kernel
private theorem other_w16_7045_stage9_5 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 53 2258718 98320016 = (2263263, 98856883) := by decide +kernel
private theorem other_w16_7045_stage9_6 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 27 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem other_w16_7045_stage9_7 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 26 1 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem other_w16_7045_stage9_8 : pluckerChunk 131 39 39 15 170 15 20 cML_other_w16_7045_stage9 rIL_other_w16_7045_stage9 400 1 0 2263263 98856883 = (2263263, 98856883) := by decide +kernel
private theorem other_w16_7045_stage9 : pluckerUGFast 131 39 39 15 170 15 = (2263263, 98856883) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage9 root_other_w16_7045_stage9 cm_other_w16_7045_stage9 rl_other_w16_7045_stage9
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage9_7]
  exact other_w16_7045_stage9_8
theorem w16_7045_stage9 : skewCheck 2601 2750 25000 15 ⟨96,131,39,39,15,11,143⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage9 rank_w16_7045_stage9 other_w16_7045_stage9 ug_w16_7045_stage9 (by decide +kernel)

private theorem stats_w16_7045_stage10 : triStatsFast 120 36 36 14 = (35535, 2441105, 809075) := by decide +kernel
private theorem rank_w16_7045_stage10_0 : triRankChunk 88 36 36 14 70 51 0 = 294445 := by decide +kernel
private theorem rank_w16_7045_stage10_1 : triRankChunk 88 36 36 14 51 0 294445 = 920045 := by decide +kernel
private theorem rank_w16_7045_stage10 : triRankFastB 88 120 36 36 14 = 920045 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage10_0]
  exact rank_w16_7045_stage10_1
private def cML_ug_w16_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_ug_w16_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327]
private theorem cMF_ug_w16_7045_stage10 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_ug_w16_7045_stage10 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_ug_w16_7045_stage10 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_ug_w16_7045_stage10 := by decide +kernel
private theorem rl_ug_w16_7045_stage10 : buildRInf 9 345 200 1 = rIL_ug_w16_7045_stage10 := by decide +kernel
private theorem ug_w16_7045_stage10_0 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 26 166 0 0 = (172676, 2044804) := by decide +kernel
private theorem ug_w16_7045_stage10_1 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 26 140 172676 2044804 = (868299, 14728774) := by decide +kernel
private theorem ug_w16_7045_stage10_2 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 26 114 868299 14728774 = (1419616, 37239522) := by decide +kernel
private theorem ug_w16_7045_stage10_3 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 26 88 1419616 37239522 = (1737713, 58333374) := by decide +kernel
private theorem ug_w16_7045_stage10_4 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 26 62 1737713 58333374 = (1830405, 66665634) := by decide +kernel
private theorem ug_w16_7045_stage10_5 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 26 36 1830405 66665634 = (1831091, 66742872) := by decide +kernel
private theorem ug_w16_7045_stage10_6 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 26 10 1831091 66742872 = (1831091, 66742872) := by decide +kernel
private theorem ug_w16_7045_stage10_7 : pluckerChunk 120 36 36 14 156 9 18 cML_ug_w16_7045_stage10 rIL_ug_w16_7045_stage10 345 10 0 1831091 66742872 = (1831091, 66742872) := by decide +kernel
private theorem ug_w16_7045_stage10 : pluckerUGFast 120 36 36 14 156 9 = (1831091, 66742872) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage10 root_ug_w16_7045_stage10 cm_ug_w16_7045_stage10 rl_ug_w16_7045_stage10
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage10_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage10_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage10_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage10_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage10_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage10_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage10_6]
  exact ug_w16_7045_stage10_7
private def cML_other_w16_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_other_w16_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_other_w16_7045_stage10 : cFastB 36 36 14 156 36 36 = 345 := by decide +kernel
private theorem root_other_w16_7045_stage10 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_other_w16_7045_stage10 : buildCMid 36 36 14 156 (nmin (120 + 1) 36) 0 = cML_other_w16_7045_stage10 := by decide +kernel
private theorem rl_other_w16_7045_stage10 : buildRInf 14 345 200 1 = rIL_other_w16_7045_stage10 := by decide +kernel
private theorem other_w16_7045_stage10_0 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 26 166 0 0 = (164031, 2762829) := by decide +kernel
private theorem other_w16_7045_stage10_1 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 26 140 164031 2762829 = (815178, 18162553) := by decide +kernel
private theorem other_w16_7045_stage10_2 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 26 114 815178 18162553 = (1312883, 41461933) := by decide +kernel
private theorem other_w16_7045_stage10_3 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 26 88 1312883 41461933 = (1577368, 60556592) := by decide +kernel
private theorem other_w16_7045_stage10_4 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 26 62 1577368 60556592 = (1629023, 65452399) := by decide +kernel
private theorem other_w16_7045_stage10_5 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 26 36 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w16_7045_stage10_6 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 26 10 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w16_7045_stage10_7 : pluckerChunk 120 36 36 14 156 14 18 cML_other_w16_7045_stage10 rIL_other_w16_7045_stage10 345 10 0 1629023 65452399 = (1629023, 65452399) := by decide +kernel
private theorem other_w16_7045_stage10 : pluckerUGFast 120 36 36 14 156 14 = (1629023, 65452399) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage10 root_other_w16_7045_stage10 cm_other_w16_7045_stage10 rl_other_w16_7045_stage10
  rw [show 36 + 156 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage10_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage10_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage10_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage10_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage10_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage10_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage10_6]
  exact other_w16_7045_stage10_7
theorem w16_7045_stage10 : skewCheck 2601 2750 25000 14 ⟨88,120,36,36,14,9,138⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage10 rank_w16_7045_stage10 other_w16_7045_stage10 ug_w16_7045_stage10 (by decide +kernel)

private theorem stats_w16_7045_stage11 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w16_7045_stage11_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem rank_w16_7045_stage11_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
private theorem rank_w16_7045_stage11 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage11_0]
  exact rank_w16_7045_stage11_1
private def cML_ug_w16_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_ug_w16_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem cMF_ug_w16_7045_stage11 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_ug_w16_7045_stage11 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_ug_w16_7045_stage11 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_ug_w16_7045_stage11 := by decide +kernel
private theorem rl_ug_w16_7045_stage11 : buildRInf 7 336 200 1 = rIL_ug_w16_7045_stage11 := by decide +kernel
private theorem ug_w16_7045_stage11_0 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 26 160 0 0 = (169218, 1665516) := by decide +kernel
private theorem ug_w16_7045_stage11_1 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 26 134 169218 1665516 = (841120, 12555192) := by decide +kernel
private theorem ug_w16_7045_stage11_2 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 26 108 841120 12555192 = (1365644, 32828900) := by decide +kernel
private theorem ug_w16_7045_stage11_3 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 26 82 1365644 32828900 = (1663032, 51872288) := by decide +kernel
private theorem ug_w16_7045_stage11_4 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 26 56 1663032 51872288 = (1744074, 58941846) := by decide +kernel
private theorem ug_w16_7045_stage11_5 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 26 30 1744074 58941846 = (1744470, 58985303) := by decide +kernel
private theorem ug_w16_7045_stage11_6 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 26 4 1744470 58985303 = (1744470, 58985303) := by decide +kernel
private theorem ug_w16_7045_stage11_7 : pluckerChunk 116 35 35 15 151 7 18 cML_ug_w16_7045_stage11 rIL_ug_w16_7045_stage11 336 4 0 1744470 58985303 = (1744470, 58985303) := by decide +kernel
private theorem ug_w16_7045_stage11 : pluckerUGFast 116 35 35 15 151 7 = (1744470, 58985303) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage11 root_ug_w16_7045_stage11 cm_ug_w16_7045_stage11 rl_ug_w16_7045_stage11
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage11_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage11_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage11_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage11_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage11_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage11_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage11_6]
  exact ug_w16_7045_stage11_7
private def cML_other_w16_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_other_w16_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w16_7045_stage11 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_other_w16_7045_stage11 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_other_w16_7045_stage11 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_other_w16_7045_stage11 := by decide +kernel
private theorem rl_other_w16_7045_stage11 : buildRInf 15 336 200 1 = rIL_other_w16_7045_stage11 := by decide +kernel
private theorem other_w16_7045_stage11_0 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 26 160 0 0 = (155386, 2772860) := by decide +kernel
private theorem other_w16_7045_stage11_1 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 26 134 155386 2772860 = (755992, 17790913) := by decide +kernel
private theorem other_w16_7045_stage11_2 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 26 108 755992 17790913 = (1194586, 39057561) := by decide +kernel
private theorem other_w16_7045_stage11_3 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 26 82 1194586 39057561 = (1406049, 54625843) := by decide +kernel
private theorem other_w16_7045_stage11_4 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 26 56 1406049 54625843 = (1431502, 57053578) := by decide +kernel
private theorem other_w16_7045_stage11_5 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 26 30 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w16_7045_stage11_6 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 26 4 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w16_7045_stage11_7 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w16_7045_stage11 rIL_other_w16_7045_stage11 336 4 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w16_7045_stage11 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage11 root_other_w16_7045_stage11 cm_other_w16_7045_stage11 rl_other_w16_7045_stage11
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage11_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage11_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage11_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage11_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage11_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage11_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage11_6]
  exact other_w16_7045_stage11_7
theorem w16_7045_stage11 : skewCheck 2601 2750 25000 15 ⟨85,116,35,35,15,7,124⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage11 rank_w16_7045_stage11 other_w16_7045_stage11 ug_w16_7045_stage11 (by decide +kernel)

private theorem stats_w16_7045_stage12 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w16_7045_stage12_0 : triRankChunk 82 34 34 15 70 43 0 = 292630 := by decide +kernel
private theorem rank_w16_7045_stage12_1 : triRankChunk 82 34 34 15 43 0 292630 = 738150 := by decide +kernel
private theorem rank_w16_7045_stage12 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage12_0]
  exact rank_w16_7045_stage12_1
private def cML_ug_w16_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_ug_w16_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316]
private theorem cMF_ug_w16_7045_stage12 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_ug_w16_7045_stage12 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_ug_w16_7045_stage12 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_ug_w16_7045_stage12 := by decide +kernel
private theorem rl_ug_w16_7045_stage12 : buildRInf 7 320 200 1 = rIL_ug_w16_7045_stage12 := by decide +kernel
private theorem ug_w16_7045_stage12_0 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w16_7045_stage12 rIL_ug_w16_7045_stage12 320 26 154 0 0 = (162302, 1597644) := by decide +kernel
private theorem ug_w16_7045_stage12_1 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w16_7045_stage12 rIL_ug_w16_7045_stage12 320 26 128 162302 1597644 = (779493, 11868698) := by decide +kernel
private theorem ug_w16_7045_stage12_2 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w16_7045_stage12 rIL_ug_w16_7045_stage12 320 26 102 779493 11868698 = (1241825, 30154810) := by decide +kernel
private theorem ug_w16_7045_stage12_3 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w16_7045_stage12 rIL_ug_w16_7045_stage12 320 26 76 1241825 30154810 = (1487837, 46091146) := by decide +kernel
private theorem ug_w16_7045_stage12_4 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w16_7045_stage12 rIL_ug_w16_7045_stage12 320 26 50 1487837 46091146 = (1538067, 50465549) := by decide +kernel
private theorem ug_w16_7045_stage12_5 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w16_7045_stage12 rIL_ug_w16_7045_stage12 320 26 24 1538067 50465549 = (1538067, 50465549) := by decide +kernel
private theorem ug_w16_7045_stage12_6 : pluckerChunk 112 34 34 15 146 7 17 cML_ug_w16_7045_stage12 rIL_ug_w16_7045_stage12 320 24 0 1538067 50465549 = (1538067, 50465549) := by decide +kernel
private theorem ug_w16_7045_stage12 : pluckerUGFast 112 34 34 15 146 7 = (1538067, 50465549) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage12 root_ug_w16_7045_stage12 cm_ug_w16_7045_stage12 rl_ug_w16_7045_stage12
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage12_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage12_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage12_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage12_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage12_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage12_5]
  exact ug_w16_7045_stage12_6
private def cML_other_w16_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_other_w16_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w16_7045_stage12 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_other_w16_7045_stage12 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_other_w16_7045_stage12 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_other_w16_7045_stage12 := by decide +kernel
private theorem rl_other_w16_7045_stage12 : buildRInf 15 320 200 1 = rIL_other_w16_7045_stage12 := by decide +kernel
private theorem other_w16_7045_stage12_0 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w16_7045_stage12 rIL_other_w16_7045_stage12 320 26 154 0 0 = (148470, 2649660) := by decide +kernel
private theorem other_w16_7045_stage12_1 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w16_7045_stage12 rIL_other_w16_7045_stage12 320 26 128 148470 2649660 = (696600, 16601437) := by decide +kernel
private theorem other_w16_7045_stage12_2 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w16_7045_stage12 rIL_other_w16_7045_stage12 320 26 102 696600 16601437 = (1077994, 35386775) := by decide +kernel
private theorem other_w16_7045_stage12_3 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w16_7045_stage12 rIL_other_w16_7045_stage12 320 26 76 1077994 35386775 = (1243218, 47625568) := by decide +kernel
private theorem other_w16_7045_stage12_4 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w16_7045_stage12 rIL_other_w16_7045_stage12 320 26 50 1243218 47625568 = (1254474, 48700820) := by decide +kernel
private theorem other_w16_7045_stage12_5 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w16_7045_stage12 rIL_other_w16_7045_stage12 320 26 24 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w16_7045_stage12_6 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w16_7045_stage12 rIL_other_w16_7045_stage12 320 24 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w16_7045_stage12 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage12 root_other_w16_7045_stage12 cm_other_w16_7045_stage12 rl_other_w16_7045_stage12
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage12_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage12_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage12_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage12_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage12_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage12_5]
  exact other_w16_7045_stage12_6
theorem w16_7045_stage12 : skewCheck 2601 2750 25000 15 ⟨82,112,34,34,15,7,134⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage12 rank_w16_7045_stage12 other_w16_7045_stage12 ug_w16_7045_stage12 (by decide +kernel)

private theorem stats_w16_7045_stage13 : triStatsFast 108 33 33 14 = (27750, 1719650, 584750) := by decide +kernel
private theorem rank_w16_7045_stage13_0 : triRankChunk 79 33 33 14 70 39 0 = 284140 := by decide +kernel
private theorem rank_w16_7045_stage13_1 : triRankChunk 79 33 33 14 39 0 284140 = 641240 := by decide +kernel
private theorem rank_w16_7045_stage13 : triRankFastB 79 108 33 33 14 = 641240 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage13_0]
  exact rank_w16_7045_stage13_1
private def cML_ug_w16_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_ug_w16_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298]
private theorem cMF_ug_w16_7045_stage13 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_ug_w16_7045_stage13 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_ug_w16_7045_stage13 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_ug_w16_7045_stage13 := by decide +kernel
private theorem rl_ug_w16_7045_stage13 : buildRInf 6 300 200 1 = rIL_ug_w16_7045_stage13 := by decide +kernel
private theorem ug_w16_7045_stage13_0 : pluckerChunk 108 33 33 14 141 6 17 cML_ug_w16_7045_stage13 rIL_ug_w16_7045_stage13 300 26 148 0 0 = (157115, 1389625) := by decide +kernel
private theorem ug_w16_7045_stage13_1 : pluckerChunk 108 33 33 14 141 6 17 cML_ug_w16_7045_stage13 rIL_ug_w16_7045_stage13 300 26 122 157115 1389625 = (722872, 10424976) := by decide +kernel
private theorem ug_w16_7045_stage13_2 : pluckerChunk 108 33 33 14 141 6 17 cML_ug_w16_7045_stage13 rIL_ug_w16_7045_stage13 300 26 96 722872 10424976 = (1132190, 26413936) := by decide +kernel
private theorem ug_w16_7045_stage13_3 : pluckerChunk 108 33 33 14 141 6 17 cML_ug_w16_7045_stage13 rIL_ug_w16_7045_stage13 300 26 70 1132190 26413936 = (1338709, 39655705) := by decide +kernel
private theorem ug_w16_7045_stage13_4 : pluckerChunk 108 33 33 14 141 6 17 cML_ug_w16_7045_stage13 rIL_ug_w16_7045_stage13 300 26 44 1338709 39655705 = (1371916, 42505206) := by decide +kernel
private theorem ug_w16_7045_stage13_5 : pluckerChunk 108 33 33 14 141 6 17 cML_ug_w16_7045_stage13 rIL_ug_w16_7045_stage13 300 26 18 1371916 42505206 = (1371916, 42505206) := by decide +kernel
private theorem ug_w16_7045_stage13_6 : pluckerChunk 108 33 33 14 141 6 17 cML_ug_w16_7045_stage13 rIL_ug_w16_7045_stage13 300 18 0 1371916 42505206 = (1371916, 42505206) := by decide +kernel
private theorem ug_w16_7045_stage13 : pluckerUGFast 108 33 33 14 141 6 = (1371916, 42505206) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage13 root_ug_w16_7045_stage13 cm_ug_w16_7045_stage13 rl_ug_w16_7045_stage13
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage13_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage13_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage13_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage13_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage13_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage13_5]
  exact ug_w16_7045_stage13_6
private def cML_other_w16_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_other_w16_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285]
private theorem cMF_other_w16_7045_stage13 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem root_other_w16_7045_stage13 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_other_w16_7045_stage13 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_other_w16_7045_stage13 := by decide +kernel
private theorem rl_other_w16_7045_stage13 : buildRInf 14 300 200 1 = rIL_other_w16_7045_stage13 := by decide +kernel
private theorem other_w16_7045_stage13_0 : pluckerChunk 108 33 33 14 141 14 17 cML_other_w16_7045_stage13 rIL_other_w16_7045_stage13 300 26 148 0 0 = (143283, 2413977) := by decide +kernel
private theorem other_w16_7045_stage13_1 : pluckerChunk 108 33 33 14 141 14 17 cML_other_w16_7045_stage13 rIL_other_w16_7045_stage13 300 26 122 143283 2413977 = (641750, 14856630) := by decide +kernel
private theorem other_w16_7045_stage13_2 : pluckerChunk 108 33 33 14 141 14 17 cML_other_w16_7045_stage13 rIL_other_w16_7045_stage13 300 26 96 641750 14856630 = (972730, 31098570) := by decide +kernel
private theorem other_w16_7045_stage13_3 : pluckerChunk 108 33 33 14 141 14 17 cML_other_w16_7045_stage13 rIL_other_w16_7045_stage13 300 26 70 972730 31098570 = (1101535, 40570666) := by decide +kernel
private theorem other_w16_7045_stage13_4 : pluckerChunk 108 33 33 14 141 14 17 cML_other_w16_7045_stage13 rIL_other_w16_7045_stage13 300 26 44 1101535 40570666 = (1106175, 41011980) := by decide +kernel
private theorem other_w16_7045_stage13_5 : pluckerChunk 108 33 33 14 141 14 17 cML_other_w16_7045_stage13 rIL_other_w16_7045_stage13 300 26 18 1106175 41011980 = (1106175, 41011980) := by decide +kernel
private theorem other_w16_7045_stage13_6 : pluckerChunk 108 33 33 14 141 14 17 cML_other_w16_7045_stage13 rIL_other_w16_7045_stage13 300 18 0 1106175 41011980 = (1106175, 41011980) := by decide +kernel
private theorem other_w16_7045_stage13 : pluckerUGFast 108 33 33 14 141 14 = (1106175, 41011980) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage13 root_other_w16_7045_stage13 cm_other_w16_7045_stage13 rl_other_w16_7045_stage13
  rw [show 33 + 141 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage13_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage13_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage13_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage13_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage13_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage13_5]
  exact other_w16_7045_stage13_6
theorem w16_7045_stage13 : skewCheck 2601 2750 25000 14 ⟨79,108,33,33,14,6,123⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage13 rank_w16_7045_stage13 other_w16_7045_stage13 ug_w16_7045_stage13 (by decide +kernel)

private theorem stats_w16_7045_stage14 : triStatsFast 105 31 31 13 = (24073, 1444247, 476126) := by decide +kernel
private theorem rank_w16_7045_stage14_0 : triRankChunk 77 31 31 13 70 36 0 = 259087 := by decide +kernel
private theorem rank_w16_7045_stage14_1 : triRankChunk 77 31 31 13 36 0 259087 = 547431 := by decide +kernel
private theorem rank_w16_7045_stage14 : triRankFastB 77 105 31 31 13 = 547431 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage14_0]
  exact rank_w16_7045_stage14_1
private def cML_ug_w16_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_ug_w16_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261]
private theorem cMF_ug_w16_7045_stage14 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem root_ug_w16_7045_stage14 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_ug_w16_7045_stage14 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_ug_w16_7045_stage14 := by decide +kernel
private theorem rl_ug_w16_7045_stage14 : buildRInf 6 266 200 1 = rIL_ug_w16_7045_stage14 := by decide +kernel
private theorem ug_w16_7045_stage14_0 : pluckerChunk 105 31 31 13 136 6 16 cML_ug_w16_7045_stage14 rIL_ug_w16_7045_stage14 266 26 141 0 0 = (151928, 1343908) := by decide +kernel
private theorem ug_w16_7045_stage14_1 : pluckerChunk 105 31 31 13 136 6 16 cML_ug_w16_7045_stage14 rIL_ug_w16_7045_stage14 266 26 115 151928 1343908 = (642907, 9738709) := by decide +kernel
private theorem ug_w16_7045_stage14_2 : pluckerChunk 105 31 31 13 136 6 16 cML_ug_w16_7045_stage14 rIL_ug_w16_7045_stage14 266 26 89 642907 9738709 = (977397, 23484480) := by decide +kernel
private theorem ug_w16_7045_stage14_3 : pluckerChunk 105 31 31 13 136 6 16 cML_ug_w16_7045_stage14 rIL_ug_w16_7045_stage14 266 26 63 977397 23484480 = (1132110, 33678200) := by decide +kernel
private theorem ug_w16_7045_stage14_4 : pluckerChunk 105 31 31 13 136 6 16 cML_ug_w16_7045_stage14 rIL_ug_w16_7045_stage14 266 26 37 1132110 33678200 = (1148247, 35080166) := by decide +kernel
private theorem ug_w16_7045_stage14_5 : pluckerChunk 105 31 31 13 136 6 16 cML_ug_w16_7045_stage14 rIL_ug_w16_7045_stage14 266 26 11 1148247 35080166 = (1148247, 35080166) := by decide +kernel
private theorem ug_w16_7045_stage14_6 : pluckerChunk 105 31 31 13 136 6 16 cML_ug_w16_7045_stage14 rIL_ug_w16_7045_stage14 266 11 0 1148247 35080166 = (1148247, 35080166) := by decide +kernel
private theorem ug_w16_7045_stage14 : pluckerUGFast 105 31 31 13 136 6 = (1148247, 35080166) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage14 root_ug_w16_7045_stage14 cm_ug_w16_7045_stage14 rl_ug_w16_7045_stage14
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage14_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage14_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage14_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage14_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage14_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage14_5]
  exact ug_w16_7045_stage14_6
private def cML_other_w16_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_other_w16_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256]
private theorem cMF_other_w16_7045_stage14 : cFastB 31 31 13 136 31 31 = 266 := by decide +kernel
private theorem root_other_w16_7045_stage14 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_other_w16_7045_stage14 : buildCMid 31 31 13 136 (nmin (105 + 1) 31) 0 = cML_other_w16_7045_stage14 := by decide +kernel
private theorem rl_other_w16_7045_stage14 : buildRInf 13 266 200 1 = rIL_other_w16_7045_stage14 := by decide +kernel
private theorem other_w16_7045_stage14_0 : pluckerChunk 105 31 31 13 136 13 16 cML_other_w16_7045_stage14 rIL_other_w16_7045_stage14 266 26 141 0 0 = (139825, 2216010) := by decide +kernel
private theorem other_w16_7045_stage14_1 : pluckerChunk 105 31 31 13 136 13 16 cML_other_w16_7045_stage14 rIL_other_w16_7045_stage14 266 26 115 139825 2216010 = (576643, 13159917) := by decide +kernel
private theorem other_w16_7045_stage14_2 : pluckerChunk 105 31 31 13 136 13 16 cML_other_w16_7045_stage14 rIL_other_w16_7045_stage14 266 26 89 576643 13159917 = (850917, 26802078) := by decide +kernel
private theorem other_w16_7045_stage14_3 : pluckerChunk 105 31 31 13 136 13 16 cML_other_w16_7045_stage14 rIL_other_w16_7045_stage14 266 26 63 850917 26802078 = (946671, 33865672) := by decide +kernel
private theorem other_w16_7045_stage14_4 : pluckerChunk 105 31 31 13 136 13 16 cML_other_w16_7045_stage14 rIL_other_w16_7045_stage14 266 26 37 946671 33865672 = (948193, 34011199) := by decide +kernel
private theorem other_w16_7045_stage14_5 : pluckerChunk 105 31 31 13 136 13 16 cML_other_w16_7045_stage14 rIL_other_w16_7045_stage14 266 26 11 948193 34011199 = (948193, 34011199) := by decide +kernel
private theorem other_w16_7045_stage14_6 : pluckerChunk 105 31 31 13 136 13 16 cML_other_w16_7045_stage14 rIL_other_w16_7045_stage14 266 11 0 948193 34011199 = (948193, 34011199) := by decide +kernel
private theorem other_w16_7045_stage14 : pluckerUGFast 105 31 31 13 136 13 = (948193, 34011199) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage14 root_other_w16_7045_stage14 cm_other_w16_7045_stage14 rl_other_w16_7045_stage14
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage14_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage14_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage14_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage14_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage14_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage14_5]
  exact other_w16_7045_stage14_6
theorem w16_7045_stage14 : skewCheck 2601 2750 25000 13 ⟨77,105,31,31,13,6,132⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage14 rank_w16_7045_stage14 other_w16_7045_stage14 ug_w16_7045_stage14 (by decide +kernel)

private theorem stats_w16_7045_stage15 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w16_7045_stage15_0 : triRankChunk 77 32 32 14 70 36 0 = 279555 := by decide +kernel
private theorem rank_w16_7045_stage15_1 : triRankChunk 77 32 32 14 36 0 279555 = 580040 := by decide +kernel
private theorem rank_w16_7045_stage15 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage15_0]
  exact rank_w16_7045_stage15_1
private def cML_ug_w16_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_ug_w16_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279]
private theorem cMF_ug_w16_7045_stage15 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_ug_w16_7045_stage15 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_ug_w16_7045_stage15 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_ug_w16_7045_stage15 := by decide +kernel
private theorem rl_ug_w16_7045_stage15 : buildRInf 6 285 200 1 = rIL_ug_w16_7045_stage15 := by decide +kernel
private theorem ug_w16_7045_stage15_0 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w16_7045_stage15 rIL_ug_w16_7045_stage15 285 26 143 0 0 = (151928, 1343908) := by decide +kernel
private theorem ug_w16_7045_stage15_1 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w16_7045_stage15 rIL_ug_w16_7045_stage15 285 26 117 151928 1343908 = (673477, 9924801) := by decide +kernel
private theorem ug_w16_7045_stage15_2 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w16_7045_stage15 rIL_ug_w16_7045_stage15 285 26 91 673477 9924801 = (1036528, 24435544) := by decide +kernel
private theorem ug_w16_7045_stage15_3 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w16_7045_stage15 rIL_ug_w16_7045_stage15 285 26 65 1036528 24435544 = (1206958, 35479373) := by decide +kernel
private theorem ug_w16_7045_stage15_4 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w16_7045_stage15 rIL_ug_w16_7045_stage15 285 26 39 1206958 35479373 = (1226458, 37154749) := by decide +kernel
private theorem ug_w16_7045_stage15_5 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w16_7045_stage15 rIL_ug_w16_7045_stage15 285 26 13 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w16_7045_stage15_6 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w16_7045_stage15 rIL_ug_w16_7045_stage15 285 13 0 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w16_7045_stage15 : pluckerUGFast 105 32 32 14 137 6 = (1226458, 37154749) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage15 root_ug_w16_7045_stage15 cm_ug_w16_7045_stage15 rl_ug_w16_7045_stage15
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage15_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage15_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage15_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage15_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage15_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage15_5]
  exact ug_w16_7045_stage15_6
private def cML_other_w16_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_other_w16_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_other_w16_7045_stage15 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_other_w16_7045_stage15 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_other_w16_7045_stage15 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_other_w16_7045_stage15 := by decide +kernel
private theorem rl_other_w16_7045_stage15 : buildRInf 14 285 200 1 = rIL_other_w16_7045_stage15 := by decide +kernel
private theorem other_w16_7045_stage15_0 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w16_7045_stage15 rIL_other_w16_7045_stage15 285 26 143 0 0 = (138096, 2326764) := by decide +kernel
private theorem other_w16_7045_stage15_1 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w16_7045_stage15 rIL_other_w16_7045_stage15 285 26 117 138096 2326764 = (594782, 13954105) := by decide +kernel
private theorem other_w16_7045_stage15_2 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w16_7045_stage15 rIL_other_w16_7045_stage15 285 26 91 594782 13954105 = (884227, 28378970) := by decide +kernel
private theorem other_w16_7045_stage15_3 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w16_7045_stage15 rIL_other_w16_7045_stage15 285 26 65 884227 28378970 = (982797, 35654841) := by decide +kernel
private theorem other_w16_7045_stage15_4 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w16_7045_stage15 rIL_other_w16_7045_stage15 285 26 39 982797 35654841 = (984117, 35781496) := by decide +kernel
private theorem other_w16_7045_stage15_5 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w16_7045_stage15 rIL_other_w16_7045_stage15 285 26 13 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w16_7045_stage15_6 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w16_7045_stage15 rIL_other_w16_7045_stage15 285 13 0 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w16_7045_stage15 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage15 root_other_w16_7045_stage15 cm_other_w16_7045_stage15 rl_other_w16_7045_stage15
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage15_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage15_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage15_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage15_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage15_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage15_5]
  exact other_w16_7045_stage15_6
theorem w16_7045_stage15 : skewCheck 2601 2750 25000 14 ⟨77,105,32,32,14,6,133⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage15 rank_w16_7045_stage15 other_w16_7045_stage15 ug_w16_7045_stage15 (by decide +kernel)

private theorem stats_w16_7045_stage16 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem rank_w16_7045_stage16_0 : triRankChunk 76 31 31 14 70 35 0 = 262961 := by decide +kernel
private theorem rank_w16_7045_stage16_1 : triRankChunk 76 31 31 14 35 0 262961 = 538946 := by decide +kernel
private theorem rank_w16_7045_stage16 : triRankFastB 76 104 31 31 14 = 538946 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage16_0]
  exact rank_w16_7045_stage16_1
private def cML_ug_w16_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_ug_w16_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261]
private theorem cMF_ug_w16_7045_stage16 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_ug_w16_7045_stage16 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_ug_w16_7045_stage16 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_ug_w16_7045_stage16 := by decide +kernel
private theorem rl_ug_w16_7045_stage16 : buildRInf 5 270 200 1 = rIL_ug_w16_7045_stage16 := by decide +kernel
private theorem ug_w16_7045_stage16_0 : pluckerChunk 104 31 31 14 135 5 16 cML_ug_w16_7045_stage16 rIL_ug_w16_7045_stage16 270 26 140 0 0 = (151928, 1191980) := by decide +kernel
private theorem ug_w16_7045_stage16_1 : pluckerChunk 104 31 31 14 135 5 16 cML_ug_w16_7045_stage16 rIL_ug_w16_7045_stage16 270 26 114 151928 1191980 = (652386, 9047187) := by decide +kernel
private theorem ug_w16_7045_stage16_2 : pluckerChunk 104 31 31 14 135 5 16 cML_ug_w16_7045_stage16 rIL_ug_w16_7045_stage16 270 26 88 652386 9047187 = (997068, 22601130) := by decide +kernel
private theorem ug_w16_7045_stage16_3 : pluckerChunk 104 31 31 14 135 5 16 cML_ug_w16_7045_stage16 rIL_ug_w16_7045_stage16 270 26 62 997068 22601130 = (1159269, 33000502) := by decide +kernel
private theorem ug_w16_7045_stage16_4 : pluckerChunk 104 31 31 14 135 5 16 cML_ug_w16_7045_stage16 rIL_ug_w16_7045_stage16 270 26 36 1159269 33000502 = (1178199, 34611192) := by decide +kernel
private theorem ug_w16_7045_stage16_5 : pluckerChunk 104 31 31 14 135 5 16 cML_ug_w16_7045_stage16 rIL_ug_w16_7045_stage16 270 26 10 1178199 34611192 = (1178199, 34611192) := by decide +kernel
private theorem ug_w16_7045_stage16_6 : pluckerChunk 104 31 31 14 135 5 16 cML_ug_w16_7045_stage16 rIL_ug_w16_7045_stage16 270 10 0 1178199 34611192 = (1178199, 34611192) := by decide +kernel
private theorem ug_w16_7045_stage16 : pluckerUGFast 104 31 31 14 135 5 = (1178199, 34611192) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage16 root_ug_w16_7045_stage16 cm_ug_w16_7045_stage16 rl_ug_w16_7045_stage16
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage16_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage16_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage16_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage16_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage16_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage16_5]
  exact ug_w16_7045_stage16_6
private def cML_other_w16_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_other_w16_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_other_w16_7045_stage16 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_other_w16_7045_stage16 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_other_w16_7045_stage16 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_other_w16_7045_stage16 := by decide +kernel
private theorem rl_other_w16_7045_stage16 : buildRInf 14 270 200 1 = rIL_other_w16_7045_stage16 := by decide +kernel
private theorem other_w16_7045_stage16_0 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w16_7045_stage16 rIL_other_w16_7045_stage16 270 26 140 0 0 = (136367, 2297693) := by decide +kernel
private theorem other_w16_7045_stage16_1 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w16_7045_stage16 rIL_other_w16_7045_stage16 270 26 114 136367 2297693 = (565693, 13458032) := by decide +kernel
private theorem other_w16_7045_stage16_2 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w16_7045_stage16 rIL_other_w16_7045_stage16 270 26 88 565693 13458032 = (830373, 26858757) := by decide +kernel
private theorem other_w16_7045_stage16_3 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w16_7045_stage16 rIL_other_w16_7045_stage16 270 26 62 830373 26858757 = (914934, 33144146) := by decide +kernel
private theorem other_w16_7045_stage16_4 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w16_7045_stage16 rIL_other_w16_7045_stage16 270 26 36 914934 33144146 = (915538, 33202635) := by decide +kernel
private theorem other_w16_7045_stage16_5 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w16_7045_stage16 rIL_other_w16_7045_stage16 270 26 10 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem other_w16_7045_stage16_6 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w16_7045_stage16 rIL_other_w16_7045_stage16 270 10 0 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem other_w16_7045_stage16 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage16 root_other_w16_7045_stage16 cm_other_w16_7045_stage16 rl_other_w16_7045_stage16
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage16_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage16_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage16_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage16_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage16_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage16_5]
  exact other_w16_7045_stage16_6
theorem w16_7045_stage16 : skewCheck 2601 2750 25000 14 ⟨76,104,31,31,14,5,124⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage16 rank_w16_7045_stage16 other_w16_7045_stage16 ug_w16_7045_stage16 (by decide +kernel)

private theorem stats_w16_7045_stage17 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem rank_w16_7045_stage17_0 : triRankChunk 72 29 29 12 70 30 0 = 234636 := by decide +kernel
private theorem rank_w16_7045_stage17_1 : triRankChunk 72 29 29 12 30 0 234636 = 421680 := by decide +kernel
private theorem rank_w16_7045_stage17 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage17_0]
  exact rank_w16_7045_stage17_1
private def cML_ug_w16_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_ug_w16_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w16_7045_stage17 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_ug_w16_7045_stage17 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_ug_w16_7045_stage17 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_ug_w16_7045_stage17 := by decide +kernel
private theorem rl_ug_w16_7045_stage17 : buildRInf 5 234 200 1 = rIL_ug_w16_7045_stage17 := by decide +kernel
private theorem ug_w16_7045_stage17_0 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w16_7045_stage17 rIL_ug_w16_7045_stage17 234 26 131 0 0 = (143283, 1124430) := by decide +kernel
private theorem ug_w16_7045_stage17_1 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w16_7045_stage17 rIL_ug_w16_7045_stage17 234 26 105 143283 1124430 = (551662, 8092637) := by decide +kernel
private theorem ug_w16_7045_stage17_2 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w16_7045_stage17 rIL_ug_w16_7045_stage17 234 26 79 551662 8092637 = (812130, 18895364) := by decide +kernel
private theorem ug_w16_7045_stage17_3 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w16_7045_stage17 rIL_ug_w16_7045_stage17 234 26 53 812130 18895364 = (915024, 25652929) := by decide +kernel
private theorem ug_w16_7045_stage17_4 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w16_7045_stage17 rIL_ug_w16_7045_stage17 234 26 27 915024 25652929 = (919851, 26068585) := by decide +kernel
private theorem ug_w16_7045_stage17_5 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w16_7045_stage17 rIL_ug_w16_7045_stage17 234 26 1 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem ug_w16_7045_stage17_6 : pluckerChunk 99 29 29 12 128 5 15 cML_ug_w16_7045_stage17 rIL_ug_w16_7045_stage17 234 1 0 919851 26068585 = (919851, 26068585) := by decide +kernel
private theorem ug_w16_7045_stage17 : pluckerUGFast 99 29 29 12 128 5 = (919851, 26068585) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage17 root_ug_w16_7045_stage17 cm_ug_w16_7045_stage17 rl_ug_w16_7045_stage17
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage17_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage17_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage17_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage17_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage17_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage17_5]
  exact ug_w16_7045_stage17_6
private def cML_other_w16_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_other_w16_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_other_w16_7045_stage17 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem root_other_w16_7045_stage17 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_other_w16_7045_stage17 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_other_w16_7045_stage17 := by decide +kernel
private theorem rl_other_w16_7045_stage17 : buildRInf 12 234 200 1 = rIL_other_w16_7045_stage17 := by decide +kernel
private theorem other_w16_7045_stage17_0 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w16_7045_stage17 rIL_other_w16_7045_stage17 234 26 131 0 0 = (131180, 1948120) := by decide +kernel
private theorem other_w16_7045_stage17_1 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w16_7045_stage17 rIL_other_w16_7045_stage17 234 26 105 131180 1948120 = (489457, 10996471) := by decide +kernel
private theorem other_w16_7045_stage17_2 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w16_7045_stage17 rIL_other_w16_7045_stage17 234 26 79 489457 10996471 = (695585, 21362138) := by decide +kernel
private theorem other_w16_7045_stage17_3 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w16_7045_stage17 rIL_other_w16_7045_stage17 234 26 53 695585 21362138 = (748734, 25247923) := by decide +kernel
private theorem other_w16_7045_stage17_4 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w16_7045_stage17 rIL_other_w16_7045_stage17 234 26 27 748734 25247923 = (748740, 25248510) := by decide +kernel
private theorem other_w16_7045_stage17_5 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w16_7045_stage17 rIL_other_w16_7045_stage17 234 26 1 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem other_w16_7045_stage17_6 : pluckerChunk 99 29 29 12 128 12 15 cML_other_w16_7045_stage17 rIL_other_w16_7045_stage17 234 1 0 748740 25248510 = (748740, 25248510) := by decide +kernel
private theorem other_w16_7045_stage17 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage17 root_other_w16_7045_stage17 cm_other_w16_7045_stage17 rl_other_w16_7045_stage17
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage17_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage17_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage17_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage17_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage17_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage17_5]
  exact other_w16_7045_stage17_6
theorem w16_7045_stage17 : skewCheck 2601 2750 25000 12 ⟨72,99,29,29,12,5,130⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage17 rank_w16_7045_stage17 other_w16_7045_stage17 ug_w16_7045_stage17 (by decide +kernel)

private theorem stats_w16_7045_stage18 : triStatsFast 97 29 29 12 = (19539, 1084512, 360581) := by decide +kernel
private theorem rank_w16_7045_stage18_0 : triRankChunk 71 29 29 12 70 28 0 = 244652 := by decide +kernel
private theorem rank_w16_7045_stage18_1 : triRankChunk 71 29 29 12 28 0 244652 = 408222 := by decide +kernel
private theorem rank_w16_7045_stage18 : triRankFastB 71 97 29 29 12 = 408222 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage18_0]
  exact rank_w16_7045_stage18_1
private def cML_ug_w16_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_ug_w16_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w16_7045_stage18 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_ug_w16_7045_stage18 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_ug_w16_7045_stage18 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_ug_w16_7045_stage18 := by decide +kernel
private theorem rl_ug_w16_7045_stage18 : buildRInf 5 234 200 1 = rIL_ug_w16_7045_stage18 := by decide +kernel
private theorem ug_w16_7045_stage18_0 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w16_7045_stage18 rIL_ug_w16_7045_stage18 234 26 129 0 0 = (139825, 1097410) := by decide +kernel
private theorem ug_w16_7045_stage18_1 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w16_7045_stage18 rIL_ug_w16_7045_stage18 234 26 103 139825 1097410 = (536192, 7854127) := by decide +kernel
private theorem ug_w16_7045_stage18_2 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w16_7045_stage18 rIL_ug_w16_7045_stage18 234 26 77 536192 7854127 = (784492, 18137426) := by decide +kernel
private theorem ug_w16_7045_stage18_3 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w16_7045_stage18 rIL_ug_w16_7045_stage18 234 26 51 784492 18137426 = (875834, 24107341) := by decide +kernel
private theorem ug_w16_7045_stage18_4 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w16_7045_stage18 rIL_ug_w16_7045_stage18 234 26 25 875834 24107341 = (878729, 24355902) := by decide +kernel
private theorem ug_w16_7045_stage18_5 : pluckerChunk 97 29 29 12 126 5 15 cML_ug_w16_7045_stage18 rIL_ug_w16_7045_stage18 234 25 0 878729 24355902 = (878729, 24355902) := by decide +kernel
private theorem ug_w16_7045_stage18 : pluckerUGFast 97 29 29 12 126 5 = (878729, 24355902) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage18 root_ug_w16_7045_stage18 cm_ug_w16_7045_stage18 rl_ug_w16_7045_stage18
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage18_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage18_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage18_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage18_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage18_4]
  exact ug_w16_7045_stage18_5
private def cML_other_w16_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_other_w16_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_other_w16_7045_stage18 : cFastB 29 29 12 126 29 29 = 234 := by decide +kernel
private theorem root_other_w16_7045_stage18 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_other_w16_7045_stage18 : buildCMid 29 29 12 126 (nmin (97 + 1) 29) 0 = cML_other_w16_7045_stage18 := by decide +kernel
private theorem rl_other_w16_7045_stage18 : buildRInf 12 234 200 1 = rIL_other_w16_7045_stage18 := by decide +kernel
private theorem other_w16_7045_stage18_0 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w16_7045_stage18 rIL_other_w16_7045_stage18 234 26 129 0 0 = (127722, 1896894) := by decide +kernel
private theorem other_w16_7045_stage18_1 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w16_7045_stage18 rIL_other_w16_7045_stage18 234 26 103 127722 1896894 = (473987, 10633551) := by decide +kernel
private theorem other_w16_7045_stage18_2 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w16_7045_stage18 rIL_other_w16_7045_stage18 234 26 77 473987 10633551 = (667947, 20371110) := by decide +kernel
private theorem other_w16_7045_stage18_3 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w16_7045_stage18 rIL_other_w16_7045_stage18 234 26 51 667947 20371110 = (711798, 23554169) := by decide +kernel
private theorem other_w16_7045_stage18_4 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w16_7045_stage18 rIL_other_w16_7045_stage18 234 26 25 711798 23554169 = (711798, 23554169) := by decide +kernel
private theorem other_w16_7045_stage18_5 : pluckerChunk 97 29 29 12 126 12 15 cML_other_w16_7045_stage18 rIL_other_w16_7045_stage18 234 25 0 711798 23554169 = (711798, 23554169) := by decide +kernel
private theorem other_w16_7045_stage18 : pluckerUGFast 97 29 29 12 126 12 = (711798, 23554169) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage18 root_other_w16_7045_stage18 cm_other_w16_7045_stage18 rl_other_w16_7045_stage18
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage18_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage18_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage18_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage18_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage18_4]
  exact other_w16_7045_stage18_5
theorem w16_7045_stage18 : skewCheck 2601 2750 25000 12 ⟨71,97,29,29,12,5,132⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage18 rank_w16_7045_stage18 other_w16_7045_stage18 ug_w16_7045_stage18 (by decide +kernel)

private theorem stats_w16_7045_stage19 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem rank_w16_7045_stage19_0 : triRankChunk 72 29 29 13 70 29 0 = 248853 := by decide +kernel
private theorem rank_w16_7045_stage19_1 : triRankChunk 72 29 29 13 29 0 248853 = 428781 := by decide +kernel
private theorem rank_w16_7045_stage19 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage19_0]
  exact rank_w16_7045_stage19_1
private def cML_ug_w16_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_ug_w16_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w16_7045_stage19 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_ug_w16_7045_stage19 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_ug_w16_7045_stage19 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_ug_w16_7045_stage19 := by decide +kernel
private theorem rl_ug_w16_7045_stage19 : buildRInf 5 238 200 1 = rIL_ug_w16_7045_stage19 := by decide +kernel
private theorem ug_w16_7045_stage19_0 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w16_7045_stage19 rIL_ug_w16_7045_stage19 238 26 130 0 0 = (141554, 1110920) := by decide +kernel
private theorem ug_w16_7045_stage19_1 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w16_7045_stage19 rIL_ug_w16_7045_stage19 238 26 104 141554 1110920 = (551242, 8045781) := by decide +kernel
private theorem ug_w16_7045_stage19_2 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w16_7045_stage19 rIL_ug_w16_7045_stage19 238 26 78 551242 8045781 = (810878, 18765776) := by decide +kernel
private theorem ug_w16_7045_stage19_3 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w16_7045_stage19 rIL_ug_w16_7045_stage19 238 26 52 810878 18765776 = (910506, 25277876) := by decide +kernel
private theorem ug_w16_7045_stage19_4 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w16_7045_stage19 rIL_ug_w16_7045_stage19 238 26 26 910506 25277876 = (914552, 25624802) := by decide +kernel
private theorem ug_w16_7045_stage19_5 : pluckerChunk 98 29 29 13 127 5 15 cML_ug_w16_7045_stage19 rIL_ug_w16_7045_stage19 238 26 0 914552 25624802 = (914552, 25624802) := by decide +kernel
private theorem ug_w16_7045_stage19 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage19 root_ug_w16_7045_stage19 cm_ug_w16_7045_stage19 rl_ug_w16_7045_stage19
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage19_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage19_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage19_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage19_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage19_4]
  exact ug_w16_7045_stage19_5
private def cML_other_w16_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_other_w16_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_other_w16_7045_stage19 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem root_other_w16_7045_stage19 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_other_w16_7045_stage19 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_other_w16_7045_stage19 := by decide +kernel
private theorem rl_other_w16_7045_stage19 : buildRInf 13 238 200 1 = rIL_other_w16_7045_stage19 := by decide +kernel
private theorem other_w16_7045_stage19_0 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w16_7045_stage19 rIL_other_w16_7045_stage19 238 26 130 0 0 = (127722, 2024616) := by decide +kernel
private theorem other_w16_7045_stage19_1 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w16_7045_stage19 rIL_other_w16_7045_stage19 238 26 104 127722 2024616 = (479932, 11244060) := by decide +kernel
private theorem other_w16_7045_stage19_2 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w16_7045_stage19 rIL_other_w16_7045_stage19 238 26 78 479932 11244060 = (677506, 21350143) := by decide +kernel
private theorem other_w16_7045_stage19_3 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w16_7045_stage19 rIL_other_w16_7045_stage19 238 26 52 677506 21350143 = (722302, 24643746) := by decide +kernel
private theorem other_w16_7045_stage19_4 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w16_7045_stage19 rIL_other_w16_7045_stage19 238 26 26 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem other_w16_7045_stage19_5 : pluckerChunk 98 29 29 13 127 13 15 cML_other_w16_7045_stage19 rIL_other_w16_7045_stage19 238 26 0 722302 24643746 = (722302, 24643746) := by decide +kernel
private theorem other_w16_7045_stage19 : pluckerUGFast 98 29 29 13 127 13 = (722302, 24643746) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage19 root_other_w16_7045_stage19 cm_other_w16_7045_stage19 rl_other_w16_7045_stage19
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage19_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage19_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage19_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage19_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage19_4]
  exact other_w16_7045_stage19_5
theorem w16_7045_stage19 : skewCheck 2601 2750 25000 13 ⟨72,98,29,29,13,5,141⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage19 rank_w16_7045_stage19 other_w16_7045_stage19 ug_w16_7045_stage19 (by decide +kernel)

private theorem stats_w16_7045_stage20 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem rank_w16_7045_stage20_0 : triRankChunk 69 28 28 12 70 25 0 = 238969 := by decide +kernel
private theorem rank_w16_7045_stage20_1 : triRankChunk 69 28 28 12 25 0 238969 = 365153 := by decide +kernel
private theorem rank_w16_7045_stage20 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage20_0]
  exact rank_w16_7045_stage20_1
private def cML_ug_w16_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w16_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w16_7045_stage20 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_ug_w16_7045_stage20 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w16_7045_stage20 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_ug_w16_7045_stage20 := by decide +kernel
private theorem rl_ug_w16_7045_stage20 : buildRInf 5 221 200 1 = rIL_ug_w16_7045_stage20 := by decide +kernel
private theorem ug_w16_7045_stage20_0 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w16_7045_stage20 rIL_ug_w16_7045_stage20 221 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem ug_w16_7045_stage20_1 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w16_7045_stage20 rIL_ug_w16_7045_stage20 221 26 98 134638 1056880 = (492697, 7381525) := by decide +kernel
private theorem ug_w16_7045_stage20_2 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w16_7045_stage20 rIL_ug_w16_7045_stage20 221 26 72 492697 7381525 = (707184, 16448375) := by decide +kernel
private theorem ug_w16_7045_stage20_3 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w16_7045_stage20 rIL_ug_w16_7045_stage20 221 26 46 707184 16448375 = (775109, 20906777) := by decide +kernel
private theorem ug_w16_7045_stage20_4 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w16_7045_stage20 rIL_ug_w16_7045_stage20 221 26 20 775109 20906777 = (775855, 20971324) := by decide +kernel
private theorem ug_w16_7045_stage20_5 : pluckerChunk 94 28 28 12 122 5 14 cML_ug_w16_7045_stage20 rIL_ug_w16_7045_stage20 221 20 0 775855 20971324 = (775855, 20971324) := by decide +kernel
private theorem ug_w16_7045_stage20 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage20 root_ug_w16_7045_stage20 cm_ug_w16_7045_stage20 rl_ug_w16_7045_stage20
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage20_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage20_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage20_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage20_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage20_4]
  exact ug_w16_7045_stage20_5
private def cML_other_w16_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w16_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w16_7045_stage20 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem root_other_w16_7045_stage20 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w16_7045_stage20 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_other_w16_7045_stage20 := by decide +kernel
private theorem rl_other_w16_7045_stage20 : buildRInf 12 221 200 1 = rIL_other_w16_7045_stage20 := by decide +kernel
private theorem other_w16_7045_stage20_0 : pluckerChunk 94 28 28 12 122 12 14 cML_other_w16_7045_stage20 rIL_other_w16_7045_stage20 221 26 124 0 0 = (122535, 1820055) := by decide +kernel
private theorem other_w16_7045_stage20_1 : pluckerChunk 94 28 28 12 122 12 14 cML_other_w16_7045_stage20 rIL_other_w16_7045_stage20 221 26 98 122535 1820055 = (433018, 9843169) := by decide +kernel
private theorem other_w16_7045_stage20_2 : pluckerChunk 94 28 28 12 122 12 14 cML_other_w16_7045_stage20 rIL_other_w16_7045_stage20 221 26 72 433018 9843169 = (596909, 18179783) := by decide +kernel
private theorem other_w16_7045_stage20_3 : pluckerChunk 94 28 28 12 122 12 14 cML_other_w16_7045_stage20 rIL_other_w16_7045_stage20 221 26 46 596909 18179783 = (625424, 20246996) := by decide +kernel
private theorem other_w16_7045_stage20_4 : pluckerChunk 94 28 28 12 122 12 14 cML_other_w16_7045_stage20 rIL_other_w16_7045_stage20 221 26 20 625424 20246996 = (625424, 20246996) := by decide +kernel
private theorem other_w16_7045_stage20_5 : pluckerChunk 94 28 28 12 122 12 14 cML_other_w16_7045_stage20 rIL_other_w16_7045_stage20 221 20 0 625424 20246996 = (625424, 20246996) := by decide +kernel
private theorem other_w16_7045_stage20 : pluckerUGFast 94 28 28 12 122 12 = (625424, 20246996) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage20 root_other_w16_7045_stage20 cm_other_w16_7045_stage20 rl_other_w16_7045_stage20
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage20_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage20_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage20_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage20_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage20_4]
  exact other_w16_7045_stage20_5
theorem w16_7045_stage20 : skewCheck 2601 2750 25000 12 ⟨69,94,28,28,12,5,149⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage20 rank_w16_7045_stage20 other_w16_7045_stage20 ug_w16_7045_stage20 (by decide +kernel)

private theorem stats_w16_7045_stage21 : triStatsFast 93 28 28 12 = (17680, 941681, 316082) := by decide +kernel
private theorem rank_w16_7045_stage21_0 : triRankChunk 68 28 28 12 70 24 0 = 238539 := by decide +kernel
private theorem rank_w16_7045_stage21_1 : triRankChunk 68 28 28 12 24 0 238539 = 352998 := by decide +kernel
private theorem rank_w16_7045_stage21 : triRankFastB 68 93 28 28 12 = 352998 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage21_0]
  exact rank_w16_7045_stage21_1
private def cML_ug_w16_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_ug_w16_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w16_7045_stage21 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_ug_w16_7045_stage21 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_ug_w16_7045_stage21 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_ug_w16_7045_stage21 := by decide +kernel
private theorem rl_ug_w16_7045_stage21 : buildRInf 5 221 200 1 = rIL_ug_w16_7045_stage21 := by decide +kernel
private theorem ug_w16_7045_stage21_0 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w16_7045_stage21 rIL_ug_w16_7045_stage21 221 26 123 0 0 = (132909, 1043370) := by decide +kernel
private theorem ug_w16_7045_stage21_1 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w16_7045_stage21 rIL_ug_w16_7045_stage21 221 26 97 132909 1043370 = (485261, 7263508) := by decide +kernel
private theorem ug_w16_7045_stage21_2 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w16_7045_stage21 rIL_ug_w16_7045_stage21 221 26 71 485261 7263508 = (694002, 16079419) := by decide +kernel
private theorem ug_w16_7045_stage21_3 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w16_7045_stage21 rIL_ug_w16_7045_stage21 221 26 45 694002 16079419 = (756948, 20197286) := by decide +kernel
private theorem ug_w16_7045_stage21_4 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w16_7045_stage21 rIL_ug_w16_7045_stage21 221 26 19 756948 20197286 = (757407, 20237011) := by decide +kernel
private theorem ug_w16_7045_stage21_5 : pluckerChunk 93 28 28 12 121 5 14 cML_ug_w16_7045_stage21 rIL_ug_w16_7045_stage21 221 19 0 757407 20237011 = (757407, 20237011) := by decide +kernel
private theorem ug_w16_7045_stage21 : pluckerUGFast 93 28 28 12 121 5 = (757407, 20237011) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage21 root_ug_w16_7045_stage21 cm_ug_w16_7045_stage21 rl_ug_w16_7045_stage21
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage21_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage21_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage21_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage21_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage21_4]
  exact ug_w16_7045_stage21_5
private def cML_other_w16_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_other_w16_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w16_7045_stage21 : cFastB 28 28 12 121 28 28 = 221 := by decide +kernel
private theorem root_other_w16_7045_stage21 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem cm_other_w16_7045_stage21 : buildCMid 28 28 12 121 (nmin (93 + 1) 28) 0 = cML_other_w16_7045_stage21 := by decide +kernel
private theorem rl_other_w16_7045_stage21 : buildRInf 12 221 200 1 = rIL_other_w16_7045_stage21 := by decide +kernel
private theorem other_w16_7045_stage21_0 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w16_7045_stage21 rIL_other_w16_7045_stage21 221 26 123 0 0 = (120806, 1794442) := by decide +kernel
private theorem other_w16_7045_stage21_1 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w16_7045_stage21 rIL_other_w16_7045_stage21 221 26 97 120806 1794442 = (425582, 9665473) := by decide +kernel
private theorem other_w16_7045_stage21_2 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w16_7045_stage21 rIL_other_w16_7045_stage21 221 26 71 425582 9665473 = (583727, 17700552) := by decide +kernel
private theorem other_w16_7045_stage21_3 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w16_7045_stage21 rIL_other_w16_7045_stage21 221 26 45 583727 17700552 = (608922, 19521246) := by decide +kernel
private theorem other_w16_7045_stage21_4 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w16_7045_stage21 rIL_other_w16_7045_stage21 221 26 19 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem other_w16_7045_stage21_5 : pluckerChunk 93 28 28 12 121 12 14 cML_other_w16_7045_stage21 rIL_other_w16_7045_stage21 221 19 0 608922 19521246 = (608922, 19521246) := by decide +kernel
private theorem other_w16_7045_stage21 : pluckerUGFast 93 28 28 12 121 12 = (608922, 19521246) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage21 root_other_w16_7045_stage21 cm_other_w16_7045_stage21 rl_other_w16_7045_stage21
  rw [show 28 + 121 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage21_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage21_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage21_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage21_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage21_4]
  exact other_w16_7045_stage21_5
theorem w16_7045_stage21 : skewCheck 2601 2750 25000 12 ⟨68,93,28,28,12,5,153⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage21 rank_w16_7045_stage21 other_w16_7045_stage21 ug_w16_7045_stage21 (by decide +kernel)

private theorem stats_w16_7045_stage22 : triStatsFast 97 29 29 14 = (20040, 1112440, 374520) := by decide +kernel
private theorem rank_w16_7045_stage22_0 : triRankChunk 71 29 29 14 70 28 0 = 250913 := by decide +kernel
private theorem rank_w16_7045_stage22_1 : triRankChunk 71 29 29 14 28 0 250913 = 418556 := by decide +kernel
private theorem rank_w16_7045_stage22 : triRankFastB 71 97 29 29 14 = 418556 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage22_0]
  exact rank_w16_7045_stage22_1
private def cML_ug_w16_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 149, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_ug_w16_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_ug_w16_7045_stage22 : cFastB 29 29 14 126 29 29 = 240 := by decide +kernel
private theorem root_ug_w16_7045_stage22 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem cm_ug_w16_7045_stage22 : buildCMid 29 29 14 126 (nmin (97 + 1) 29) 0 = cML_ug_w16_7045_stage22 := by decide +kernel
private theorem rl_ug_w16_7045_stage22 : buildRInf 5 240 200 1 = rIL_ug_w16_7045_stage22 := by decide +kernel
private theorem ug_w16_7045_stage22_0 : pluckerChunk 97 29 29 14 126 5 15 cML_ug_w16_7045_stage22 rIL_ug_w16_7045_stage22 240 26 129 0 0 = (139825, 1097410) := by decide +kernel
private theorem ug_w16_7045_stage22_1 : pluckerChunk 97 29 29 14 126 5 15 cML_ug_w16_7045_stage22 rIL_ug_w16_7045_stage22 240 26 103 139825 1097410 = (546861, 7960243) := by decide +kernel
private theorem ug_w16_7045_stage22_2 : pluckerChunk 97 29 29 14 126 5 15 cML_ug_w16_7045_stage22 rIL_ug_w16_7045_stage22 240 26 77 546861 7960243 = (802883, 18503503) := by decide +kernel
private theorem ug_w16_7045_stage22_3 : pluckerChunk 97 29 29 14 126 5 15 cML_ug_w16_7045_stage22 rIL_ug_w16_7045_stage22 240 26 51 802883 18503503 = (897891, 24690864) := by decide +kernel
private theorem ug_w16_7045_stage22_4 : pluckerChunk 97 29 29 14 126 5 15 cML_ug_w16_7045_stage22 rIL_ug_w16_7045_stage22 240 26 25 897891 24690864 = (901116, 24966637) := by decide +kernel
private theorem ug_w16_7045_stage22_5 : pluckerChunk 97 29 29 14 126 5 15 cML_ug_w16_7045_stage22 rIL_ug_w16_7045_stage22 240 25 0 901116 24966637 = (901116, 24966637) := by decide +kernel
private theorem ug_w16_7045_stage22 : pluckerUGFast 97 29 29 14 126 5 = (901116, 24966637) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage22 root_ug_w16_7045_stage22 cm_ug_w16_7045_stage22 rl_ug_w16_7045_stage22
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage22_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage22_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage22_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage22_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage22_4]
  exact ug_w16_7045_stage22_5
private def cML_other_w16_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 149, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_other_w16_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_other_w16_7045_stage22 : cFastB 29 29 14 126 29 29 = 240 := by decide +kernel
private theorem root_other_w16_7045_stage22 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem cm_other_w16_7045_stage22 : buildCMid 29 29 14 126 (nmin (97 + 1) 29) 0 = cML_other_w16_7045_stage22 := by decide +kernel
private theorem rl_other_w16_7045_stage22 : buildRInf 14 240 200 1 = rIL_other_w16_7045_stage22 := by decide +kernel
private theorem other_w16_7045_stage22_0 : pluckerChunk 97 29 29 14 126 14 15 cML_other_w16_7045_stage22 rIL_other_w16_7045_stage22 240 26 129 0 0 = (124264, 2094196) := by decide +kernel
private theorem other_w16_7045_stage22_1 : pluckerChunk 97 29 29 14 126 14 15 cML_other_w16_7045_stage22 rIL_other_w16_7045_stage22 240 26 103 124264 2094196 = (466939, 11393972) := by decide +kernel
private theorem other_w16_7045_stage22_2 : pluckerChunk 97 29 29 14 126 14 15 cML_other_w16_7045_stage22 rIL_other_w16_7045_stage22 240 26 77 466939 11393972 = (653775, 21117244) := by decide +kernel
private theorem other_w16_7045_stage22_3 : pluckerChunk 97 29 29 14 126 14 15 cML_other_w16_7045_stage22 rIL_other_w16_7045_stage22 240 26 51 653775 21117244 = (690369, 23825110) := by decide +kernel
private theorem other_w16_7045_stage22_4 : pluckerChunk 97 29 29 14 126 14 15 cML_other_w16_7045_stage22 rIL_other_w16_7045_stage22 240 26 25 690369 23825110 = (690369, 23825110) := by decide +kernel
private theorem other_w16_7045_stage22_5 : pluckerChunk 97 29 29 14 126 14 15 cML_other_w16_7045_stage22 rIL_other_w16_7045_stage22 240 25 0 690369 23825110 = (690369, 23825110) := by decide +kernel
private theorem other_w16_7045_stage22 : pluckerUGFast 97 29 29 14 126 14 = (690369, 23825110) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage22 root_other_w16_7045_stage22 cm_other_w16_7045_stage22 rl_other_w16_7045_stage22
  rw [show 29 + 126 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage22_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage22_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage22_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage22_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage22_4]
  exact other_w16_7045_stage22_5
theorem w16_7045_stage22 : skewCheck 2601 2750 25000 14 ⟨71,97,29,29,14,5,160⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage22 rank_w16_7045_stage22 other_w16_7045_stage22 ug_w16_7045_stage22 (by decide +kernel)

private theorem stats_w16_7045_stage23 : triStatsFast 94 28 28 13 = (18144, 975576, 326697) := by decide +kernel
private theorem rank_w16_7045_stage23_0 : triRankChunk 69 28 28 13 70 25 0 = 242216 := by decide +kernel
private theorem rank_w16_7045_stage23_1 : triRankChunk 69 28 28 13 25 0 242216 = 370051 := by decide +kernel
private theorem rank_w16_7045_stage23 : triRankFastB 69 94 28 28 13 = 370051 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage23_0]
  exact rank_w16_7045_stage23_1
private def cML_ug_w16_7045_stage23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_ug_w16_7045_stage23 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem cMF_ug_w16_7045_stage23 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_ug_w16_7045_stage23 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_ug_w16_7045_stage23 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_ug_w16_7045_stage23 := by decide +kernel
private theorem rl_ug_w16_7045_stage23 : buildRInf 5 224 200 1 = rIL_ug_w16_7045_stage23 := by decide +kernel
private theorem ug_w16_7045_stage23_0 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w16_7045_stage23 rIL_ug_w16_7045_stage23 224 26 124 0 0 = (134638, 1056880) := by decide +kernel
private theorem ug_w16_7045_stage23_1 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w16_7045_stage23 rIL_ug_w16_7045_stage23 224 26 98 134638 1056880 = (497966, 7437644) := by decide +kernel
private theorem ug_w16_7045_stage23_2 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w16_7045_stage23 rIL_ug_w16_7045_stage23 224 26 72 497966 7437644 = (716002, 16628930) := by decide +kernel
private theorem ug_w16_7045_stage23_3 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w16_7045_stage23 rIL_ug_w16_7045_stage23 224 26 46 716002 16628930 = (785448, 21179315) := by decide +kernel
private theorem ug_w16_7045_stage23_4 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w16_7045_stage23 rIL_ug_w16_7045_stage23 224 26 20 785448 21179315 = (786257, 21249155) := by decide +kernel
private theorem ug_w16_7045_stage23_5 : pluckerChunk 94 28 28 13 122 5 14 cML_ug_w16_7045_stage23 rIL_ug_w16_7045_stage23 224 20 0 786257 21249155 = (786257, 21249155) := by decide +kernel
private theorem ug_w16_7045_stage23 : pluckerUGFast 94 28 28 13 122 5 = (786257, 21249155) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage23 root_ug_w16_7045_stage23 cm_ug_w16_7045_stage23 rl_ug_w16_7045_stage23
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage23_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage23_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage23_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage23_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage23_4]
  exact ug_w16_7045_stage23_5
private def cML_other_w16_7045_stage23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_other_w16_7045_stage23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_other_w16_7045_stage23 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem root_other_w16_7045_stage23 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem cm_other_w16_7045_stage23 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_other_w16_7045_stage23 := by decide +kernel
private theorem rl_other_w16_7045_stage23 : buildRInf 13 224 200 1 = rIL_other_w16_7045_stage23 := by decide +kernel
private theorem other_w16_7045_stage23_0 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w16_7045_stage23 rIL_other_w16_7045_stage23 224 26 124 0 0 = (120806, 1915248) := by decide +kernel
private theorem other_w16_7045_stage23_1 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w16_7045_stage23 rIL_other_w16_7045_stage23 224 26 98 120806 1915248 = (429797, 10191205) := by decide +kernel
private theorem other_w16_7045_stage23_2 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w16_7045_stage23 rIL_other_w16_7045_stage23 224 26 72 429797 10191205 = (590295, 18499895) := by decide +kernel
private theorem other_w16_7045_stage23_3 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w16_7045_stage23 rIL_other_w16_7045_stage23 224 26 46 590295 18499895 = (615930, 20376650) := by decide +kernel
private theorem other_w16_7045_stage23_4 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w16_7045_stage23 rIL_other_w16_7045_stage23 224 26 20 615930 20376650 = (615930, 20376650) := by decide +kernel
private theorem other_w16_7045_stage23_5 : pluckerChunk 94 28 28 13 122 13 14 cML_other_w16_7045_stage23 rIL_other_w16_7045_stage23 224 20 0 615930 20376650 = (615930, 20376650) := by decide +kernel
private theorem other_w16_7045_stage23 : pluckerUGFast 94 28 28 13 122 13 = (615930, 20376650) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage23 root_other_w16_7045_stage23 cm_other_w16_7045_stage23 rl_other_w16_7045_stage23
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage23_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage23_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage23_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage23_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage23_4]
  exact other_w16_7045_stage23_5
theorem w16_7045_stage23 : skewCheck 2601 2750 25000 13 ⟨69,94,28,28,13,5,167⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage23 rank_w16_7045_stage23 other_w16_7045_stage23 ug_w16_7045_stage23 (by decide +kernel)

private theorem stats_w16_7045_stage24 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w16_7045_stage24_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem rank_w16_7045_stage24_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
private theorem rank_w16_7045_stage24 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage24_0]
  exact rank_w16_7045_stage24_1
private def cML_ug_w16_7045_stage24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w16_7045_stage24 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w16_7045_stage24 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_ug_w16_7045_stage24 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w16_7045_stage24 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_ug_w16_7045_stage24 := by decide +kernel
private theorem rl_ug_w16_7045_stage24 : buildRInf 4 192 200 1 = rIL_ug_w16_7045_stage24 := by decide +kernel
private theorem ug_w16_7045_stage24_0 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w16_7045_stage24 rIL_ug_w16_7045_stage24 192 26 116 0 0 = (129217, 886673) := by decide +kernel
private theorem ug_w16_7045_stage24_1 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w16_7045_stage24 rIL_ug_w16_7045_stage24 192 26 90 129217 886673 = (425857, 6172002) := by decide +kernel
private theorem ug_w16_7045_stage24_2 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w16_7045_stage24 rIL_ug_w16_7045_stage24 192 26 64 425857 6172002 = (594675, 13362224) := by decide +kernel
private theorem ug_w16_7045_stage24_3 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w16_7045_stage24 rIL_ug_w16_7045_stage24 192 26 38 594675 13362224 = (638897, 16243544) := by decide +kernel
private theorem ug_w16_7045_stage24_4 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w16_7045_stage24 rIL_ug_w16_7045_stage24 192 26 12 638897 16243544 = (638947, 16247891) := by decide +kernel
private theorem ug_w16_7045_stage24_5 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w16_7045_stage24 rIL_ug_w16_7045_stage24 192 12 0 638947 16247891 = (638947, 16247891) := by decide +kernel
private theorem ug_w16_7045_stage24 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage24 root_ug_w16_7045_stage24 cm_ug_w16_7045_stage24 rl_ug_w16_7045_stage24
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage24_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage24_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage24_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage24_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage24_4]
  exact ug_w16_7045_stage24_5
private def cML_other_w16_7045_stage24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w16_7045_stage24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182]
private theorem cMF_other_w16_7045_stage24 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_other_w16_7045_stage24 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w16_7045_stage24 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_other_w16_7045_stage24 := by decide +kernel
private theorem rl_other_w16_7045_stage24 : buildRInf 11 192 200 1 = rIL_other_w16_7045_stage24 := by decide +kernel
private theorem other_w16_7045_stage24_0 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w16_7045_stage24 rIL_other_w16_7045_stage24 192 26 116 0 0 = (117135, 1624165) := by decide +kernel
private theorem other_w16_7045_stage24_1 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w16_7045_stage24 rIL_other_w16_7045_stage24 192 26 90 117135 1624165 = (370473, 8291668) := by decide +kernel
private theorem other_w16_7045_stage24_2 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w16_7045_stage24 rIL_other_w16_7045_stage24 192 26 64 370473 8291668 = (494025, 14634394) := by decide +kernel
private theorem other_w16_7045_stage24_3 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w16_7045_stage24 rIL_other_w16_7045_stage24 192 26 38 494025 14634394 = (508714, 15694876) := by decide +kernel
private theorem other_w16_7045_stage24_4 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w16_7045_stage24 rIL_other_w16_7045_stage24 192 26 12 508714 15694876 = (508714, 15694876) := by decide +kernel
private theorem other_w16_7045_stage24_5 : pluckerChunk 90 26 26 11 116 11 13 cML_other_w16_7045_stage24 rIL_other_w16_7045_stage24 192 12 0 508714 15694876 = (508714, 15694876) := by decide +kernel
private theorem other_w16_7045_stage24 : pluckerUGFast 90 26 26 11 116 11 = (508714, 15694876) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage24 root_other_w16_7045_stage24 cm_other_w16_7045_stage24 rl_other_w16_7045_stage24
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage24_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage24_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage24_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage24_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage24_4]
  exact other_w16_7045_stage24_5
theorem w16_7045_stage24 : skewCheck 2601 2750 25000 11 ⟨66,90,26,26,11,4,143⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage24 rank_w16_7045_stage24 other_w16_7045_stage24 ug_w16_7045_stage24 (by decide +kernel)

private theorem stats_w16_7045_stage25 : triStatsFast 90 27 27 12 = (16120, 830544, 278798) := by decide +kernel
private theorem rank_w16_7045_stage25_0 : triRankChunk 66 27 27 12 70 21 0 = 230948 := by decide +kernel
private theorem rank_w16_7045_stage25_1 : triRankChunk 66 27 27 12 21 0 230948 = 313894 := by decide +kernel
private theorem rank_w16_7045_stage25 : triRankFastB 66 90 27 27 12 = 313894 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage25_0]
  exact rank_w16_7045_stage25_1
private def cML_ug_w16_7045_stage25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_ug_w16_7045_stage25 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195]
private theorem cMF_ug_w16_7045_stage25 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_ug_w16_7045_stage25 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_ug_w16_7045_stage25 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_ug_w16_7045_stage25 := by decide +kernel
private theorem rl_ug_w16_7045_stage25 : buildRInf 4 208 200 1 = rIL_ug_w16_7045_stage25 := by decide +kernel
private theorem ug_w16_7045_stage25_0 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w16_7045_stage25 rIL_ug_w16_7045_stage25 208 26 118 0 0 = (129451, 886899) := by decide +kernel
private theorem ug_w16_7045_stage25_1 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w16_7045_stage25 rIL_ug_w16_7045_stage25 208 26 92 129451 886899 = (452550, 6354289) := by decide +kernel
private theorem ug_w16_7045_stage25_2 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w16_7045_stage25 rIL_ug_w16_7045_stage25 208 26 66 452550 6354289 = (638970, 14082295) := by decide +kernel
private theorem ug_w16_7045_stage25_3 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w16_7045_stage25 rIL_ug_w16_7045_stage25 208 26 40 638970 14082295 = (689978, 17356955) := by decide +kernel
private theorem ug_w16_7045_stage25_4 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w16_7045_stage25 rIL_ug_w16_7045_stage25 208 26 14 689978 17356955 = (690115, 17368687) := by decide +kernel
private theorem ug_w16_7045_stage25_5 : pluckerChunk 90 27 27 12 117 4 14 cML_ug_w16_7045_stage25 rIL_ug_w16_7045_stage25 208 14 0 690115 17368687 = (690115, 17368687) := by decide +kernel
private theorem ug_w16_7045_stage25 : pluckerUGFast 90 27 27 12 117 4 = (690115, 17368687) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage25 root_ug_w16_7045_stage25 cm_ug_w16_7045_stage25 rl_ug_w16_7045_stage25
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage25_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage25_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage25_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage25_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage25_4]
  exact ug_w16_7045_stage25_5
private def cML_other_w16_7045_stage25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_other_w16_7045_stage25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w16_7045_stage25 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_other_w16_7045_stage25 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_other_w16_7045_stage25 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_other_w16_7045_stage25 := by decide +kernel
private theorem rl_other_w16_7045_stage25 : buildRInf 12 208 200 1 = rIL_other_w16_7045_stage25 := by decide +kernel
private theorem other_w16_7045_stage25_0 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w16_7045_stage25 rIL_other_w16_7045_stage25 208 26 118 0 0 = (115619, 1717603) := by decide +kernel
private theorem other_w16_7045_stage25_1 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w16_7045_stage25 rIL_other_w16_7045_stage25 208 26 92 115619 1717603 = (385971, 8878142) := by decide +kernel
private theorem other_w16_7045_stage25_2 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w16_7045_stage25 rIL_other_w16_7045_stage25 208 26 66 385971 8878142 = (516569, 15593005) := by decide +kernel
private theorem other_w16_7045_stage25_3 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w16_7045_stage25 rIL_other_w16_7045_stage25 208 26 40 516569 15593005 = (531141, 16646422) := by decide +kernel
private theorem other_w16_7045_stage25_4 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w16_7045_stage25 rIL_other_w16_7045_stage25 208 26 14 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w16_7045_stage25_5 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w16_7045_stage25 rIL_other_w16_7045_stage25 208 14 0 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w16_7045_stage25 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage25 root_other_w16_7045_stage25 cm_other_w16_7045_stage25 rl_other_w16_7045_stage25
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage25_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage25_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage25_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage25_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage25_4]
  exact other_w16_7045_stage25_5
theorem w16_7045_stage25 : skewCheck 2601 2750 25000 12 ⟨66,90,27,27,12,4,144⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage25 rank_w16_7045_stage25 other_w16_7045_stage25 ug_w16_7045_stage25 (by decide +kernel)

private theorem stats_w16_7045_stage26 : triStatsFast 94 28 28 14 = (18225, 979950, 328965) := by decide +kernel
private theorem rank_w16_7045_stage26_0 : triRankChunk 69 28 28 14 70 25 0 = 243311 := by decide +kernel
private theorem rank_w16_7045_stage26_1 : triRankChunk 69 28 28 14 25 0 243311 = 371696 := by decide +kernel
private theorem rank_w16_7045_stage26 : triRankFastB 69 94 28 28 14 = 371696 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage26_0]
  exact rank_w16_7045_stage26_1
private def cML_ug_w16_7045_stage26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 134, 147, 159, 170, 180, 189, 197, 204, 210, 215, 219, 222, 224]
private def rIL_ug_w16_7045_stage26 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem cMF_ug_w16_7045_stage26 : cFastB 28 28 14 122 28 28 = 225 := by decide +kernel
private theorem root_ug_w16_7045_stage26 : Nat.sqrt 225 = 15 := by decide +kernel
private theorem cm_ug_w16_7045_stage26 : buildCMid 28 28 14 122 (nmin (94 + 1) 28) 0 = cML_ug_w16_7045_stage26 := by decide +kernel
private theorem rl_ug_w16_7045_stage26 : buildRInf 4 225 200 1 = rIL_ug_w16_7045_stage26 := by decide +kernel
private theorem ug_w16_7045_stage26_0 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w16_7045_stage26 rIL_ug_w16_7045_stage26 225 26 124 0 0 = (136367, 934023) := by decide +kernel
private theorem ug_w16_7045_stage26_1 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w16_7045_stage26 rIL_ug_w16_7045_stage26 225 26 98 136367 934023 = (509755, 6957710) := by decide +kernel
private theorem ug_w16_7045_stage26_2 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w16_7045_stage26 rIL_ug_w16_7045_stage26 225 26 72 509755 6957710 = (738750, 16221770) := by decide +kernel
private theorem ug_w16_7045_stage26_3 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w16_7045_stage26 rIL_ug_w16_7045_stage26 225 26 46 738750 16221770 = (817716, 21280433) := by decide +kernel
private theorem ug_w16_7045_stage26_4 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w16_7045_stage26 rIL_ug_w16_7045_stage26 225 26 20 817716 21280433 = (819470, 21428407) := by decide +kernel
private theorem ug_w16_7045_stage26_5 : pluckerChunk 94 28 28 14 122 4 15 cML_ug_w16_7045_stage26 rIL_ug_w16_7045_stage26 225 20 0 819470 21428407 = (819470, 21428407) := by decide +kernel
private theorem ug_w16_7045_stage26 : pluckerUGFast 94 28 28 14 122 4 = (819470, 21428407) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage26 root_ug_w16_7045_stage26 cm_ug_w16_7045_stage26 rl_ug_w16_7045_stage26
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage26_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage26_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage26_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage26_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage26_4]
  exact ug_w16_7045_stage26_5
private def cML_other_w16_7045_stage26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 134, 147, 159, 170, 180, 189, 197, 204, 210, 215, 219, 222, 224]
private def rIL_other_w16_7045_stage26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_other_w16_7045_stage26 : cFastB 28 28 14 122 28 28 = 225 := by decide +kernel
private theorem root_other_w16_7045_stage26 : Nat.sqrt 225 = 15 := by decide +kernel
private theorem cm_other_w16_7045_stage26 : buildCMid 28 28 14 122 (nmin (94 + 1) 28) 0 = cML_other_w16_7045_stage26 := by decide +kernel
private theorem rl_other_w16_7045_stage26 : buildRInf 14 225 200 1 = rIL_other_w16_7045_stage26 := by decide +kernel
private theorem other_w16_7045_stage26_0 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w16_7045_stage26 rIL_other_w16_7045_stage26 225 26 124 0 0 = (119077, 2006983) := by decide +kernel
private theorem other_w16_7045_stage26_1 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w16_7045_stage26 rIL_other_w16_7045_stage26 225 26 98 119077 2006983 = (423534, 10461473) := by decide +kernel
private theorem other_w16_7045_stage26_2 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w16_7045_stage26 rIL_other_w16_7045_stage26 225 26 72 423534 10461473 = (578897, 18649965) := by decide +kernel
private theorem other_w16_7045_stage26_3 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w16_7045_stage26 rIL_other_w16_7045_stage26 225 26 46 578897 18649965 = (601463, 20319421) := by decide +kernel
private theorem other_w16_7045_stage26_4 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w16_7045_stage26 rIL_other_w16_7045_stage26 225 26 20 601463 20319421 = (601463, 20319421) := by decide +kernel
private theorem other_w16_7045_stage26_5 : pluckerChunk 94 28 28 14 122 14 15 cML_other_w16_7045_stage26 rIL_other_w16_7045_stage26 225 20 0 601463 20319421 = (601463, 20319421) := by decide +kernel
private theorem other_w16_7045_stage26 : pluckerUGFast 94 28 28 14 122 14 = (601463, 20319421) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage26 root_other_w16_7045_stage26 cm_other_w16_7045_stage26 rl_other_w16_7045_stage26
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage26_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage26_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage26_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage26_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage26_4]
  exact other_w16_7045_stage26_5
theorem w16_7045_stage26 : skewCheck 2601 2750 25000 14 ⟨69,94,28,28,14,4,153⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage26 rank_w16_7045_stage26 other_w16_7045_stage26 ug_w16_7045_stage26 (by decide +kernel)

private theorem stats_w16_7045_stage27 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w16_7045_stage27_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem rank_w16_7045_stage27_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem rank_w16_7045_stage27 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage27_0]
  exact rank_w16_7045_stage27_1
private def cML_ug_w16_7045_stage27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w16_7045_stage27 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w16_7045_stage27 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_ug_w16_7045_stage27 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w16_7045_stage27 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_ug_w16_7045_stage27 := by decide +kernel
private theorem rl_ug_w16_7045_stage27 : buildRInf 4 192 200 1 = rIL_ug_w16_7045_stage27 := by decide +kernel
private theorem ug_w16_7045_stage27_0 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w16_7045_stage27 rIL_ug_w16_7045_stage27 192 26 115 0 0 = (127491, 874894) := by decide +kernel
private theorem ug_w16_7045_stage27_1 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w16_7045_stage27 rIL_ug_w16_7045_stage27 192 26 89 127491 874894 = (419139, 6067487) := by decide +kernel
private theorem ug_w16_7045_stage27_2 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w16_7045_stage27 rIL_ug_w16_7045_stage27 192 26 63 419139 6067487 = (582965, 13037151) := by decide +kernel
private theorem ug_w16_7045_stage27_3 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w16_7045_stage27 rIL_ug_w16_7045_stage27 192 26 37 582965 13037151 = (623324, 15655910) := by decide +kernel
private theorem ug_w16_7045_stage27_4 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w16_7045_stage27 rIL_ug_w16_7045_stage27 192 26 11 623324 15655910 = (623336, 15656957) := by decide +kernel
private theorem ug_w16_7045_stage27_5 : pluckerChunk 89 26 26 11 115 4 13 cML_ug_w16_7045_stage27 rIL_ug_w16_7045_stage27 192 11 0 623336 15656957 = (623336, 15656957) := by decide +kernel
private theorem ug_w16_7045_stage27 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage27 root_ug_w16_7045_stage27 cm_ug_w16_7045_stage27 rl_ug_w16_7045_stage27
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage27_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage27_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage27_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage27_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage27_4]
  exact ug_w16_7045_stage27_5
private def cML_other_w16_7045_stage27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w16_7045_stage27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_other_w16_7045_stage27 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_other_w16_7045_stage27 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w16_7045_stage27 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_other_w16_7045_stage27 := by decide +kernel
private theorem rl_other_w16_7045_stage27 : buildRInf 12 192 200 1 = rIL_other_w16_7045_stage27 := by decide +kernel
private theorem other_w16_7045_stage27_0 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w16_7045_stage27 rIL_other_w16_7045_stage27 192 26 115 0 0 = (113683, 1690126) := by decide +kernel
private theorem other_w16_7045_stage27_1 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w16_7045_stage27 rIL_other_w16_7045_stage27 192 26 89 113683 1690126 = (356797, 8334432) := by decide +kernel
private theorem other_w16_7045_stage27_2 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w16_7045_stage27 rIL_other_w16_7045_stage27 192 26 63 356797 8334432 = (470105, 14252052) := by decide +kernel
private theorem other_w16_7045_stage27_3 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w16_7045_stage27 rIL_other_w16_7045_stage27 192 26 37 470105 14252052 = (480526, 15011439) := by decide +kernel
private theorem other_w16_7045_stage27_4 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w16_7045_stage27 rIL_other_w16_7045_stage27 192 26 11 480526 15011439 = (480526, 15011439) := by decide +kernel
private theorem other_w16_7045_stage27_5 : pluckerChunk 89 26 26 11 115 12 13 cML_other_w16_7045_stage27 rIL_other_w16_7045_stage27 192 11 0 480526 15011439 = (480526, 15011439) := by decide +kernel
private theorem other_w16_7045_stage27 : pluckerUGFast 89 26 26 11 115 12 = (480526, 15011439) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage27 root_other_w16_7045_stage27 cm_other_w16_7045_stage27 rl_other_w16_7045_stage27
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage27_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage27_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage27_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage27_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage27_4]
  exact other_w16_7045_stage27_5
theorem w16_7045_stage27 : skewCheck 2601 2750 25000 12 ⟨65,89,26,26,11,4,167⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage27 rank_w16_7045_stage27 other_w16_7045_stage27 ug_w16_7045_stage27 (by decide +kernel)

private theorem stats_w16_7045_stage28 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w16_7045_stage28_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem rank_w16_7045_stage28_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
private theorem rank_w16_7045_stage28 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage28_0]
  exact rank_w16_7045_stage28_1
private def cML_ug_w16_7045_stage28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_ug_w16_7045_stage28 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_ug_w16_7045_stage28 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_ug_w16_7045_stage28 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_ug_w16_7045_stage28 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_ug_w16_7045_stage28 := by decide +kernel
private theorem rl_ug_w16_7045_stage28 : buildRInf 4 180 200 1 = rIL_ug_w16_7045_stage28 := by decide +kernel
private theorem ug_w16_7045_stage28_0 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w16_7045_stage28 rIL_ug_w16_7045_stage28 180 26 110 0 0 = (122313, 839557) := by decide +kernel
private theorem ug_w16_7045_stage28_1 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w16_7045_stage28 rIL_ug_w16_7045_stage28 180 26 84 122313 839557 = (379888, 5629208) := by decide +kernel
private theorem ug_w16_7045_stage28_2 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w16_7045_stage28 rIL_ug_w16_7045_stage28 180 26 58 379888 5629208 = (517038, 11575278) := by decide +kernel
private theorem ug_w16_7045_stage28_3 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w16_7045_stage28 rIL_ug_w16_7045_stage28 180 26 32 517038 11575278 = (543258, 13275384) := by decide +kernel
private theorem ug_w16_7045_stage28_4 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w16_7045_stage28 rIL_ug_w16_7045_stage28 180 26 6 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w16_7045_stage28_5 : pluckerChunk 86 25 25 11 111 4 13 cML_ug_w16_7045_stage28 rIL_ug_w16_7045_stage28 180 6 0 543258 13275384 = (543258, 13275384) := by decide +kernel
private theorem ug_w16_7045_stage28 : pluckerUGFast 86 25 25 11 111 4 = (543258, 13275384) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage28 root_ug_w16_7045_stage28 cm_ug_w16_7045_stage28 rl_ug_w16_7045_stage28
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage28_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage28_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage28_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage28_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage28_4]
  exact ug_w16_7045_stage28_5
private def cML_other_w16_7045_stage28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_other_w16_7045_stage28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_other_w16_7045_stage28 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_other_w16_7045_stage28 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_other_w16_7045_stage28 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_other_w16_7045_stage28 := by decide +kernel
private theorem rl_other_w16_7045_stage28 : buildRInf 11 180 200 1 = rIL_other_w16_7045_stage28 := by decide +kernel
private theorem other_w16_7045_stage28_0 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_7045_stage28 rIL_other_w16_7045_stage28 180 26 110 0 0 = (110231, 1528721) := by decide +kernel
private theorem other_w16_7045_stage28_1 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_7045_stage28 rIL_other_w16_7045_stage28 180 26 84 110231 1528721 = (327284, 7407390) := by decide +kernel
private theorem other_w16_7045_stage28_2 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_7045_stage28 rIL_other_w16_7045_stage28 180 26 58 327284 7407390 = (422657, 12344237) := by decide +kernel
private theorem other_w16_7045_stage28_3 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_7045_stage28 rIL_other_w16_7045_stage28 180 26 32 422657 12344237 = (428787, 12786498) := by decide +kernel
private theorem other_w16_7045_stage28_4 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_7045_stage28 rIL_other_w16_7045_stage28 180 26 6 428787 12786498 = (428787, 12786498) := by decide +kernel
private theorem other_w16_7045_stage28_5 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_7045_stage28 rIL_other_w16_7045_stage28 180 6 0 428787 12786498 = (428787, 12786498) := by decide +kernel
private theorem other_w16_7045_stage28 : pluckerUGFast 86 25 25 11 111 11 = (428787, 12786498) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage28 root_other_w16_7045_stage28 cm_other_w16_7045_stage28 rl_other_w16_7045_stage28
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage28_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage28_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage28_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage28_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage28_4]
  exact other_w16_7045_stage28_5
theorem w16_7045_stage28 : skewCheck 2601 2750 25000 11 ⟨63,86,25,25,11,4,175⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage28 rank_w16_7045_stage28 other_w16_7045_stage28 ug_w16_7045_stage28 (by decide +kernel)

private theorem stats_w16_7045_stage29 : triStatsFast 86 26 26 12 = (14430, 711100, 240864) := by decide +kernel
private theorem rank_w16_7045_stage29_0 : triRankChunk 63 26 26 12 70 17 0 = 219365 := by decide +kernel
private theorem rank_w16_7045_stage29_1 : triRankChunk 63 26 26 12 17 0 219365 = 267640 := by decide +kernel
private theorem rank_w16_7045_stage29 : triRankFastB 63 86 26 26 12 = 267640 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage29_0]
  exact rank_w16_7045_stage29_1
private def cML_ug_w16_7045_stage29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_ug_w16_7045_stage29 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192]
private theorem cMF_ug_w16_7045_stage29 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem root_ug_w16_7045_stage29 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_ug_w16_7045_stage29 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_ug_w16_7045_stage29 := by decide +kernel
private theorem rl_ug_w16_7045_stage29 : buildRInf 3 195 200 1 = rIL_ug_w16_7045_stage29 := by decide +kernel
private theorem ug_w16_7045_stage29_0 : pluckerChunk 86 26 26 12 112 3 13 cML_ug_w16_7045_stage29 rIL_ug_w16_7045_stage29 195 26 112 0 0 = (124264, 727292) := by decide +kernel
private theorem ug_w16_7045_stage29_1 : pluckerChunk 86 26 26 12 112 3 13 cML_ug_w16_7045_stage29 rIL_ug_w16_7045_stage29 195 26 86 124264 727292 = (413850, 5395457) := by decide +kernel
private theorem ug_w16_7045_stage29_2 : pluckerChunk 86 26 26 12 112 3 13 cML_ug_w16_7045_stage29 rIL_ug_w16_7045_stage29 195 26 60 413850 5395457 = (574751, 11910758) := by decide +kernel
private theorem ug_w16_7045_stage29_3 : pluckerChunk 86 26 26 12 112 3 13 cML_ug_w16_7045_stage29 rIL_ug_w16_7045_stage29 195 26 34 574751 11910758 = (612111, 14248042) := by decide +kernel
private theorem ug_w16_7045_stage29_4 : pluckerChunk 86 26 26 12 112 3 13 cML_ug_w16_7045_stage29 rIL_ug_w16_7045_stage29 195 26 8 612111 14248042 = (612114, 14248298) := by decide +kernel
private theorem ug_w16_7045_stage29_5 : pluckerChunk 86 26 26 12 112 3 13 cML_ug_w16_7045_stage29 rIL_ug_w16_7045_stage29 195 8 0 612114 14248298 = (612114, 14248298) := by decide +kernel
private theorem ug_w16_7045_stage29 : pluckerUGFast 86 26 26 12 112 3 = (612114, 14248298) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage29 root_ug_w16_7045_stage29 cm_ug_w16_7045_stage29 rl_ug_w16_7045_stage29
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage29_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage29_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage29_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage29_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage29_4]
  exact ug_w16_7045_stage29_5
private def cML_other_w16_7045_stage29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_other_w16_7045_stage29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_other_w16_7045_stage29 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem root_other_w16_7045_stage29 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_other_w16_7045_stage29 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_other_w16_7045_stage29 := by decide +kernel
private theorem rl_other_w16_7045_stage29 : buildRInf 12 195 200 1 = rIL_other_w16_7045_stage29 := by decide +kernel
private theorem other_w16_7045_stage29_0 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w16_7045_stage29 rIL_other_w16_7045_stage29 195 26 112 0 0 = (108703, 1615151) := by decide +kernel
private theorem other_w16_7045_stage29_1 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w16_7045_stage29 rIL_other_w16_7045_stage29 195 26 86 108703 1615151 = (340862, 7922644) := by decide +kernel
private theorem other_w16_7045_stage29_2 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w16_7045_stage29 rIL_other_w16_7045_stage29 195 26 60 340862 7922644 = (441199, 13121263) := by decide +kernel
private theorem other_w16_7045_stage29_3 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w16_7045_stage29 rIL_other_w16_7045_stage29 195 26 34 441199 13121263 = (447116, 13549000) := by decide +kernel
private theorem other_w16_7045_stage29_4 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w16_7045_stage29 rIL_other_w16_7045_stage29 195 26 8 447116 13549000 = (447116, 13549000) := by decide +kernel
private theorem other_w16_7045_stage29_5 : pluckerChunk 86 26 26 12 112 12 13 cML_other_w16_7045_stage29 rIL_other_w16_7045_stage29 195 8 0 447116 13549000 = (447116, 13549000) := by decide +kernel
private theorem other_w16_7045_stage29 : pluckerUGFast 86 26 26 12 112 12 = (447116, 13549000) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage29 root_other_w16_7045_stage29 cm_other_w16_7045_stage29 rl_other_w16_7045_stage29
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage29_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage29_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage29_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage29_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage29_4]
  exact other_w16_7045_stage29_5
theorem w16_7045_stage29 : skewCheck 2601 2750 25000 12 ⟨63,86,26,26,12,3,138⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage29 rank_w16_7045_stage29 other_w16_7045_stage29 ug_w16_7045_stage29 (by decide +kernel)

private theorem stats_w16_7045_stage30 : triStatsFast 89 26 26 13 = (15092, 766507, 252889) := by decide +kernel
private theorem rank_w16_7045_stage30_0 : triRankChunk 65 26 26 13 70 20 0 = 216334 := by decide +kernel
private theorem rank_w16_7045_stage30_1 : triRankChunk 65 26 26 13 20 0 216334 = 289197 := by decide +kernel
private theorem rank_w16_7045_stage30 : triRankFastB 65 89 26 26 13 = 289197 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w16_7045_stage30_0]
  exact rank_w16_7045_stage30_1
private def cML_ug_w16_7045_stage30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_ug_w16_7045_stage30 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195]
private theorem cMF_ug_w16_7045_stage30 : cFastB 26 26 13 115 26 26 = 196 := by decide +kernel
private theorem root_ug_w16_7045_stage30 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem cm_ug_w16_7045_stage30 : buildCMid 26 26 13 115 (nmin (89 + 1) 26) 0 = cML_ug_w16_7045_stage30 := by decide +kernel
private theorem rl_ug_w16_7045_stage30 : buildRInf 4 196 200 1 = rIL_ug_w16_7045_stage30 := by decide +kernel
private theorem ug_w16_7045_stage30_0 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w16_7045_stage30 rIL_ug_w16_7045_stage30 196 26 115 0 0 = (127722, 875118) := by decide +kernel
private theorem ug_w16_7045_stage30_1 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w16_7045_stage30 rIL_ug_w16_7045_stage30 196 26 89 127722 875118 = (426237, 6141271) := by decide +kernel
private theorem ug_w16_7045_stage30_2 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w16_7045_stage30 rIL_ug_w16_7045_stage30 196 26 63 426237 6141271 = (594301, 13261839) := by decide +kernel
private theorem ug_w16_7045_stage30_3 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w16_7045_stage30 rIL_ug_w16_7045_stage30 196 26 37 594301 13261839 = (636194, 15973306) := by decide +kernel
private theorem ug_w16_7045_stage30_4 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w16_7045_stage30 rIL_ug_w16_7045_stage30 196 26 11 636194 15973306 = (636212, 15974871) := by decide +kernel
private theorem ug_w16_7045_stage30_5 : pluckerChunk 89 26 26 13 115 4 14 cML_ug_w16_7045_stage30 rIL_ug_w16_7045_stage30 196 11 0 636212 15974871 = (636212, 15974871) := by decide +kernel
private theorem ug_w16_7045_stage30 : pluckerUGFast 89 26 26 13 115 4 = (636212, 15974871) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_7045_stage30 root_ug_w16_7045_stage30 cm_ug_w16_7045_stage30 rl_ug_w16_7045_stage30
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage30_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage30_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage30_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage30_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_7045_stage30_4]
  exact ug_w16_7045_stage30_5
private def cML_other_w16_7045_stage30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_other_w16_7045_stage30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_other_w16_7045_stage30 : cFastB 26 26 13 115 26 26 = 196 := by decide +kernel
private theorem root_other_w16_7045_stage30 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem cm_other_w16_7045_stage30 : buildCMid 26 26 13 115 (nmin (89 + 1) 26) 0 = cML_other_w16_7045_stage30 := by decide +kernel
private theorem rl_other_w16_7045_stage30 : buildRInf 13 196 200 1 = rIL_other_w16_7045_stage30 := by decide +kernel
private theorem other_w16_7045_stage30_0 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w16_7045_stage30 rIL_other_w16_7045_stage30 196 26 115 0 0 = (112161, 1778538) := by decide +kernel
private theorem other_w16_7045_stage30_1 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w16_7045_stage30 rIL_other_w16_7045_stage30 196 26 89 112161 1778538 = (355707, 8649052) := by decide +kernel
private theorem other_w16_7045_stage30_2 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w16_7045_stage30 rIL_other_w16_7045_stage30 196 26 63 355707 8649052 = (466728, 14536799) := by decide +kernel
private theorem other_w16_7045_stage30_3 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w16_7045_stage30 rIL_other_w16_7045_stage30 196 26 37 466728 14536799 = (475722, 15198513) := by decide +kernel
private theorem other_w16_7045_stage30_4 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w16_7045_stage30 rIL_other_w16_7045_stage30 196 26 11 475722 15198513 = (475722, 15198513) := by decide +kernel
private theorem other_w16_7045_stage30_5 : pluckerChunk 89 26 26 13 115 13 14 cML_other_w16_7045_stage30 rIL_other_w16_7045_stage30 196 11 0 475722 15198513 = (475722, 15198513) := by decide +kernel
private theorem other_w16_7045_stage30 : pluckerUGFast 89 26 26 13 115 13 = (475722, 15198513) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_7045_stage30 root_other_w16_7045_stage30 cm_other_w16_7045_stage30 rl_other_w16_7045_stage30
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage30_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage30_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage30_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage30_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w16_7045_stage30_4]
  exact other_w16_7045_stage30_5
theorem w16_7045_stage30 : skewCheck 2601 2750 25000 13 ⟨65,89,26,26,13,4,191⟩ = true :=
  skewCheck_of_vals stats_w16_7045_stage30 rank_w16_7045_stage30 other_w16_7045_stage30 ug_w16_7045_stage30 (by decide +kernel)

theorem w16_7045_window_dimensions : windowCheck win704516 = true :=
  windowCheck_of_rows (W := win704516) (by decide) (by decide) (by decide) w16_7045_row0 w16_7045_row0 w16_7045_row0 w16_7045_row0 w16_7045_row4 w16_7045_row4 w16_7045_row6 w16_7045_row7 w16_7045_row8 w16_7045_row9 w16_7045_row10 w16_7045_row10

#print axioms w16_7045_window_dimensions

end Koala7000.MiddleBanks
