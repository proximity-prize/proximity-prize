import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704641 : WindowCert :=
  { lo := 2031, hi := 2100
    ones := ![
    ⟨204,277,89,89,42,2,22523⟩,
    ⟨204,277,89,89,42,2,22523⟩,
    ⟨204,277,89,89,42,2,22523⟩,
    ⟨204,277,89,89,42,2,22523⟩,
    ⟨202,275,88,88,41,2,148001⟩,
    ⟨202,275,88,88,41,2,148001⟩,
    ⟨300,408,132,132,62,9,14215⟩,
    ⟨300,408,131,131,62,7,3661⟩,
    ⟨300,408,131,131,62,9,17852⟩,
    ⟨285,387,127,127,59,2,1177⟩]
    h0 := ⟨66,90,28,27,13,3,129⟩
    h1 := ⟨66,90,28,27,13,3,129⟩
    mI := 0
    skI := ⟨86,204,65,65,31,5,2⟩
    mT := 0
    skT := ⟨86,265,86,86,42,6,3⟩
    mU := 0
    skU := ⟨86,265,86,86,42,6,3⟩
  }

private theorem stats_w141_7045_row0 : triStatsFast 277 89 89 42 = (481944, 77115512, 27760886) := by decide +kernel
private theorem rank_w141_7045_row0_0 : triRankChunk 204 89 89 42 70 208 0 = 766561 := by decide +kernel
private theorem rank_w141_7045_row0_1 : triRankChunk 204 89 89 42 70 138 766561 = 6336189 := by decide +kernel
private theorem rank_w141_7045_row0_2 : triRankChunk 204 89 89 42 70 68 6336189 = 20773858 := by decide +kernel
private theorem rank_w141_7045_row0_3 : triRankChunk 204 89 89 42 68 0 20773858 = 28553563 := by decide +kernel
private theorem rank_w141_7045_row0 : triRankFastB 204 277 89 89 42 = 28553563 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 70 + 208 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row0_0]
  rw [show 208 = 70 + 138 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row0_1]
  rw [show 138 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row0_2]
  exact rank_w141_7045_row0_3
private def cML_ug_w141_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1203, 1244, 1284, 1323, 1361, 1398, 1434, 1469, 1503, 1536, 1568, 1599, 1629, 1658, 1686, 1713, 1739, 1764, 1788, 1811, 1833, 1854, 1874, 1893, 1911, 1928, 1944, 1959, 1973, 1986, 1998, 2009, 2019, 2028, 2036, 2043, 2049, 2054, 2058, 2061, 2063]
private def rIL_ug_w141_7045_row0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061]
private theorem cMF_ug_w141_7045_row0 : cFastB 89 89 42 366 89 89 = 2064 := by decide +kernel
private theorem root_ug_w141_7045_row0 : Nat.sqrt 2064 = 45 := by decide +kernel
private theorem cm_ug_w141_7045_row0 : buildCMid 89 89 42 366 (nmin (277 + 1) 89) 0 = cML_ug_w141_7045_row0 := by decide +kernel
private theorem rl_ug_w141_7045_row0 : buildRInf 2 2064 200 1 = rIL_ug_w141_7045_row0 := by decide +kernel
private theorem ug_w141_7045_row0_0 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 429 0 0 = (456232, 2201044) := by decide +kernel
private theorem ug_w141_7045_row0_1 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 403 456232 2201044 = (3213324, 22537275) := by decide +kernel
private theorem ug_w141_7045_row0_2 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 377 3213324 22537275 = (10048649, 92804564) := by decide +kernel
private theorem ug_w141_7045_row0_3 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 351 10048649 92804564 = (21255975, 255841863) := by decide +kernel
private theorem ug_w141_7045_row0_4 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 325 21255975 255841863 = (32340998, 555167870) := by decide +kernel
private theorem ug_w141_7045_row0_5 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 299 32340998 555167870 = (42355135, 1020942222) := by decide +kernel
private theorem ug_w141_7045_row0_6 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 273 42355135 1020942222 = (51044314, 1637249788) := by decide +kernel
private theorem ug_w141_7045_row0_7 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 247 51044314 1637249788 = (58340356, 2343148956) := by decide +kernel
private theorem ug_w141_7045_row0_8 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 221 58340356 2343148956 = (64241134, 3066371300) := by decide +kernel
private theorem ug_w141_7045_row0_9 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 195 64241134 3066371300 = (68746648, 3734363092) := by decide +kernel
private theorem ug_w141_7045_row0_10 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 169 68746648 3734363092 = (71857603, 4274703626) := by decide +kernel
private theorem ug_w141_7045_row0_11 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 143 71857603 4274703626 = (73630114, 4626802174) := by decide +kernel
private theorem ug_w141_7045_row0_12 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 117 73630114 4626802174 = (74318321, 4780625217) := by decide +kernel
private theorem ug_w141_7045_row0_13 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 91 74318321 4780625217 = (74405389, 4802235344) := by decide +kernel
private theorem ug_w141_7045_row0_14 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 65 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
private theorem ug_w141_7045_row0_15 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 39 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
private theorem ug_w141_7045_row0_16 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 26 13 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
private theorem ug_w141_7045_row0_17 : pluckerChunk 277 89 89 42 366 2 45 cML_ug_w141_7045_row0 rIL_ug_w141_7045_row0 2064 13 0 74405389 4802235344 = (74405389, 4802235344) := by decide +kernel
private theorem ug_w141_7045_row0 : pluckerUGFast 277 89 89 42 366 2 = (74405389, 4802235344) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_row0 root_ug_w141_7045_row0 cm_ug_w141_7045_row0 rl_ug_w141_7045_row0
  rw [show 89 + 366 = 26 + 429 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_0]
  rw [show 429 = 26 + 403 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_1]
  rw [show 403 = 26 + 377 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_2]
  rw [show 377 = 26 + 351 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_3]
  rw [show 351 = 26 + 325 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_4]
  rw [show 325 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_5]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_6]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_7]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_8]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_9]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_10]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_11]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_12]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_13]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_14]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_15]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row0_16]
  exact ug_w141_7045_row0_17
private theorem w141_7045_row0 : rowCheck 2031 2100 1 ⟨204,277,89,89,42,2,22523⟩ = true :=
  rowCheck_of_vals stats_w141_7045_row0 rank_w141_7045_row0 ug_w141_7045_row0 (by decide +kernel)

private theorem stats_w141_7045_row4 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel
private theorem rank_w141_7045_row4_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem rank_w141_7045_row4_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem rank_w141_7045_row4_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem rank_w141_7045_row4_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
private theorem rank_w141_7045_row4 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row4_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row4_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row4_2]
  exact rank_w141_7045_row4_3
private def cML_ug_w141_7045_row4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w141_7045_row4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971]
private theorem cMF_ug_w141_7045_row4 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_ug_w141_7045_row4 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w141_7045_row4 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_ug_w141_7045_row4 := by decide +kernel
private theorem rl_ug_w141_7045_row4 : buildRInf 2 2016 200 1 = rIL_ug_w141_7045_row4 := by decide +kernel
private theorem ug_w141_7045_row4_0 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 425 0 0 = (452774, 2184398) := by decide +kernel
private theorem ug_w141_7045_row4_1 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 399 452774 2184398 = (3187818, 22359507) := by decide +kernel
private theorem ug_w141_7045_row4_2 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 373 3187818 22359507 = (9964929, 92039982) := by decide +kernel
private theorem ug_w141_7045_row4_3 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 347 9964929 92039982 = (20915509, 253538259) := by decide +kernel
private theorem ug_w141_7045_row4_4 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 321 20915509 253538259 = (31630602, 549475054) := by decide +kernel
private theorem ug_w141_7045_row4_5 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 295 31630602 549475054 = (41280365, 1007845298) := by decide +kernel
private theorem ug_w141_7045_row4_6 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 269 41280365 1007845298 = (49626473, 1609717146) := by decide +kernel
private theorem ug_w141_7045_row4_7 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 243 49626473 1609717146 = (56611061, 2293876830) := by decide +kernel
private theorem ug_w141_7045_row4_8 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 217 56611061 2293876830 = (62232833, 2989628562) := by decide +kernel
private theorem ug_w141_7045_row4_9 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 191 62232833 2989628562 = (66491789, 3626105910) := by decide +kernel
private theorem ug_w141_7045_row4_10 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 165 66491789 3626105910 = (69389219, 4132687541) := by decide +kernel
private theorem ug_w141_7045_row4_11 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 139 69389219 4132687541 = (70992028, 4452857275) := by decide +kernel
private theorem ug_w141_7045_row4_12 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 113 70992028 4452857275 = (71572049, 4583154456) := by decide +kernel
private theorem ug_w141_7045_row4_13 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 87 71572049 4583154456 = (71628599, 4597249908) := by decide +kernel
private theorem ug_w141_7045_row4_14 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 61 71628599 4597249908 = (71628599, 4597249908) := by decide +kernel
private theorem ug_w141_7045_row4_15 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 35 71628599 4597249908 = (71628599, 4597249908) := by decide +kernel
private theorem ug_w141_7045_row4_16 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 26 9 71628599 4597249908 = (71628599, 4597249908) := by decide +kernel
private theorem ug_w141_7045_row4_17 : pluckerChunk 275 88 88 41 363 2 44 cML_ug_w141_7045_row4 rIL_ug_w141_7045_row4 2016 9 0 71628599 4597249908 = (71628599, 4597249908) := by decide +kernel
private theorem ug_w141_7045_row4 : pluckerUGFast 275 88 88 41 363 2 = (71628599, 4597249908) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_row4 root_ug_w141_7045_row4 cm_ug_w141_7045_row4 rl_ug_w141_7045_row4
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row4_16]
  exact ug_w141_7045_row4_17
private theorem w141_7045_row4 : rowCheck 2031 2100 1 ⟨202,275,88,88,41,2,148001⟩ = true :=
  rowCheck_of_vals stats_w141_7045_row4 rank_w141_7045_row4 ug_w141_7045_row4 (by decide +kernel)

private theorem stats_w141_7045_row6 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w141_7045_row6_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w141_7045_row6_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w141_7045_row6_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w141_7045_row6_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w141_7045_row6_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w141_7045_row6_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w141_7045_row6 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row6_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row6_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row6_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row6_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row6_4]
  exact rank_w141_7045_row6_5
private def cML_ug_w141_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w141_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w141_7045_row6 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w141_7045_row6 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w141_7045_row6 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w141_7045_row6 := by decide +kernel
private theorem rl_ug_w141_7045_row6 : buildRInf 9 4473 200 1 = rIL_ug_w141_7045_row6 := by decide +kernel
private theorem ug_w141_7045_row6_0 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w141_7045_row6_1 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w141_7045_row6_2 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w141_7045_row6_3 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w141_7045_row6_4 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w141_7045_row6_5 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem ug_w141_7045_row6_6 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem ug_w141_7045_row6_7 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem ug_w141_7045_row6_8 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem ug_w141_7045_row6_9 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem ug_w141_7045_row6_10 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem ug_w141_7045_row6_11 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem ug_w141_7045_row6_12 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem ug_w141_7045_row6_13 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem ug_w141_7045_row6_14 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem ug_w141_7045_row6_15 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem ug_w141_7045_row6_16 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem ug_w141_7045_row6_17 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem ug_w141_7045_row6_18 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem ug_w141_7045_row6_19 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w141_7045_row6_20 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w141_7045_row6_21 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w141_7045_row6_22 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w141_7045_row6_23 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w141_7045_row6_24 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w141_7045_row6_25 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w141_7045_row6 rIL_ug_w141_7045_row6 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w141_7045_row6 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_row6 root_ug_w141_7045_row6 cm_ug_w141_7045_row6 rl_ug_w141_7045_row6
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row6_24]
  exact ug_w141_7045_row6_25
private theorem w141_7045_row6 : rowCheck 2031 2100 1 ⟨300,408,132,132,62,9,14215⟩ = true :=
  rowCheck_of_vals stats_w141_7045_row6 rank_w141_7045_row6 ug_w141_7045_row6 (by decide +kernel)

private theorem stats_w141_7045_row7 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w141_7045_row7_0 : triRankChunk 300 131 131 62 70 339 0 = 1091359 := by decide +kernel
private theorem rank_w141_7045_row7_1 : triRankChunk 300 131 131 62 70 269 1091359 = 8854565 := by decide +kernel
private theorem rank_w141_7045_row7_2 : triRankChunk 300 131 131 62 70 199 8854565 = 30818684 := by decide +kernel
private theorem rank_w141_7045_row7_3 : triRankChunk 300 131 131 62 70 129 30818684 = 72969136 := by decide +kernel
private theorem rank_w141_7045_row7_4 : triRankChunk 300 131 131 62 70 59 72969136 = 122284809 := by decide +kernel
private theorem rank_w141_7045_row7_5 : triRankChunk 300 131 131 62 59 0 122284809 = 131516244 := by decide +kernel
private theorem rank_w141_7045_row7 : triRankFastB 300 408 131 131 62 = 131516244 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row7_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row7_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row7_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row7_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row7_4]
  exact rank_w141_7045_row7_5
private def cML_ug_w141_7045_row7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2519, 2580, 2640, 2699, 2757, 2814, 2870, 2925, 2979, 3032, 3084, 3135, 3185, 3234, 3282, 3329, 3375, 3420, 3464, 3507, 3549, 3590, 3630, 3669, 3707, 3744, 3780, 3815, 3849, 3882, 3914, 3945, 3975, 4004, 4032, 4059, 4085, 4110, 4134, 4157, 4179, 4200, 4220, 4239, 4257, 4274, 4290, 4305, 4319, 4332, 4344, 4355, 4365, 4374, 4382, 4389, 4395, 4400, 4404, 4407, 4409]
private def rIL_ug_w141_7045_row7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206, 4272, 4338, 4405]
private theorem cMF_ug_w141_7045_row7 : cFastB 131 131 62 539 131 131 = 4410 := by decide +kernel
private theorem root_ug_w141_7045_row7 : Nat.sqrt 4410 = 66 := by decide +kernel
private theorem cm_ug_w141_7045_row7 : buildCMid 131 131 62 539 (nmin (408 + 1) 131) 0 = cML_ug_w141_7045_row7 := by decide +kernel
private theorem rl_ug_w141_7045_row7 : buildRInf 7 4410 200 1 = rIL_ug_w141_7045_row7 := by decide +kernel
private theorem ug_w141_7045_row7_0 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 644 0 0 = (674086, 6620172) := by decide +kernel
private theorem ug_w141_7045_row7_1 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 618 674086 6620172 = (4820202, 57837669) := by decide +kernel
private theorem ug_w141_7045_row7_2 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 592 4820202 57837669 = (15323009, 217588275) := by decide +kernel
private theorem ug_w141_7045_row7_3 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 566 15323009 217588275 = (34648273, 568945831) := by decide +kernel
private theorem ug_w141_7045_row7_4 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 540 34648273 568945831 = (64838382, 1210048223) := by decide +kernel
private theorem ug_w141_7045_row7_5 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 514 64838382 1210048223 = (100986985, 2242098231) := by decide +kernel
private theorem ug_w141_7045_row7_6 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 488 100986985 2242098231 = (135352444, 3752068393) := by decide +kernel
private theorem ug_w141_7045_row7_7 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 462 135352444 3752068393 = (167386170, 5799258693) := by decide +kernel
private theorem ug_w141_7045_row7_8 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 436 167386170 5799258693 = (196680956, 8363441242) := by decide +kernel
private theorem ug_w141_7045_row7_9 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 410 196680956 8363441242 = (223035378, 11342849503) := by decide +kernel
private theorem ug_w141_7045_row7_10 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 384 223035378 11342849503 = (246408884, 14591118046) := by decide +kernel
private theorem ug_w141_7045_row7_11 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 358 246408884 14591118046 = (266801230, 17953270281) := by decide +kernel
private theorem ug_w141_7045_row7_12 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 332 266801230 17953270281 = (284212416, 21274285888) := by decide +kernel
private theorem ug_w141_7045_row7_13 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 306 284212416 21274285888 = (298642442, 24399144547) := by decide +kernel
private theorem ug_w141_7045_row7_14 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 280 298642442 24399144547 = (310091308, 27172825938) := by decide +kernel
private theorem ug_w141_7045_row7_15 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 254 310091308 27172825938 = (318562052, 29441169411) := by decide +kernel
private theorem ug_w141_7045_row7_16 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 228 318562052 29441169411 = (324169810, 31084624485) := by decide +kernel
private theorem ug_w141_7045_row7_17 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 202 324169810 31084624485 = (327288536, 32077874526) := by decide +kernel
private theorem ug_w141_7045_row7_18 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 176 327288536 32077874526 = (328524602, 32504220453) := by decide +kernel
private theorem ug_w141_7045_row7_19 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 150 328524602 32504220453 = (328712868, 32574332933) := by decide +kernel
private theorem ug_w141_7045_row7_20 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 124 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem ug_w141_7045_row7_21 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 98 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem ug_w141_7045_row7_22 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 72 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem ug_w141_7045_row7_23 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 46 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem ug_w141_7045_row7_24 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 26 20 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem ug_w141_7045_row7_25 : pluckerChunk 408 131 131 62 539 7 66 cML_ug_w141_7045_row7 rIL_ug_w141_7045_row7 4410 20 0 328712868 32574332933 = (328712868, 32574332933) := by decide +kernel
private theorem ug_w141_7045_row7 : pluckerUGFast 408 131 131 62 539 7 = (328712868, 32574332933) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_row7 root_ug_w141_7045_row7 cm_ug_w141_7045_row7 rl_ug_w141_7045_row7
  rw [show 131 + 539 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_0]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_1]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_2]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_3]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_4]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_5]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_6]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_7]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_8]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_9]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_10]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_11]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_12]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_13]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_14]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_15]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_16]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_17]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_18]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_19]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_20]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_21]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_22]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_23]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row7_24]
  exact ug_w141_7045_row7_25
private theorem w141_7045_row7 : rowCheck 2031 2100 1 ⟨300,408,131,131,62,7,3661⟩ = true :=
  rowCheck_of_vals stats_w141_7045_row7 rank_w141_7045_row7 ug_w141_7045_row7 (by decide +kernel)

private theorem stats_w141_7045_row8 : triStatsFast 408 131 131 62 = (1514835, 357007875, 128611371) := by decide +kernel
private theorem rank_w141_7045_row8_0 : triRankChunk 300 131 131 62 70 339 0 = 1091359 := by decide +kernel
private theorem rank_w141_7045_row8_1 : triRankChunk 300 131 131 62 70 269 1091359 = 8854565 := by decide +kernel
private theorem rank_w141_7045_row8_2 : triRankChunk 300 131 131 62 70 199 8854565 = 30818684 := by decide +kernel
private theorem rank_w141_7045_row8_3 : triRankChunk 300 131 131 62 70 129 30818684 = 72969136 := by decide +kernel
private theorem rank_w141_7045_row8_4 : triRankChunk 300 131 131 62 70 59 72969136 = 122284809 := by decide +kernel
private theorem rank_w141_7045_row8_5 : triRankChunk 300 131 131 62 59 0 122284809 = 131516244 := by decide +kernel
private theorem rank_w141_7045_row8 : triRankFastB 300 408 131 131 62 = 131516244 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row8_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row8_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row8_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row8_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row8_4]
  exact rank_w141_7045_row8_5
private def cML_ug_w141_7045_row8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2519, 2580, 2640, 2699, 2757, 2814, 2870, 2925, 2979, 3032, 3084, 3135, 3185, 3234, 3282, 3329, 3375, 3420, 3464, 3507, 3549, 3590, 3630, 3669, 3707, 3744, 3780, 3815, 3849, 3882, 3914, 3945, 3975, 4004, 4032, 4059, 4085, 4110, 4134, 4157, 4179, 4200, 4220, 4239, 4257, 4274, 4290, 4305, 4319, 4332, 4344, 4355, 4365, 4374, 4382, 4389, 4395, 4400, 4404, 4407, 4409]
private def rIL_ug_w141_7045_row8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354]
private theorem cMF_ug_w141_7045_row8 : cFastB 131 131 62 539 131 131 = 4410 := by decide +kernel
private theorem root_ug_w141_7045_row8 : Nat.sqrt 4410 = 66 := by decide +kernel
private theorem cm_ug_w141_7045_row8 : buildCMid 131 131 62 539 (nmin (408 + 1) 131) 0 = cML_ug_w141_7045_row8 := by decide +kernel
private theorem rl_ug_w141_7045_row8 : buildRInf 9 4410 200 1 = rIL_ug_w141_7045_row8 := by decide +kernel
private theorem ug_w141_7045_row8_0 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 644 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w141_7045_row8_1 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 618 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w141_7045_row8_2 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 592 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w141_7045_row8_3 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 566 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w141_7045_row8_4 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 540 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w141_7045_row8_5 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 514 64459432 1331978930 = (100335867, 2441064180) := by decide +kernel
private theorem ug_w141_7045_row8_6 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 488 100335867 2441064180 = (134324045, 4045684660) := by decide +kernel
private theorem ug_w141_7045_row8_7 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 462 134324045 4045684660 = (165886355, 6192754891) := by decide +kernel
private theorem ug_w141_7045_row8_8 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 436 165886355 6192754891 = (194660219, 8843180259) := by decide +kernel
private theorem ug_w141_7045_row8_9 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 410 194660219 8843180259 = (220476992, 11884570555) := by decide +kernel
private theorem ug_w141_7045_row8_10 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 384 220476992 11884570555 = (243312610, 15166893820) := by decide +kernel
private theorem ug_w141_7045_row8_11 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 358 243312610 15166893820 = (263167068, 18535130601) := by decide +kernel
private theorem ug_w141_7045_row8_12 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 332 263167068 18535130601 = (280040366, 21834260578) := by decide +kernel
private theorem ug_w141_7045_row8_13 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 306 280040366 21834260578 = (293932504, 24909263431) := by decide +kernel
private theorem ug_w141_7045_row8_14 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 280 293932504 24909263431 = (304843482, 27605118840) := by decide +kernel
private theorem ug_w141_7045_row8_15 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 254 304843482 27605118840 = (312778394, 29768267671) := by decide +kernel
private theorem ug_w141_7045_row8_16 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 228 312778394 29768267671 = (317883273, 31289281128) := by decide +kernel
private theorem ug_w141_7045_row8_17 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 202 317883273 31289281128 = (320584296, 32163173802) := by decide +kernel
private theorem ug_w141_7045_row8_18 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 176 320584296 32163173802 = (321540563, 32498226563) := by decide +kernel
private theorem ug_w141_7045_row8_19 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 150 321540563 32498226563 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w141_7045_row8_20 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 124 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w141_7045_row8_21 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 98 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w141_7045_row8_22 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 72 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w141_7045_row8_23 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 46 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w141_7045_row8_24 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 26 20 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w141_7045_row8_25 : pluckerChunk 408 131 131 62 539 9 66 cML_ug_w141_7045_row8 rIL_ug_w141_7045_row8 4410 20 0 321638133 32535097275 = (321638133, 32535097275) := by decide +kernel
private theorem ug_w141_7045_row8 : pluckerUGFast 408 131 131 62 539 9 = (321638133, 32535097275) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_row8 root_ug_w141_7045_row8 cm_ug_w141_7045_row8 rl_ug_w141_7045_row8
  rw [show 131 + 539 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_0]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_1]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_2]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_3]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_4]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_5]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_6]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_7]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_8]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_9]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_10]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_11]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_12]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_13]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_14]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_15]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_16]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_17]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_18]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_19]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_20]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_21]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_22]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_23]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row8_24]
  exact ug_w141_7045_row8_25
private theorem w141_7045_row8 : rowCheck 2031 2100 1 ⟨300,408,131,131,62,9,17852⟩ = true :=
  rowCheck_of_vals stats_w141_7045_row8 rank_w141_7045_row8 ug_w141_7045_row8 (by decide +kernel)

private theorem stats_w141_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w141_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w141_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w141_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w141_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w141_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w141_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w141_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row9_4]
  exact rank_w141_7045_row9_5
private def cML_ug_w141_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w141_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w141_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w141_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w141_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w141_7045_row9 := by decide +kernel
private theorem rl_ug_w141_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w141_7045_row9 := by decide +kernel
private theorem ug_w141_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w141_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w141_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w141_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w141_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w141_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w141_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w141_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w141_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w141_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w141_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w141_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w141_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w141_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w141_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w141_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w141_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w141_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w141_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w141_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w141_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w141_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w141_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w141_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w141_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w141_7045_row9 rIL_ug_w141_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w141_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_row9 root_ug_w141_7045_row9 cm_ug_w141_7045_row9 rl_ug_w141_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row9_23]
  exact ug_w141_7045_row9_24
private theorem w141_7045_row9 : rowCheck 2031 2100 1 ⟨285,387,127,127,59,2,1177⟩ = true :=
  rowCheck_of_vals stats_w141_7045_row9 rank_w141_7045_row9 ug_w141_7045_row9 (by decide +kernel)

private theorem stats_w141_7045_row10 : triStatsFast 90 28 27 13 = (17185, 888979, 308385) := by decide +kernel
private theorem rank_w141_7045_row10_0 : triRankChunk 66 28 27 13 70 21 0 = 248122 := by decide +kernel
private theorem rank_w141_7045_row10_1 : triRankChunk 66 28 27 13 21 0 248122 = 332808 := by decide +kernel
private theorem rank_w141_7045_row10 : triRankFastB 66 90 28 27 13 = 332808 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_row10_0]
  exact rank_w141_7045_row10_1
private def cML_ug_w141_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221]
private def rIL_ug_w141_7045_row10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222]
private theorem cMF_ug_w141_7045_row10 : cFastB 28 27 13 118 27 28 = 223 := by decide +kernel
private theorem root_ug_w141_7045_row10 : Nat.sqrt 223 = 14 := by decide +kernel
private theorem cm_ug_w141_7045_row10 : buildCMid 28 27 13 118 (nmin (90 + 1) 27) 0 = cML_ug_w141_7045_row10 := by decide +kernel
private theorem rl_ug_w141_7045_row10 : buildRInf 3 223 200 1 = rIL_ug_w141_7045_row10 := by decide +kernel
private theorem ug_w141_7045_row10_0 : pluckerChunk 90 28 27 13 118 3 14 cML_ug_w141_7045_row10 rIL_ug_w141_7045_row10 223 26 120 0 0 = (131180, 767500) := by decide +kernel
private theorem ug_w141_7045_row10_1 : pluckerChunk 90 28 27 13 118 3 14 cML_ug_w141_7045_row10 rIL_ug_w141_7045_row10 223 26 94 131180 767500 = (487073, 6000132) := by decide +kernel
private theorem ug_w141_7045_row10_2 : pluckerChunk 90 28 27 13 118 3 14 cML_ug_w141_7045_row10 rIL_ug_w141_7045_row10 223 26 68 487073 6000132 = (701092, 14262620) := by decide +kernel
private theorem ug_w141_7045_row10_3 : pluckerChunk 90 28 27 13 118 3 14 cML_ug_w141_7045_row10 rIL_ug_w141_7045_row10 223 26 42 701092 14262620 = (768218, 18411186) := by decide +kernel
private theorem ug_w141_7045_row10_4 : pluckerChunk 90 28 27 13 118 3 14 cML_ug_w141_7045_row10 rIL_ug_w141_7045_row10 223 26 16 768218 18411186 = (769062, 18480600) := by decide +kernel
private theorem ug_w141_7045_row10_5 : pluckerChunk 90 28 27 13 118 3 14 cML_ug_w141_7045_row10 rIL_ug_w141_7045_row10 223 16 0 769062 18480600 = (769062, 18480600) := by decide +kernel
private theorem ug_w141_7045_row10 : pluckerUGFast 90 28 27 13 118 3 = (769062, 18480600) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_row10 root_ug_w141_7045_row10 cm_ug_w141_7045_row10 rl_ug_w141_7045_row10
  rw [show 28 + 118 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row10_0]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row10_1]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row10_2]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row10_3]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_row10_4]
  exact ug_w141_7045_row10_5
private theorem w141_7045_row10 : rowCheck 2031 2100 2 ⟨66,90,28,27,13,3,129⟩ = true :=
  rowCheck_of_vals stats_w141_7045_row10 rank_w141_7045_row10 ug_w141_7045_row10 (by decide +kernel)

private theorem stats_w141_7045_stage0 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w141_7045_stage0_0 : triRankChunk 150 65 65 31 70 135 0 = 561312 := by decide +kernel
private theorem rank_w141_7045_stage0_1 : triRankChunk 150 65 65 31 70 65 561312 = 4616379 := by decide +kernel
private theorem rank_w141_7045_stage0_2 : triRankChunk 150 65 65 31 65 0 4616379 = 8424939 := by decide +kernel
private theorem rank_w141_7045_stage0 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage0_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage0_1]
  exact rank_w141_7045_stage0_2
private def cML_ug_w141_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_ug_w141_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w141_7045_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_ug_w141_7045_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_ug_w141_7045_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_ug_w141_7045_stage0 := by decide +kernel
private theorem rl_ug_w141_7045_stage0 : buildRInf 61 1120 200 1 = rIL_ug_w141_7045_stage0 := by decide +kernel
private theorem ug_w141_7045_stage0_0 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 308 0 0 = (228004, 14554644) := by decide +kernel
private theorem ug_w141_7045_stage0_1 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 282 228004 14554644 = (1529928, 101070339) := by decide +kernel
private theorem ug_w141_7045_stage0_2 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 256 1529928 101070339 = (4209618, 294751275) := by decide +kernel
private theorem ug_w141_7045_stage0_3 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 230 4209618 294751275 = (6473984, 509152839) := by decide +kernel
private theorem ug_w141_7045_stage0_4 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 204 6473984 509152839 = (7981230, 691013115) := by decide +kernel
private theorem ug_w141_7045_stage0_5 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 178 7981230 691013115 = (8733141, 801213516) := by decide +kernel
private theorem ug_w141_7045_stage0_6 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 152 8733141 801213516 = (8868952, 824518436) := by decide +kernel
private theorem ug_w141_7045_stage0_7 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 126 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w141_7045_stage0_8 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 100 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w141_7045_stage0_9 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 74 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w141_7045_stage0_10 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 48 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w141_7045_stage0_11 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 26 22 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w141_7045_stage0_12 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w141_7045_stage0 rIL_ug_w141_7045_stage0 1120 22 0 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w141_7045_stage0 : pluckerUGFast 204 65 65 31 269 61 = (8868952, 824518436) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage0 root_ug_w141_7045_stage0 cm_ug_w141_7045_stage0 rl_ug_w141_7045_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage0_11]
  exact ug_w141_7045_stage0_12
private def cML_other_w141_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_other_w141_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w141_7045_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_other_w141_7045_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_other_w141_7045_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_other_w141_7045_stage0 := by decide +kernel
private theorem rl_other_w141_7045_stage0 : buildRInf 4 1120 200 1 = rIL_other_w141_7045_stage0 := by decide +kernel
private theorem other_w141_7045_stage0_0 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 308 0 0 = (326557, 2229933) := by decide +kernel
private theorem other_w141_7045_stage0_1 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 282 326557 2229933 = (2256849, 20384673) := by decide +kernel
private theorem other_w141_7045_stage0_2 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 256 2256849 20384673 = (6480869, 77654629) := by decide +kernel
private theorem other_w141_7045_stage0_3 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 230 6480869 77654629 = (10672701, 196461069) := by decide +kernel
private theorem other_w141_7045_stage0_4 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 204 10672701 196461069 = (14172054, 377489460) := by decide +kernel
private theorem other_w141_7045_stage0_5 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 178 14172054 377489460 = (16916120, 590098662) := by decide +kernel
private theorem other_w141_7045_stage0_6 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 152 16916120 590098662 = (18903066, 795110976) := by decide +kernel
private theorem other_w141_7045_stage0_7 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 126 18903066 795110976 = (20133143, 953192049) := by decide +kernel
private theorem other_w141_7045_stage0_8 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 100 20133143 953192049 = (20657654, 1033456674) := by decide +kernel
private theorem other_w141_7045_stage0_9 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 74 20657654 1033456674 = (20736168, 1047289705) := by decide +kernel
private theorem other_w141_7045_stage0_10 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 48 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem other_w141_7045_stage0_11 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 26 22 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem other_w141_7045_stage0_12 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w141_7045_stage0 rIL_other_w141_7045_stage0 1120 22 0 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem other_w141_7045_stage0 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage0 root_other_w141_7045_stage0 cm_other_w141_7045_stage0 rl_other_w141_7045_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage0_11]
  exact other_w141_7045_stage0_12
theorem w141_7045_stage0 : skewCheck 2031 2100 25000 4 ⟨150,204,65,65,31,61,138⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage0 rank_w141_7045_stage0 other_w141_7045_stage0 ug_w141_7045_stage0 (by decide +kernel)

private theorem stats_w141_7045_stage1 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w141_7045_stage1_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem rank_w141_7045_stage1_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem rank_w141_7045_stage1_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
private theorem rank_w141_7045_stage1 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage1_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage1_1]
  exact rank_w141_7045_stage1_2
private def cML_ug_w141_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w141_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w141_7045_stage1 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_ug_w141_7045_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w141_7045_stage1 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_ug_w141_7045_stage1 := by decide +kernel
private theorem rl_ug_w141_7045_stage1 : buildRInf 40 896 200 1 = rIL_ug_w141_7045_stage1 := by decide +kernel
private theorem ug_w141_7045_stage1_0 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 274 0 0 = (229733, 9840585) := by decide +kernel
private theorem ug_w141_7045_stage1_1 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 248 229733 9840585 = (1542681, 69515349) := by decide +kernel
private theorem ug_w141_7045_stage1_2 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 222 1542681 69515349 = (3849000, 195751450) := by decide +kernel
private theorem ug_w141_7045_stage1_3 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 196 3849000 195751450 = (5620432, 337059240) := by decide +kernel
private theorem ug_w141_7045_stage1_4 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 170 5620432 337059240 = (6786168, 460244822) := by decide +kernel
private theorem ug_w141_7045_stage1_5 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 144 6786168 460244822 = (7347504, 533978946) := by decide +kernel
private theorem ug_w141_7045_stage1_6 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 118 7347504 533978946 = (7430521, 546893397) := by decide +kernel
private theorem ug_w141_7045_stage1_7 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 92 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w141_7045_stage1_8 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 66 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w141_7045_stage1_9 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 40 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w141_7045_stage1_10 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 26 14 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w141_7045_stage1_11 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w141_7045_stage1 rIL_ug_w141_7045_stage1 896 14 0 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w141_7045_stage1 : pluckerUGFast 184 58 58 27 242 40 = (7430521, 546893397) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage1 root_ug_w141_7045_stage1 cm_ug_w141_7045_stage1 rl_ug_w141_7045_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage1_10]
  exact ug_w141_7045_stage1_11
private def cML_other_w141_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w141_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w141_7045_stage1 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_other_w141_7045_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w141_7045_stage1 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_other_w141_7045_stage1 := by decide +kernel
private theorem rl_other_w141_7045_stage1 : buildRInf 8 896 200 1 = rIL_other_w141_7045_stage1 := by decide +kernel
private theorem other_w141_7045_stage1_0 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 274 0 0 = (285061, 3087433) := by decide +kernel
private theorem other_w141_7045_stage1_1 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 248 285061 3087433 = (1950777, 25442421) := by decide +kernel
private theorem other_w141_7045_stage1_2 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 222 1950777 25442421 = (5035222, 88835100) := by decide +kernel
private theorem other_w141_7045_stage1_3 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 196 5035222 88835100 = (7679205, 200134844) := by decide +kernel
private theorem other_w141_7045_stage1_4 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 170 7679205 200134844 = (9720933, 338511680) := by decide +kernel
private theorem other_w141_7045_stage1_5 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 144 9720933 338511680 = (11156965, 472821700) := by decide +kernel
private theorem other_w141_7045_stage1_6 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 118 11156965 472821700 = (11987382, 571579359) := by decide +kernel
private theorem other_w141_7045_stage1_7 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 92 11987382 571579359 = (12264827, 611340743) := by decide +kernel
private theorem other_w141_7045_stage1_8 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 66 12264827 611340743 = (12279611, 613797238) := by decide +kernel
private theorem other_w141_7045_stage1_9 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 40 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w141_7045_stage1_10 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 26 14 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w141_7045_stage1_11 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w141_7045_stage1 rIL_other_w141_7045_stage1 896 14 0 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w141_7045_stage1 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage1 root_other_w141_7045_stage1 cm_other_w141_7045_stage1 rl_other_w141_7045_stage1
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage1_10]
  exact other_w141_7045_stage1_11
theorem w141_7045_stage1 : skewCheck 2031 2100 25000 8 ⟨135,184,58,58,27,40,143⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage1 rank_w141_7045_stage1 other_w141_7045_stage1 ug_w141_7045_stage1 (by decide +kernel)

private theorem stats_w141_7045_stage2 : triStatsFast 180 56 56 26 = (128061, 13259475, 4631535) := by decide +kernel
private theorem rank_w141_7045_stage2_0 : triRankChunk 132 56 56 26 70 111 0 = 461597 := by decide +kernel
private theorem rank_w141_7045_stage2_1 : triRankChunk 132 56 56 26 70 41 461597 = 3736883 := by decide +kernel
private theorem rank_w141_7045_stage2_2 : triRankChunk 132 56 56 26 41 0 3736883 = 4921590 := by decide +kernel
private theorem rank_w141_7045_stage2 : triRankFastB 132 180 56 56 26 = 4921590 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage2_0]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage2_1]
  exact rank_w141_7045_stage2_2
private def cML_ug_w141_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_ug_w141_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796]
private theorem cMF_ug_w141_7045_stage2 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_ug_w141_7045_stage2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_ug_w141_7045_stage2 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_ug_w141_7045_stage2 := by decide +kernel
private theorem rl_ug_w141_7045_stage2 : buildRInf 26 837 200 1 = rIL_ug_w141_7045_stage2 := by decide +kernel
private theorem ug_w141_7045_stage2_0 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 266 0 0 = (247023, 7122513) := by decide +kernel
private theorem ug_w141_7045_stage2_1 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 240 247023 7122513 = (1670211, 51867375) := by decide +kernel
private theorem ug_w141_7045_stage2_2 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 214 1670211 51867375 = (4057969, 152042778) := by decide +kernel
private theorem ug_w141_7045_stage2_3 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 188 4057969 152042778 = (5915032, 277315276) := by decide +kernel
private theorem ug_w141_7045_stage2_4 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 162 5915032 277315276 = (7206283, 397874702) := by decide +kernel
private theorem ug_w141_7045_stage2_5 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 136 7206283 397874702 = (7931723, 484298503) := by decide +kernel
private theorem ug_w141_7045_stage2_6 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 110 7931723 484298503 = (8129765, 512815848) := by decide +kernel
private theorem ug_w141_7045_stage2_7 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 84 8129765 512815848 = (8131229, 513065233) := by decide +kernel
private theorem ug_w141_7045_stage2_8 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 58 8131229 513065233 = (8131229, 513065233) := by decide +kernel
private theorem ug_w141_7045_stage2_9 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 32 8131229 513065233 = (8131229, 513065233) := by decide +kernel
private theorem ug_w141_7045_stage2_10 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 26 6 8131229 513065233 = (8131229, 513065233) := by decide +kernel
private theorem ug_w141_7045_stage2_11 : pluckerChunk 180 56 56 26 236 26 28 cML_ug_w141_7045_stage2 rIL_ug_w141_7045_stage2 837 6 0 8131229 513065233 = (8131229, 513065233) := by decide +kernel
private theorem ug_w141_7045_stage2 : pluckerUGFast 180 56 56 26 236 26 = (8131229, 513065233) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage2 root_ug_w141_7045_stage2 cm_ug_w141_7045_stage2 rl_ug_w141_7045_stage2
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage2_10]
  exact ug_w141_7045_stage2_11
private def cML_other_w141_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_other_w141_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem cMF_other_w141_7045_stage2 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_other_w141_7045_stage2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_other_w141_7045_stage2 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_other_w141_7045_stage2 := by decide +kernel
private theorem rl_other_w141_7045_stage2 : buildRInf 12 837 200 1 = rIL_other_w141_7045_stage2 := by decide +kernel
private theorem other_w141_7045_stage2_0 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 266 0 0 = (271229, 4022773) := by decide +kernel
private theorem other_w141_7045_stage2_1 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 240 271229 4022773 = (1848753, 31514217) := by decide +kernel
private theorem other_w141_7045_stage2_2 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 214 1848753 31514217 = (4569289, 103632964) := by decide +kernel
private theorem other_w141_7045_stage2_3 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 188 4569289 103632964 = (6789398, 216021852) := by decide +kernel
private theorem other_w141_7045_stage2_4 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 162 6789398 216021852 = (8443765, 342573498) := by decide +kernel
private theorem other_w141_7045_stage2_5 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 136 8443765 342573498 = (9532320, 453871880) := by decide +kernel
private theorem other_w141_7045_stage2_6 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 110 9532320 453871880 = (10057464, 520820212) := by decide +kernel
private theorem other_w141_7045_stage2_7 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 84 10057464 520820212 = (10148243, 534537144) := by decide +kernel
private theorem other_w141_7045_stage2_8 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 58 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w141_7045_stage2_9 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 32 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w141_7045_stage2_10 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 26 6 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w141_7045_stage2_11 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w141_7045_stage2 rIL_other_w141_7045_stage2 837 6 0 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w141_7045_stage2 : pluckerUGFast 180 56 56 26 236 12 = (10148243, 534537144) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage2 root_other_w141_7045_stage2 cm_other_w141_7045_stage2 rl_other_w141_7045_stage2
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage2_10]
  exact other_w141_7045_stage2_11
theorem w141_7045_stage2 : skewCheck 2031 2100 25000 12 ⟨132,180,56,56,26,26,131⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage2 rank_w141_7045_stage2 other_w141_7045_stage2 ug_w141_7045_stage2 (by decide +kernel)

private theorem stats_w141_7045_stage3 : triStatsFast 174 55 55 26 = (119475, 11982195, 4245705) := by decide +kernel
private theorem rank_w141_7045_stage3_0 : triRankChunk 128 55 55 26 70 105 0 = 479725 := by decide +kernel
private theorem rank_w141_7045_stage3_1 : triRankChunk 128 55 55 26 70 35 479725 = 3678145 := by decide +kernel
private theorem rank_w141_7045_stage3_2 : triRankChunk 128 55 55 26 35 0 3678145 = 4459755 := by decide +kernel
private theorem rank_w141_7045_stage3 : triRankFastB 128 174 55 55 26 = 4459755 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage3_0]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage3_1]
  exact rank_w141_7045_stage3_2
private def cML_ug_w141_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_ug_w141_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772]
private theorem cMF_ug_w141_7045_stage3 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem root_ug_w141_7045_stage3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_ug_w141_7045_stage3 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_ug_w141_7045_stage3 := by decide +kernel
private theorem rl_ug_w141_7045_stage3 : buildRInf 23 810 200 1 = rIL_ug_w141_7045_stage3 := by decide +kernel
private theorem ug_w141_7045_stage3_0 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 258 0 0 = (241836, 6247548) := by decide +kernel
private theorem ug_w141_7045_stage3_1 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 232 241836 6247548 = (1631952, 45786651) := by decide +kernel
private theorem ug_w141_7045_stage3_2 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 206 1631952 45786651 = (3887499, 134919667) := by decide +kernel
private theorem ug_w141_7045_stage3_3 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 180 3887499 134919667 = (5616473, 247571440) := by decide +kernel
private theorem ug_w141_7045_stage3_4 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 154 5616473 247571440 = (6797887, 355128201) := by decide +kernel
private theorem ug_w141_7045_stage3_5 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 128 6797887 355128201 = (7431780, 429120379) := by decide +kernel
private theorem ug_w141_7045_stage3_6 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 102 7431780 429120379 = (7575629, 449427349) := by decide +kernel
private theorem ug_w141_7045_stage3_7 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 76 7575629 449427349 = (7575783, 449453385) := by decide +kernel
private theorem ug_w141_7045_stage3_8 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 50 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w141_7045_stage3_9 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 26 24 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w141_7045_stage3_10 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w141_7045_stage3 rIL_ug_w141_7045_stage3 810 24 0 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w141_7045_stage3 : pluckerUGFast 174 55 55 26 229 23 = (7575783, 449453385) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage3 root_ug_w141_7045_stage3 cm_ug_w141_7045_stage3 rl_ug_w141_7045_stage3
  rw [show 55 + 229 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_0]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_1]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_2]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_3]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_4]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_5]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_6]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_7]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_8]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage3_9]
  exact ug_w141_7045_stage3_10
private def cML_other_w141_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_other_w141_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796]
private theorem cMF_other_w141_7045_stage3 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem root_other_w141_7045_stage3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_other_w141_7045_stage3 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_other_w141_7045_stage3 := by decide +kernel
private theorem rl_other_w141_7045_stage3 : buildRInf 15 810 200 1 = rIL_other_w141_7045_stage3 := by decide +kernel
private theorem other_w141_7045_stage3_0 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 258 0 0 = (255668, 4559260) := by decide +kernel
private theorem other_w141_7045_stage3_1 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 232 255668 4559260 = (1733976, 34768419) := by decide +kernel
private theorem other_w141_7045_stage3_2 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 206 1733976 34768419 = (4174243, 109671394) := by decide +kernel
private theorem other_w141_7045_stage3_3 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 180 4174243 109671394 = (6099283, 217019999) := by decide +kernel
private theorem other_w141_7045_stage3_4 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 154 6099283 217019999 = (7476763, 329469024) := by decide +kernel
private theorem other_w141_7045_stage3_5 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 128 7476763 329469024 = (8306683, 418545349) := by decide +kernel
private theorem other_w141_7045_stage3_6 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 102 8306683 418545349 = (8606407, 458181655) := by decide +kernel
private theorem other_w141_7045_stage3_7 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 76 8606407 458181655 = (8622563, 460696780) := by decide +kernel
private theorem other_w141_7045_stage3_8 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 50 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w141_7045_stage3_9 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 26 24 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w141_7045_stage3_10 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w141_7045_stage3 rIL_other_w141_7045_stage3 810 24 0 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w141_7045_stage3 : pluckerUGFast 174 55 55 26 229 15 = (8622563, 460696780) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage3 root_other_w141_7045_stage3 cm_other_w141_7045_stage3 rl_other_w141_7045_stage3
  rw [show 55 + 229 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_0]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_1]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_2]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_3]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_4]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_5]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_6]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_7]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_8]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage3_9]
  exact other_w141_7045_stage3_10
theorem w141_7045_stage3 : skewCheck 2031 2100 25000 15 ⟨128,174,55,55,26,23,143⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage3 rank_w141_7045_stage3 other_w141_7045_stage3 ug_w141_7045_stage3 (by decide +kernel)

private theorem stats_w141_7045_stage4 : triStatsFast 187 58 58 26 = (141669, 15232833, 5294376) := by decide +kernel
private theorem rank_w141_7045_stage4_0 : triRankChunk 137 58 58 26 70 118 0 = 465860 := by decide +kernel
private theorem rank_w141_7045_stage4_1 : triRankChunk 137 58 58 26 70 48 465860 = 3882823 := by decide +kernel
private theorem rank_w141_7045_stage4_2 : triRankChunk 137 58 58 26 48 0 3882823 = 5645298 := by decide +kernel
private theorem rank_w141_7045_stage4 : triRankFastB 137 187 58 58 26 = 5645298 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage4_0]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage4_1]
  exact rank_w141_7045_stage4_2
private def cML_ug_w141_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_ug_w141_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883]
private theorem cMF_ug_w141_7045_stage4 : cFastB 58 58 26 245 58 58 = 891 := by decide +kernel
private theorem root_ug_w141_7045_stage4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_ug_w141_7045_stage4 : buildCMid 58 58 26 245 (nmin (187 + 1) 58) 0 = cML_ug_w141_7045_stage4 := by decide +kernel
private theorem rl_ug_w141_7045_stage4 : buildRInf 26 891 200 1 = rIL_ug_w141_7045_stage4 := by decide +kernel
private theorem ug_w141_7045_stage4_0 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 277 0 0 = (259126, 7471246) := by decide +kernel
private theorem ug_w141_7045_stage4_1 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 251 259126 7471246 = (1759482, 54632067) := by decide +kernel
private theorem ug_w141_7045_stage4_2 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 225 1759482 54632067 = (4439355, 163763483) := by decide +kernel
private theorem ug_w141_7045_stage4_3 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 199 4439355 163763483 = (6595626, 305563817) := by decide +kernel
private theorem ug_w141_7045_stage4_4 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 173 6595626 305563817 = (8149581, 448061783) := by decide +kernel
private theorem ug_w141_7045_stage4_5 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 147 8149581 448061783 = (9101220, 559936949) := by decide +kernel
private theorem ug_w141_7045_stage4_6 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 121 9101220 559936949 = (9462698, 611626836) := by decide +kernel
private theorem ug_w141_7045_stage4_7 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 95 9462698 611626836 = (9482739, 614981608) := by decide +kernel
private theorem ug_w141_7045_stage4_8 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 69 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w141_7045_stage4_9 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 43 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w141_7045_stage4_10 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 26 17 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w141_7045_stage4_11 : pluckerChunk 187 58 58 26 245 26 29 cML_ug_w141_7045_stage4 rIL_ug_w141_7045_stage4 891 17 0 9482739 614981608 = (9482739, 614981608) := by decide +kernel
private theorem ug_w141_7045_stage4 : pluckerUGFast 187 58 58 26 245 26 = (9482739, 614981608) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage4 root_ug_w141_7045_stage4 cm_ug_w141_7045_stage4 rl_ug_w141_7045_stage4
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage4_10]
  exact ug_w141_7045_stage4_11
private def cML_other_w141_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_other_w141_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867]
private theorem cMF_other_w141_7045_stage4 : cFastB 58 58 26 245 58 58 = 891 := by decide +kernel
private theorem root_other_w141_7045_stage4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_other_w141_7045_stage4 : buildCMid 58 58 26 245 (nmin (187 + 1) 58) 0 = cML_other_w141_7045_stage4 := by decide +kernel
private theorem rl_other_w141_7045_stage4 : buildRInf 21 891 200 1 = rIL_other_w141_7045_stage4 := by decide +kernel
private theorem other_w141_7045_stage4_0 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 277 0 0 = (267771, 6381486) := by decide +kernel
private theorem other_w141_7045_stage4_1 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 251 267771 6381486 = (1823247, 47490612) := by decide +kernel
private theorem other_w141_7045_stage4_2 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 225 1823247 47490612 = (4621679, 146777169) := by decide +kernel
private theorem other_w141_7045_stage4_3 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 199 4621679 146777169 = (6903114, 284424653) := by decide +kernel
private theorem other_w141_7045_stage4_4 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 173 6903114 284424653 = (8582233, 429278297) := by decide +kernel
private theorem other_w141_7045_stage4_5 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 147 8582233 429278297 = (9659036, 550017669) := by decide +kernel
private theorem other_w141_7045_stage4_6 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 121 9659036 550017669 = (10137619, 615891400) := by decide +kernel
private theorem other_w141_7045_stage4_7 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 95 10137619 615891400 = (10191809, 624650921) := by decide +kernel
private theorem other_w141_7045_stage4_8 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 69 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w141_7045_stage4_9 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 43 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w141_7045_stage4_10 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 26 17 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w141_7045_stage4_11 : pluckerChunk 187 58 58 26 245 21 29 cML_other_w141_7045_stage4 rIL_other_w141_7045_stage4 891 17 0 10191809 624650921 = (10191809, 624650921) := by decide +kernel
private theorem other_w141_7045_stage4 : pluckerUGFast 187 58 58 26 245 21 = (10191809, 624650921) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage4 root_other_w141_7045_stage4 cm_other_w141_7045_stage4 rl_other_w141_7045_stage4
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage4_10]
  exact other_w141_7045_stage4_11
theorem w141_7045_stage4 : skewCheck 2031 2100 25000 21 ⟨137,187,58,58,26,26,186⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage4 rank_w141_7045_stage4 other_w141_7045_stage4 ug_w141_7045_stage4 (by decide +kernel)

private theorem stats_w141_7045_stage5 : triStatsFast 179 54 54 21 = (114444, 11736681, 3918585) := by decide +kernel
private theorem rank_w141_7045_stage5_0 : triRankChunk 131 54 54 21 70 110 0 = 398362 := by decide +kernel
private theorem rank_w141_7045_stage5_1 : triRankChunk 131 54 54 21 70 40 398362 = 3326886 := by decide +kernel
private theorem rank_w141_7045_stage5_2 : triRankChunk 131 54 54 21 40 0 3326886 = 4380029 := by decide +kernel
private theorem rank_w141_7045_stage5 : triRankFastB 131 179 54 54 21 = 4380029 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage5_0]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage5_1]
  exact rank_w141_7045_stage5_2
private def cML_ug_w141_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_ug_w141_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_ug_w141_7045_stage5 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_ug_w141_7045_stage5 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_ug_w141_7045_stage5 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_ug_w141_7045_stage5 := by decide +kernel
private theorem rl_ug_w141_7045_stage5 : buildRInf 22 748 200 1 = rIL_ug_w141_7045_stage5 := by decide +kernel
private theorem ug_w141_7045_stage5_0 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 261 0 0 = (252210, 6263130) := by decide +kernel
private theorem ug_w141_7045_stage5_1 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 235 252210 6263130 = (1698680, 46060139) := by decide +kernel
private theorem ug_w141_7045_stage5_2 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 209 1698680 46060139 = (3891765, 133273531) := by decide +kernel
private theorem ug_w141_7045_stage5_3 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 183 3891765 133273531 = (5588499, 244501453) := by decide +kernel
private theorem ug_w141_7045_stage5_4 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 157 5588499 244501453 = (6779585, 353448551) := by decide +kernel
private theorem ug_w141_7045_stage5_5 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 131 6779585 353448551 = (7465023, 433821073) := by decide +kernel
private theorem ug_w141_7045_stage5_6 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 105 7465023 433821073 = (7669226, 462863567) := by decide +kernel
private theorem ug_w141_7045_stage5_7 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 79 7669226 462863567 = (7672030, 463333341) := by decide +kernel
private theorem ug_w141_7045_stage5_8 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 53 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w141_7045_stage5_9 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 27 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w141_7045_stage5_10 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 26 1 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w141_7045_stage5_11 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w141_7045_stage5 rIL_ug_w141_7045_stage5 748 1 0 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w141_7045_stage5 : pluckerUGFast 179 54 54 21 233 22 = (7672030, 463333341) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage5 root_ug_w141_7045_stage5 cm_ug_w141_7045_stage5 rl_ug_w141_7045_stage5
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage5_10]
  exact ug_w141_7045_stage5_11
private def cML_other_w141_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_other_w141_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem cMF_other_w141_7045_stage5 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_other_w141_7045_stage5 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_other_w141_7045_stage5 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_other_w141_7045_stage5 := by decide +kernel
private theorem rl_other_w141_7045_stage5 : buildRInf 21 748 200 1 = rIL_other_w141_7045_stage5 := by decide +kernel
private theorem other_w141_7045_stage5_0 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 261 0 0 = (253939, 6052094) := by decide +kernel
private theorem other_w141_7045_stage5_1 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 235 253939 6052094 = (1711363, 44691630) := by decide +kernel
private theorem other_w141_7045_stage5_2 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 209 1711363 44691630 = (3924931, 130381012) := by decide +kernel
private theorem other_w141_7045_stage5_3 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 183 3924931 130381012 = (5642543, 241127232) := by decide +kernel
private theorem other_w141_7045_stage5_4 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 157 5642543 241127232 = (6854507, 350678284) := by decide +kernel
private theorem other_w141_7045_stage5_5 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 131 6854507 350678284 = (7560823, 432740451) := by decide +kernel
private theorem other_w141_7045_stage5_6 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 105 7560823 432740451 = (7782226, 464005033) := by decide +kernel
private theorem other_w141_7045_stage5_7 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 79 7782226 464005033 = (7786548, 464722895) := by decide +kernel
private theorem other_w141_7045_stage5_8 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 53 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w141_7045_stage5_9 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 27 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w141_7045_stage5_10 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 26 1 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w141_7045_stage5_11 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w141_7045_stage5 rIL_other_w141_7045_stage5 748 1 0 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w141_7045_stage5 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage5 root_other_w141_7045_stage5 cm_other_w141_7045_stage5 rl_other_w141_7045_stage5
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage5_10]
  exact other_w141_7045_stage5_11
theorem w141_7045_stage5 : skewCheck 2031 2100 25000 21 ⟨131,179,54,54,21,22,203⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage5 rank_w141_7045_stage5 other_w141_7045_stage5 ug_w141_7045_stage5 (by decide +kernel)

private theorem stats_w141_7045_stage6 : triStatsFast 165 50 50 20 = (91791, 8682170, 2919595) := by decide +kernel
private theorem rank_w141_7045_stage6_0 : triRankChunk 121 50 50 20 70 96 0 = 388228 := by decide +kernel
private theorem rank_w141_7045_stage6_1 : triRankChunk 121 50 50 20 70 26 388228 = 2920886 := by decide +kernel
private theorem rank_w141_7045_stage6_2 : triRankChunk 121 50 50 20 26 0 2920886 = 3252462 := by decide +kernel
private theorem rank_w141_7045_stage6 : triRankFastB 121 165 50 50 20 = 3252462 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 70 + 96 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage6_0]
  rw [show 96 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage6_1]
  exact rank_w141_7045_stage6_2
private def cML_ug_w141_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_ug_w141_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630]
private theorem cMF_ug_w141_7045_stage6 : cFastB 50 50 20 215 50 50 = 651 := by decide +kernel
private theorem root_ug_w141_7045_stage6 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_ug_w141_7045_stage6 : buildCMid 50 50 20 215 (nmin (165 + 1) 50) 0 = cML_ug_w141_7045_stage6 := by decide +kernel
private theorem rl_ug_w141_7045_stage6 : buildRInf 17 651 200 1 = rIL_ug_w141_7045_stage6 := by decide +kernel
private theorem ug_w141_7045_stage6_0 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 239 0 0 = (236649, 4693758) := by decide +kernel
private theorem ug_w141_7045_stage6_1 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 213 236649 4693758 = (1574760, 34955976) := by decide +kernel
private theorem ug_w141_7045_stage6_2 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 187 1574760 34955976 = (3320650, 100616856) := by decide +kernel
private theorem ug_w141_7045_stage6_3 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 161 3320650 100616856 = (4627215, 183539696) := by decide +kernel
private theorem ug_w141_7045_stage6_4 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 135 4627215 183539696 = (5493704, 260911224) := by decide +kernel
private theorem ug_w141_7045_stage6_5 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 109 5493704 260911224 = (5920373, 309876144) := by decide +kernel
private theorem ug_w141_7045_stage6_6 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 83 5920373 309876144 = (5986845, 319067208) := by decide +kernel
private theorem ug_w141_7045_stage6_7 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 57 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem ug_w141_7045_stage6_8 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 31 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem ug_w141_7045_stage6_9 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 26 5 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem ug_w141_7045_stage6_10 : pluckerChunk 165 50 50 20 215 17 25 cML_ug_w141_7045_stage6 rIL_ug_w141_7045_stage6 651 5 0 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem ug_w141_7045_stage6 : pluckerUGFast 165 50 50 20 215 17 = (5986845, 319067208) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage6 root_ug_w141_7045_stage6 cm_ug_w141_7045_stage6 rl_ug_w141_7045_stage6
  rw [show 50 + 215 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage6_9]
  exact ug_w141_7045_stage6_10
private def cML_other_w141_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_other_w141_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem cMF_other_w141_7045_stage6 : cFastB 50 50 20 215 50 50 = 651 := by decide +kernel
private theorem root_other_w141_7045_stage6 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem cm_other_w141_7045_stage6 : buildCMid 50 50 20 215 (nmin (165 + 1) 50) 0 = cML_other_w141_7045_stage6 := by decide +kernel
private theorem rl_other_w141_7045_stage6 : buildRInf 20 651 200 1 = rIL_other_w141_7045_stage6 := by decide +kernel
private theorem other_w141_7045_stage6_0 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 239 0 0 = (231462, 5285370) := by decide +kernel
private theorem other_w141_7045_stage6_1 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 213 231462 5285370 = (1536903, 38733755) := by decide +kernel
private theorem other_w141_7045_stage6_2 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 187 1536903 38733755 = (3226932, 107879736) := by decide +kernel
private theorem other_w141_7045_stage6_3 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 161 3226932 107879736 = (4476999, 191410274) := by decide +kernel
private theorem other_w141_7045_stage6_4 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 135 4476999 191410274 = (5286990, 266451604) := by decide +kernel
private theorem other_w141_7045_stage6_5 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 109 5286990 266451604 = (5657820, 310228027) := by decide +kernel
private theorem other_w141_7045_stage6_6 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 83 5657820 310228027 = (5699220, 316082641) := by decide +kernel
private theorem other_w141_7045_stage6_7 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 57 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem other_w141_7045_stage6_8 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 31 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem other_w141_7045_stage6_9 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 26 5 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem other_w141_7045_stage6_10 : pluckerChunk 165 50 50 20 215 20 25 cML_other_w141_7045_stage6 rIL_other_w141_7045_stage6 651 5 0 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem other_w141_7045_stage6 : pluckerUGFast 165 50 50 20 215 20 = (5699220, 316082641) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage6 root_other_w141_7045_stage6 cm_other_w141_7045_stage6 rl_other_w141_7045_stage6
  rw [show 50 + 215 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage6_9]
  exact other_w141_7045_stage6_10
theorem w141_7045_stage6 : skewCheck 2031 2100 25000 20 ⟨121,165,50,50,20,17,179⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage6 rank_w141_7045_stage6 other_w141_7045_stage6 ug_w141_7045_stage6 (by decide +kernel)

private theorem stats_w141_7045_stage7 : triStatsFast 156 48 48 19 = (79800, 7149550, 2431510) := by decide +kernel
private theorem rank_w141_7045_stage7_0 : triRankChunk 114 48 48 19 70 87 0 = 379647 := by decide +kernel
private theorem rank_w141_7045_stage7_1 : triRankChunk 114 48 48 19 70 17 379647 = 2546973 := by decide +kernel
private theorem rank_w141_7045_stage7_2 : triRankChunk 114 48 48 19 17 0 2546973 = 2645811 := by decide +kernel
private theorem rank_w141_7045_stage7 : triRankFastB 114 156 48 48 19 = 2645811 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage7_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage7_1]
  exact rank_w141_7045_stage7_2
private def cML_ug_w141_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_ug_w141_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem cMF_ug_w141_7045_stage7 : cFastB 48 48 19 204 48 48 = 600 := by decide +kernel
private theorem root_ug_w141_7045_stage7 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_ug_w141_7045_stage7 : buildCMid 48 48 19 204 (nmin (156 + 1) 48) 0 = cML_ug_w141_7045_stage7 := by decide +kernel
private theorem rl_ug_w141_7045_stage7 : buildRInf 15 600 200 1 = rIL_ug_w141_7045_stage7 := by decide +kernel
private theorem ug_w141_7045_stage7_0 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 226 0 0 = (224546, 4004860) := by decide +kernel
private theorem ug_w141_7045_stage7_1 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 200 224546 4004860 = (1465440, 29891042) := by decide +kernel
private theorem ug_w141_7045_stage7_2 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 174 1465440 29891042 = (2956311, 85251517) := by decide +kernel
private theorem ug_w141_7045_stage7_3 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 148 2956311 85251517 = (4042201, 153624757) := by decide +kernel
private theorem ug_w141_7045_stage7_4 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 122 4042201 153624757 = (4722491, 213973877) := by decide +kernel
private theorem ug_w141_7045_stage7_5 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 96 4722491 213973877 = (5000345, 245582993) := by decide +kernel
private theorem ug_w141_7045_stage7_6 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 70 5000345 245582993 = (5019961, 248265625) := by decide +kernel
private theorem ug_w141_7045_stage7_7 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 44 5019961 248265625 = (5019961, 248265625) := by decide +kernel
private theorem ug_w141_7045_stage7_8 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 26 18 5019961 248265625 = (5019961, 248265625) := by decide +kernel
private theorem ug_w141_7045_stage7_9 : pluckerChunk 156 48 48 19 204 15 24 cML_ug_w141_7045_stage7 rIL_ug_w141_7045_stage7 600 18 0 5019961 248265625 = (5019961, 248265625) := by decide +kernel
private theorem ug_w141_7045_stage7 : pluckerUGFast 156 48 48 19 204 15 = (5019961, 248265625) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage7 root_ug_w141_7045_stage7 cm_ug_w141_7045_stage7 rl_ug_w141_7045_stage7
  rw [show 48 + 204 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_0]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_1]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_2]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_3]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_4]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_5]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_6]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_7]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage7_8]
  exact ug_w141_7045_stage7_9
private def cML_other_w141_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_other_w141_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_other_w141_7045_stage7 : cFastB 48 48 19 204 48 48 = 600 := by decide +kernel
private theorem root_other_w141_7045_stage7 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_other_w141_7045_stage7 : buildCMid 48 48 19 204 (nmin (156 + 1) 48) 0 = cML_other_w141_7045_stage7 := by decide +kernel
private theorem rl_other_w141_7045_stage7 : buildRInf 19 600 200 1 = rIL_other_w141_7045_stage7 := by decide +kernel
private theorem other_w141_7045_stage7_0 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 226 0 0 = (217630, 4752180) := by decide +kernel
private theorem other_w141_7045_stage7_1 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 200 217630 4752180 = (1415459, 34564829) := by decide +kernel
private theorem other_w141_7045_stage7_2 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 174 1415459 34564829 = (2836186, 93724031) := by decide +kernel
private theorem other_w141_7045_stage7_3 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 148 2836186 93724031 = (3851356, 162269391) := by decide +kernel
private theorem other_w141_7045_stage7_4 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 122 3851356 162269391 = (4460926, 219113191) := by decide +kernel
private theorem other_w141_7045_stage7_5 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 96 4460926 219113191 = (4673041, 244161616) := by decide +kernel
private theorem other_w141_7045_stage7_6 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 70 4673041 244161616 = (4679221, 245038280) := by decide +kernel
private theorem other_w141_7045_stage7_7 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 44 4679221 245038280 = (4679221, 245038280) := by decide +kernel
private theorem other_w141_7045_stage7_8 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 26 18 4679221 245038280 = (4679221, 245038280) := by decide +kernel
private theorem other_w141_7045_stage7_9 : pluckerChunk 156 48 48 19 204 19 24 cML_other_w141_7045_stage7 rIL_other_w141_7045_stage7 600 18 0 4679221 245038280 = (4679221, 245038280) := by decide +kernel
private theorem other_w141_7045_stage7 : pluckerUGFast 156 48 48 19 204 19 = (4679221, 245038280) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage7 root_other_w141_7045_stage7 cm_other_w141_7045_stage7 rl_other_w141_7045_stage7
  rw [show 48 + 204 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_0]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_1]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_2]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_3]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_4]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_5]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_6]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_7]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage7_8]
  exact other_w141_7045_stage7_9
theorem w141_7045_stage7 : skewCheck 2031 2100 25000 19 ⟨114,156,48,48,19,15,174⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage7 rank_w141_7045_stage7 other_w141_7045_stage7 ug_w141_7045_stage7 (by decide +kernel)

private theorem stats_w141_7045_stage8 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem rank_w141_7045_stage8_0 : triRankChunk 109 45 45 18 70 80 0 = 352560 := by decide +kernel
private theorem rank_w141_7045_stage8_1 : triRankChunk 109 45 45 18 70 10 352560 = 2138544 := by decide +kernel
private theorem rank_w141_7045_stage8_2 : triRankChunk 109 45 45 18 10 0 2138544 = 2161039 := by decide +kernel
private theorem rank_w141_7045_stage8 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage8_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage8_1]
  exact rank_w141_7045_stage8_2
private def cML_ug_w141_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_ug_w141_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem cMF_ug_w141_7045_stage8 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_ug_w141_7045_stage8 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_ug_w141_7045_stage8 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_ug_w141_7045_stage8 := by decide +kernel
private theorem rl_ug_w141_7045_stage8 : buildRInf 13 532 200 1 = rIL_ug_w141_7045_stage8 := by decide +kernel
private theorem ug_w141_7045_stage8_0 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 213 0 0 = (215901, 3419058) := by decide +kernel
private theorem ug_w141_7045_stage8_1 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 187 215901 3419058 = (1360114, 25599477) := by decide +kernel
private theorem ug_w141_7045_stage8_2 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 161 1360114 25599477 = (2600690, 72038597) := by decide +kernel
private theorem ug_w141_7045_stage8_3 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 135 2600690 72038597 = (3481934, 127775005) := by decide +kernel
private theorem ug_w141_7045_stage8_4 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 109 3481934 127775005 = (4003546, 174132589) := by decide +kernel
private theorem ug_w141_7045_stage8_5 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 83 4003546 174132589 = (4175456, 193608497) := by decide +kernel
private theorem ug_w141_7045_stage8_6 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 57 4175456 193608497 = (4179631, 194177994) := by decide +kernel
private theorem ug_w141_7045_stage8_7 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 31 4179631 194177994 = (4179631, 194177994) := by decide +kernel
private theorem ug_w141_7045_stage8_8 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 26 5 4179631 194177994 = (4179631, 194177994) := by decide +kernel
private theorem ug_w141_7045_stage8_9 : pluckerChunk 149 45 45 18 194 13 23 cML_ug_w141_7045_stage8 rIL_ug_w141_7045_stage8 532 5 0 4179631 194177994 = (4179631, 194177994) := by decide +kernel
private theorem ug_w141_7045_stage8 : pluckerUGFast 149 45 45 18 194 13 = (4179631, 194177994) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage8 root_ug_w141_7045_stage8 cm_ug_w141_7045_stage8 rl_ug_w141_7045_stage8
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage8_8]
  exact ug_w141_7045_stage8_9
private def cML_other_w141_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_other_w141_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_other_w141_7045_stage8 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem root_other_w141_7045_stage8 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem cm_other_w141_7045_stage8 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_other_w141_7045_stage8 := by decide +kernel
private theorem rl_other_w141_7045_stage8 : buildRInf 18 532 200 1 = rIL_other_w141_7045_stage8 := by decide +kernel
private theorem other_w141_7045_stage8_0 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 213 0 0 = (207256, 4318628) := by decide +kernel
private theorem other_w141_7045_stage8_1 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 187 207256 4318628 = (1298832, 31047040) := by decide +kernel
private theorem other_w141_7045_stage8_2 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 161 1298832 31047040 = (2460017, 81204676) := by decide +kernel
private theorem other_w141_7045_stage8_3 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 135 2460017 81204676 = (3261571, 136540398) := by decide +kernel
private theorem other_w141_7045_stage8_4 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 109 3261571 136540398 = (3703493, 178353395) := by decide +kernel
private theorem other_w141_7045_stage8_5 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 83 3703493 178353395 = (3810127, 190983224) := by decide +kernel
private theorem other_w141_7045_stage8_6 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 57 3810127 190983224 = (3810222, 190996991) := by decide +kernel
private theorem other_w141_7045_stage8_7 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 31 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem other_w141_7045_stage8_8 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 26 5 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem other_w141_7045_stage8_9 : pluckerChunk 149 45 45 18 194 18 23 cML_other_w141_7045_stage8 rIL_other_w141_7045_stage8 532 5 0 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem other_w141_7045_stage8 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage8 root_other_w141_7045_stage8 cm_other_w141_7045_stage8 rl_other_w141_7045_stage8
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage8_8]
  exact other_w141_7045_stage8_9
theorem w141_7045_stage8 : skewCheck 2031 2100 25000 18 ⟨109,149,45,45,18,13,167⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage8 rank_w141_7045_stage8 other_w141_7045_stage8 ug_w141_7045_stage8 (by decide +kernel)

private theorem stats_w141_7045_stage9 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem rank_w141_7045_stage9_0 : triRankChunk 93 38 38 15 70 58 0 = 305906 := by decide +kernel
private theorem rank_w141_7045_stage9_1 : triRankChunk 93 38 38 15 58 0 305906 = 1142870 := by decide +kernel
private theorem rank_w141_7045_stage9 : triRankFastB 93 127 38 38 15 = 1142870 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage9_0]
  exact rank_w141_7045_stage9_1
private def cML_ug_w141_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_ug_w141_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371]
private theorem cMF_ug_w141_7045_stage9 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_ug_w141_7045_stage9 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_ug_w141_7045_stage9 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_ug_w141_7045_stage9 := by decide +kernel
private theorem rl_ug_w141_7045_stage9 : buildRInf 9 384 200 1 = rIL_ug_w141_7045_stage9 := by decide +kernel
private theorem ug_w141_7045_stage9_0 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 26 177 0 0 = (184779, 2187786) := by decide +kernel
private theorem ug_w141_7045_stage9_1 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 26 151 184779 2187786 = (995004, 16253358) := by decide +kernel
private theorem ug_w141_7045_stage9_2 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 26 125 995004 16253358 = (1688939, 43230108) := by decide +kernel
private theorem ug_w141_7045_stage9_3 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 26 99 1688939 43230108 = (2123295, 71247578) := by decide +kernel
private theorem ug_w141_7045_stage9_4 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 26 73 2123295 71247578 = (2299362, 86935154) := by decide +kernel
private theorem ug_w141_7045_stage9_5 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 26 47 2299362 86935154 = (2310156, 88130808) := by decide +kernel
private theorem ug_w141_7045_stage9_6 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 26 21 2310156 88130808 = (2310156, 88130808) := by decide +kernel
private theorem ug_w141_7045_stage9_7 : pluckerChunk 127 38 38 15 165 9 19 cML_ug_w141_7045_stage9 rIL_ug_w141_7045_stage9 384 21 0 2310156 88130808 = (2310156, 88130808) := by decide +kernel
private theorem ug_w141_7045_stage9 : pluckerUGFast 127 38 38 15 165 9 = (2310156, 88130808) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage9 root_ug_w141_7045_stage9 cm_ug_w141_7045_stage9 rl_ug_w141_7045_stage9
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage9_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage9_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage9_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage9_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage9_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage9_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage9_6]
  exact ug_w141_7045_stage9_7
private def cML_other_w141_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_other_w141_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_other_w141_7045_stage9 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem root_other_w141_7045_stage9 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_other_w141_7045_stage9 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_other_w141_7045_stage9 := by decide +kernel
private theorem rl_other_w141_7045_stage9 : buildRInf 15 384 200 1 = rIL_other_w141_7045_stage9 := by decide +kernel
private theorem other_w141_7045_stage9_0 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 26 177 0 0 = (174405, 3111660) := by decide +kernel
private theorem other_w141_7045_stage9_1 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 26 151 174405 3111660 = (928047, 21042466) := by decide +kernel
private theorem other_w141_7045_stage9_2 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 26 125 928047 21042466 = (1549707, 49724054) := by decide +kernel
private theorem other_w141_7045_stage9_3 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 26 99 1549707 49724054 = (1911783, 75688122) := by decide +kernel
private theorem other_w141_7045_stage9_4 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 26 73 1911783 75688122 = (2020835, 86115400) := by decide +kernel
private theorem other_w141_7045_stage9_5 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 26 47 2020835 86115400 = (2021589, 86205349) := by decide +kernel
private theorem other_w141_7045_stage9_6 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 26 21 2021589 86205349 = (2021589, 86205349) := by decide +kernel
private theorem other_w141_7045_stage9_7 : pluckerChunk 127 38 38 15 165 15 19 cML_other_w141_7045_stage9 rIL_other_w141_7045_stage9 384 21 0 2021589 86205349 = (2021589, 86205349) := by decide +kernel
private theorem other_w141_7045_stage9 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage9 root_other_w141_7045_stage9 cm_other_w141_7045_stage9 rl_other_w141_7045_stage9
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage9_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage9_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage9_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage9_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage9_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage9_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage9_6]
  exact other_w141_7045_stage9_7
theorem w141_7045_stage9 : skewCheck 2031 2100 25000 15 ⟨93,127,38,38,15,9,169⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage9 rank_w141_7045_stage9 other_w141_7045_stage9 ug_w141_7045_stage9 (by decide +kernel)

private theorem stats_w141_7045_stage10 : triStatsFast 128 40 40 19 = (47960, 3532870, 1237510) := by decide +kernel
private theorem rank_w141_7045_stage10_0 : triRankChunk 94 40 40 19 70 59 0 = 357780 := by decide +kernel
private theorem rank_w141_7045_stage10_1 : triRankChunk 94 40 40 19 59 0 357780 = 1317771 := by decide +kernel
private theorem rank_w141_7045_stage10 : triRankFastB 94 128 40 40 19 = 1317771 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage10_0]
  exact rank_w141_7045_stage10_1
private def cML_ug_w141_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_ug_w141_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422]
private theorem cMF_ug_w141_7045_stage10 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem root_ug_w141_7045_stage10 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem cm_ug_w141_7045_stage10 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_ug_w141_7045_stage10 := by decide +kernel
private theorem rl_ug_w141_7045_stage10 : buildRInf 7 440 200 1 = rIL_ug_w141_7045_stage10 := by decide +kernel
private theorem ug_w141_7045_stage10_0 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 182 0 0 = (189966, 1869132) := by decide +kernel
private theorem ug_w141_7045_stage10_1 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 156 189966 1869132 = (1104364, 14861816) := by decide +kernel
private theorem ug_w141_7045_stage10_2 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 130 1104364 14861816 = (1961486, 43516902) := by decide +kernel
private theorem ug_w141_7045_stage10_3 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 104 1961486 43516902 = (2521760, 76576708) := by decide +kernel
private theorem ug_w141_7045_stage10_4 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 78 2521760 76576708 = (2785004, 98655665) := by decide +kernel
private theorem ug_w141_7045_stage10_5 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 52 2785004 98655665 = (2819742, 102327611) := by decide +kernel
private theorem ug_w141_7045_stage10_6 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 26 2819742 102327611 = (2819742, 102327611) := by decide +kernel
private theorem ug_w141_7045_stage10_7 : pluckerChunk 128 40 40 19 168 7 20 cML_ug_w141_7045_stage10 rIL_ug_w141_7045_stage10 440 26 0 2819742 102327611 = (2819742, 102327611) := by decide +kernel
private theorem ug_w141_7045_stage10 : pluckerUGFast 128 40 40 19 168 7 = (2819742, 102327611) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage10 root_ug_w141_7045_stage10 cm_ug_w141_7045_stage10 rl_ug_w141_7045_stage10
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage10_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage10_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage10_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage10_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage10_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage10_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage10_6]
  exact ug_w141_7045_stage10_7
private def cML_other_w141_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_other_w141_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422]
private theorem cMF_other_w141_7045_stage10 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem root_other_w141_7045_stage10 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem cm_other_w141_7045_stage10 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_other_w141_7045_stage10 := by decide +kernel
private theorem rl_other_w141_7045_stage10 : buildRInf 19 440 200 1 = rIL_other_w141_7045_stage10 := by decide +kernel
private theorem other_w141_7045_stage10_0 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 182 0 0 = (169218, 3696132) := by decide +kernel
private theorem other_w141_7045_stage10_1 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 156 169218 3696132 = (962416, 25041496) := by decide +kernel
private theorem other_w141_7045_stage10_2 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 130 962416 25041496 = (1650948, 58235982) := by decide +kernel
private theorem other_w141_7045_stage10_3 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 104 1650948 58235982 = (2042040, 87079732) := by decide +kernel
private theorem other_w141_7045_stage10_4 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 78 2042040 87079732 = (2147847, 97388068) := by decide +kernel
private theorem other_w141_7045_stage10_5 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 52 2147847 97388068 = (2148079, 97416500) := by decide +kernel
private theorem other_w141_7045_stage10_6 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 26 2148079 97416500 = (2148079, 97416500) := by decide +kernel
private theorem other_w141_7045_stage10_7 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w141_7045_stage10 rIL_other_w141_7045_stage10 440 26 0 2148079 97416500 = (2148079, 97416500) := by decide +kernel
private theorem other_w141_7045_stage10 : pluckerUGFast 128 40 40 19 168 19 = (2148079, 97416500) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage10 root_other_w141_7045_stage10 cm_other_w141_7045_stage10 rl_other_w141_7045_stage10
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage10_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage10_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage10_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage10_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage10_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage10_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage10_6]
  exact other_w141_7045_stage10_7
theorem w141_7045_stage10 : skewCheck 2031 2100 25000 19 ⟨94,128,40,40,19,7,149⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage10 rank_w141_7045_stage10 other_w141_7045_stage10 ug_w141_7045_stage10 (by decide +kernel)

private theorem stats_w141_7045_stage11 : triStatsFast 121 37 37 17 = (39123, 2716812, 931995) := by decide +kernel
private theorem rank_w141_7045_stage11_0 : triRankChunk 89 37 37 17 70 52 0 = 325410 := by decide +kernel
private theorem rank_w141_7045_stage11_1 : triRankChunk 89 37 37 17 52 0 325410 = 1024395 := by decide +kernel
private theorem rank_w141_7045_stage11 : triRankFastB 89 121 37 37 17 = 1024395 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage11_0]
  exact rank_w141_7045_stage11_1
private def cML_ug_w141_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_ug_w141_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357]
private theorem cMF_ug_w141_7045_stage11 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_ug_w141_7045_stage11 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_ug_w141_7045_stage11 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_ug_w141_7045_stage11 := by decide +kernel
private theorem rl_ug_w141_7045_stage11 : buildRInf 6 378 200 1 = rIL_ug_w141_7045_stage11 := by decide +kernel
private theorem ug_w141_7045_stage11_0 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 26 169 0 0 = (179592, 1587732) := by decide +kernel
private theorem ug_w141_7045_stage11_1 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 26 143 179592 1587732 = (963659, 12652976) := by decide +kernel
private theorem ug_w141_7045_stage11_2 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 26 117 963659 12652976 = (1630567, 35920283) := by decide +kernel
private theorem ug_w141_7045_stage11_3 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 26 91 1630567 35920283 = (2042069, 60774476) := by decide +kernel
private theorem ug_w141_7045_stage11_4 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 26 65 2042069 60774476 = (2200997, 74222623) := by decide +kernel
private theorem ug_w141_7045_stage11_5 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 26 39 2200997 74222623 = (2209768, 75149793) := by decide +kernel
private theorem ug_w141_7045_stage11_6 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 26 13 2209768 75149793 = (2209768, 75149793) := by decide +kernel
private theorem ug_w141_7045_stage11_7 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w141_7045_stage11 rIL_ug_w141_7045_stage11 378 13 0 2209768 75149793 = (2209768, 75149793) := by decide +kernel
private theorem ug_w141_7045_stage11 : pluckerUGFast 121 37 37 17 158 6 = (2209768, 75149793) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage11 root_ug_w141_7045_stage11 cm_ug_w141_7045_stage11 rl_ug_w141_7045_stage11
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage11_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage11_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage11_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage11_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage11_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage11_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage11_6]
  exact ug_w141_7045_stage11_7
private def cML_other_w141_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_other_w141_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353]
private theorem cMF_other_w141_7045_stage11 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_other_w141_7045_stage11 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_other_w141_7045_stage11 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_other_w141_7045_stage11 := by decide +kernel
private theorem rl_other_w141_7045_stage11 : buildRInf 17 378 200 1 = rIL_other_w141_7045_stage11 := by decide +kernel
private theorem other_w141_7045_stage11_0 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 26 169 0 0 = (160573, 3186406) := by decide +kernel
private theorem other_w141_7045_stage11_1 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 26 143 160573 3186406 = (839707, 20905919) := by decide +kernel
private theorem other_w141_7045_stage11_2 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 26 117 839707 20905919 = (1370575, 46793196) := by decide +kernel
private theorem other_w141_7045_stage11_3 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 26 91 1370575 46793196 = (1645915, 67194723) := by decide +kernel
private theorem other_w141_7045_stage11_4 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 26 65 1645915 67194723 = (1693937, 71827614) := by decide +kernel
private theorem other_w141_7045_stage11_5 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 26 39 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem other_w141_7045_stage11_6 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 26 13 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem other_w141_7045_stage11_7 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w141_7045_stage11 rIL_other_w141_7045_stage11 378 13 0 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem other_w141_7045_stage11 : pluckerUGFast 121 37 37 17 158 17 = (1693937, 71827614) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage11 root_other_w141_7045_stage11 cm_other_w141_7045_stage11 rl_other_w141_7045_stage11
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage11_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage11_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage11_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage11_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage11_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage11_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage11_6]
  exact other_w141_7045_stage11_7
theorem w141_7045_stage11 : skewCheck 2031 2100 25000 17 ⟨89,121,37,37,17,6,145⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage11 rank_w141_7045_stage11 other_w141_7045_stage11 ug_w141_7045_stage11 (by decide +kernel)

private theorem stats_w141_7045_stage12 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w141_7045_stage12_0 : triRankChunk 85 35 35 15 70 47 0 = 296726 := by decide +kernel
private theorem rank_w141_7045_stage12_1 : triRankChunk 85 35 35 15 47 0 296726 = 834270 := by decide +kernel
private theorem rank_w141_7045_stage12 : triRankFastB 85 116 35 35 15 = 834270 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage12_0]
  exact rank_w141_7045_stage12_1
private def cML_ug_w141_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_ug_w141_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317]
private theorem cMF_ug_w141_7045_stage12 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_ug_w141_7045_stage12 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_ug_w141_7045_stage12 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_ug_w141_7045_stage12 := by decide +kernel
private theorem rl_ug_w141_7045_stage12 : buildRInf 6 336 200 1 = rIL_ug_w141_7045_stage12 := by decide +kernel
private theorem ug_w141_7045_stage12_0 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 26 160 0 0 = (170947, 1511537) := by decide +kernel
private theorem ug_w141_7045_stage12_1 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 26 134 170947 1511537 = (852622, 11743346) := by decide +kernel
private theorem ug_w141_7045_stage12_2 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 26 108 852622 11743346 = (1390817, 31695409) := by decide +kernel
private theorem ug_w141_7045_stage12_3 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 26 82 1390817 31695409 = (1701881, 51128017) := by decide +kernel
private theorem ug_w141_7045_stage12_4 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 26 56 1701881 51128017 = (1794444, 59077283) := by decide +kernel
private theorem ug_w141_7045_stage12_5 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 26 30 1794444 59077283 = (1795497, 59190610) := by decide +kernel
private theorem ug_w141_7045_stage12_6 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 26 4 1795497 59190610 = (1795497, 59190610) := by decide +kernel
private theorem ug_w141_7045_stage12_7 : pluckerChunk 116 35 35 15 151 6 18 cML_ug_w141_7045_stage12 rIL_ug_w141_7045_stage12 336 4 0 1795497 59190610 = (1795497, 59190610) := by decide +kernel
private theorem ug_w141_7045_stage12 : pluckerUGFast 116 35 35 15 151 6 = (1795497, 59190610) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage12 root_ug_w141_7045_stage12 cm_ug_w141_7045_stage12 rl_ug_w141_7045_stage12
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage12_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage12_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage12_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage12_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage12_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage12_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage12_6]
  exact ug_w141_7045_stage12_7
private def cML_other_w141_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_other_w141_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w141_7045_stage12 : cFastB 35 35 15 151 35 35 = 336 := by decide +kernel
private theorem root_other_w141_7045_stage12 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_other_w141_7045_stage12 : buildCMid 35 35 15 151 (nmin (116 + 1) 35) 0 = cML_other_w141_7045_stage12 := by decide +kernel
private theorem rl_other_w141_7045_stage12 : buildRInf 15 336 200 1 = rIL_other_w141_7045_stage12 := by decide +kernel
private theorem other_w141_7045_stage12_0 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 26 160 0 0 = (155386, 2772860) := by decide +kernel
private theorem other_w141_7045_stage12_1 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 26 134 155386 2772860 = (755992, 17790913) := by decide +kernel
private theorem other_w141_7045_stage12_2 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 26 108 755992 17790913 = (1194586, 39057561) := by decide +kernel
private theorem other_w141_7045_stage12_3 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 26 82 1194586 39057561 = (1406049, 54625843) := by decide +kernel
private theorem other_w141_7045_stage12_4 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 26 56 1406049 54625843 = (1431502, 57053578) := by decide +kernel
private theorem other_w141_7045_stage12_5 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 26 30 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w141_7045_stage12_6 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 26 4 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w141_7045_stage12_7 : pluckerChunk 116 35 35 15 151 15 18 cML_other_w141_7045_stage12 rIL_other_w141_7045_stage12 336 4 0 1431502 57053578 = (1431502, 57053578) := by decide +kernel
private theorem other_w141_7045_stage12 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage12 root_other_w141_7045_stage12 cm_other_w141_7045_stage12 rl_other_w141_7045_stage12
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage12_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage12_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage12_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage12_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage12_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage12_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage12_6]
  exact other_w141_7045_stage12_7
theorem w141_7045_stage12 : skewCheck 2031 2100 25000 15 ⟨85,116,35,35,15,6,151⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage12 rank_w141_7045_stage12 other_w141_7045_stage12 ug_w141_7045_stage12 (by decide +kernel)

private theorem stats_w141_7045_stage13 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem rank_w141_7045_stage13_0 : triRankChunk 82 34 34 15 70 43 0 = 292630 := by decide +kernel
private theorem rank_w141_7045_stage13_1 : triRankChunk 82 34 34 15 43 0 292630 = 738150 := by decide +kernel
private theorem rank_w141_7045_stage13 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage13_0]
  exact rank_w141_7045_stage13_1
private def cML_ug_w141_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_ug_w141_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316]
private theorem cMF_ug_w141_7045_stage13 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_ug_w141_7045_stage13 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_ug_w141_7045_stage13 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_ug_w141_7045_stage13 := by decide +kernel
private theorem rl_ug_w141_7045_stage13 : buildRInf 5 320 200 1 = rIL_ug_w141_7045_stage13 := by decide +kernel
private theorem ug_w141_7045_stage13_0 : pluckerChunk 112 34 34 15 146 5 17 cML_ug_w141_7045_stage13 rIL_ug_w141_7045_stage13 320 26 154 0 0 = (165760, 1300060) := by decide +kernel
private theorem ug_w141_7045_stage13_1 : pluckerChunk 112 34 34 15 146 5 17 cML_ug_w141_7045_stage13 rIL_ug_w141_7045_stage13 320 26 128 165760 1300060 = (802378, 10330640) := by decide +kernel
private theorem ug_w141_7045_stage13_2 : pluckerChunk 112 34 34 15 146 5 17 cML_ug_w141_7045_stage13 rIL_ug_w141_7045_stage13 320 26 102 802378 10330640 = (1291425, 28091443) := by decide +kernel
private theorem ug_w141_7045_stage13_3 : pluckerChunk 112 34 34 15 146 5 17 cML_ug_w141_7045_stage13 rIL_ug_w141_7045_stage13 320 26 76 1291425 28091443 = (1564165, 44891603) := by decide +kernel
private theorem ug_w141_7045_stage13_4 : pluckerChunk 112 34 34 15 146 5 17 cML_ug_w141_7045_stage13 rIL_ug_w141_7045_stage13 320 26 50 1564165 44891603 = (1634199, 50806051) := by decide +kernel
private theorem ug_w141_7045_stage13_5 : pluckerChunk 112 34 34 15 146 5 17 cML_ug_w141_7045_stage13 rIL_ug_w141_7045_stage13 320 26 24 1634199 50806051 = (1634425, 50830185) := by decide +kernel
private theorem ug_w141_7045_stage13_6 : pluckerChunk 112 34 34 15 146 5 17 cML_ug_w141_7045_stage13 rIL_ug_w141_7045_stage13 320 24 0 1634425 50830185 = (1634425, 50830185) := by decide +kernel
private theorem ug_w141_7045_stage13 : pluckerUGFast 112 34 34 15 146 5 = (1634425, 50830185) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage13 root_ug_w141_7045_stage13 cm_ug_w141_7045_stage13 rl_ug_w141_7045_stage13
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage13_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage13_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage13_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage13_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage13_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage13_5]
  exact ug_w141_7045_stage13_6
private def cML_other_w141_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_other_w141_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem cMF_other_w141_7045_stage13 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem root_other_w141_7045_stage13 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_other_w141_7045_stage13 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_other_w141_7045_stage13 := by decide +kernel
private theorem rl_other_w141_7045_stage13 : buildRInf 15 320 200 1 = rIL_other_w141_7045_stage13 := by decide +kernel
private theorem other_w141_7045_stage13_0 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w141_7045_stage13 rIL_other_w141_7045_stage13 320 26 154 0 0 = (148470, 2649660) := by decide +kernel
private theorem other_w141_7045_stage13_1 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w141_7045_stage13 rIL_other_w141_7045_stage13 320 26 128 148470 2649660 = (696600, 16601437) := by decide +kernel
private theorem other_w141_7045_stage13_2 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w141_7045_stage13 rIL_other_w141_7045_stage13 320 26 102 696600 16601437 = (1077994, 35386775) := by decide +kernel
private theorem other_w141_7045_stage13_3 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w141_7045_stage13 rIL_other_w141_7045_stage13 320 26 76 1077994 35386775 = (1243218, 47625568) := by decide +kernel
private theorem other_w141_7045_stage13_4 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w141_7045_stage13 rIL_other_w141_7045_stage13 320 26 50 1243218 47625568 = (1254474, 48700820) := by decide +kernel
private theorem other_w141_7045_stage13_5 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w141_7045_stage13 rIL_other_w141_7045_stage13 320 26 24 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w141_7045_stage13_6 : pluckerChunk 112 34 34 15 146 15 17 cML_other_w141_7045_stage13 rIL_other_w141_7045_stage13 320 24 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem other_w141_7045_stage13 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage13 root_other_w141_7045_stage13 cm_other_w141_7045_stage13 rl_other_w141_7045_stage13
  rw [show 34 + 146 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage13_0]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage13_1]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage13_2]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage13_3]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage13_4]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage13_5]
  exact other_w141_7045_stage13_6
theorem w141_7045_stage13 : skewCheck 2031 2100 25000 15 ⟨82,112,34,34,15,5,146⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage13 rank_w141_7045_stage13 other_w141_7045_stage13 ug_w141_7045_stage13 (by decide +kernel)

private theorem stats_w141_7045_stage14 : triStatsFast 115 35 35 17 = (33687, 2222031, 760950) := by decide +kernel
private theorem rank_w141_7045_stage14_0 : triRankChunk 84 35 35 17 70 46 0 = 302033 := by decide +kernel
private theorem rank_w141_7045_stage14_1 : triRankChunk 84 35 35 17 46 0 302033 = 825920 := by decide +kernel
private theorem rank_w141_7045_stage14 : triRankFastB 84 115 35 35 17 = 825920 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage14_0]
  exact rank_w141_7045_stage14_1
private def cML_ug_w141_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_ug_w141_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335]
private theorem cMF_ug_w141_7045_stage14 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_ug_w141_7045_stage14 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_ug_w141_7045_stage14 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_ug_w141_7045_stage14 := by decide +kernel
private theorem rl_ug_w141_7045_stage14 : buildRInf 5 342 200 1 = rIL_ug_w141_7045_stage14 := by decide +kernel
private theorem ug_w141_7045_stage14_0 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 26 159 0 0 = (170947, 1340590) := by decide +kernel
private theorem ug_w141_7045_stage14_1 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 26 133 170947 1340590 = (864708, 10826674) := by decide +kernel
private theorem ug_w141_7045_stage14_2 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 26 107 864708 10826674 = (1420321, 30358341) := by decide +kernel
private theorem ug_w141_7045_stage14_3 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 26 81 1420321 30358341 = (1744801, 49998052) := by decide +kernel
private theorem ug_w141_7045_stage14_4 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 26 55 1744801 49998052 = (1846269, 58519851) := by decide +kernel
private theorem ug_w141_7045_stage14_5 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 26 29 1846269 58519851 = (1848071, 58709470) := by decide +kernel
private theorem ug_w141_7045_stage14_6 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 26 3 1848071 58709470 = (1848071, 58709470) := by decide +kernel
private theorem ug_w141_7045_stage14_7 : pluckerChunk 115 35 35 17 150 5 18 cML_ug_w141_7045_stage14 rIL_ug_w141_7045_stage14 342 3 0 1848071 58709470 = (1848071, 58709470) := by decide +kernel
private theorem ug_w141_7045_stage14 : pluckerUGFast 115 35 35 17 150 5 = (1848071, 58709470) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage14 root_ug_w141_7045_stage14 cm_ug_w141_7045_stage14 rl_ug_w141_7045_stage14
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage14_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage14_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage14_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage14_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage14_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage14_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage14_6]
  exact ug_w141_7045_stage14_7
private def cML_other_w141_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 206, 222, 237, 251, 264, 276, 287, 297, 306, 314, 321, 327, 332, 336, 339, 341]
private def rIL_other_w141_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325]
private theorem cMF_other_w141_7045_stage14 : cFastB 35 35 17 150 35 35 = 342 := by decide +kernel
private theorem root_other_w141_7045_stage14 : Nat.sqrt 342 = 18 := by decide +kernel
private theorem cm_other_w141_7045_stage14 : buildCMid 35 35 17 150 (nmin (115 + 1) 35) 0 = cML_other_w141_7045_stage14 := by decide +kernel
private theorem rl_other_w141_7045_stage14 : buildRInf 17 342 200 1 = rIL_other_w141_7045_stage14 := by decide +kernel
private theorem other_w141_7045_stage14_0 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 26 159 0 0 = (150199, 2980858) := by decide +kernel
private theorem other_w141_7045_stage14_1 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 26 133 150199 2980858 = (734745, 18739949) := by decide +kernel
private theorem other_w141_7045_stage14_2 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 26 107 734745 18739949 = (1154983, 39909812) := by decide +kernel
private theorem other_w141_7045_stage14_3 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 26 81 1154983 39909812 = (1344110, 54155103) := by decide +kernel
private theorem other_w141_7045_stage14_4 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 26 55 1344110 54155103 = (1360079, 55702036) := by decide +kernel
private theorem other_w141_7045_stage14_5 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 26 29 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem other_w141_7045_stage14_6 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 26 3 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem other_w141_7045_stage14_7 : pluckerChunk 115 35 35 17 150 17 18 cML_other_w141_7045_stage14 rIL_other_w141_7045_stage14 342 3 0 1360079 55702036 = (1360079, 55702036) := by decide +kernel
private theorem other_w141_7045_stage14 : pluckerUGFast 115 35 35 17 150 17 = (1360079, 55702036) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage14 root_other_w141_7045_stage14 cm_other_w141_7045_stage14 rl_other_w141_7045_stage14
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage14_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage14_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage14_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage14_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage14_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage14_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage14_6]
  exact other_w141_7045_stage14_7
theorem w141_7045_stage14 : skewCheck 2031 2100 25000 17 ⟨84,115,35,35,17,5,155⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage14 rank_w141_7045_stage14 other_w141_7045_stage14 ug_w141_7045_stage14 (by decide +kernel)

private theorem stats_w141_7045_stage15 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem rank_w141_7045_stage15_0 : triRankChunk 80 33 33 15 70 40 0 = 287910 := by decide +kernel
private theorem rank_w141_7045_stage15_1 : triRankChunk 80 33 33 15 40 0 287910 = 668974 := by decide +kernel
private theorem rank_w141_7045_stage15 : triRankFastB 80 109 33 33 15 = 668974 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage15_0]
  exact rank_w141_7045_stage15_1
private def cML_ug_w141_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_ug_w141_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297]
private theorem cMF_ug_w141_7045_stage15 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_ug_w141_7045_stage15 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_ug_w141_7045_stage15 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_ug_w141_7045_stage15 := by decide +kernel
private theorem rl_ug_w141_7045_stage15 : buildRInf 5 304 200 1 = rIL_ug_w141_7045_stage15 := by decide +kernel
private theorem ug_w141_7045_stage15_0 : pluckerChunk 109 33 33 15 142 5 17 cML_ug_w141_7045_stage15 rIL_ug_w141_7045_stage15 304 26 149 0 0 = (160573, 1259530) := by decide +kernel
private theorem ug_w141_7045_stage15_1 : pluckerChunk 109 33 33 15 142 5 17 cML_ug_w141_7045_stage15 rIL_ug_w141_7045_stage15 304 26 123 160573 1259530 = (750319, 9885128) := by decide +kernel
private theorem ug_w141_7045_stage15_2 : pluckerChunk 109 33 33 15 142 5 17 cML_ug_w141_7045_stage15 rIL_ug_w141_7045_stage15 304 26 97 750319 9885128 = (1187066, 26166900) := by decide +kernel
private theorem ug_w141_7045_stage15_3 : pluckerChunk 109 33 33 15 142 5 17 cML_ug_w141_7045_stage15 rIL_ug_w141_7045_stage15 304 26 71 1187066 26166900 = (1418310, 40601788) := by decide +kernel
private theorem ug_w141_7045_stage15_4 : pluckerChunk 109 33 33 15 142 5 17 cML_ug_w141_7045_stage15 rIL_ug_w141_7045_stage15 304 26 45 1418310 40601788 = (1465296, 44573955) := by decide +kernel
private theorem ug_w141_7045_stage15_5 : pluckerChunk 109 33 33 15 142 5 17 cML_ug_w141_7045_stage15 rIL_ug_w141_7045_stage15 304 26 19 1465296 44573955 = (1465296, 44573955) := by decide +kernel
private theorem ug_w141_7045_stage15_6 : pluckerChunk 109 33 33 15 142 5 17 cML_ug_w141_7045_stage15 rIL_ug_w141_7045_stage15 304 19 0 1465296 44573955 = (1465296, 44573955) := by decide +kernel
private theorem ug_w141_7045_stage15 : pluckerUGFast 109 33 33 15 142 5 = (1465296, 44573955) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage15 root_ug_w141_7045_stage15 cm_ug_w141_7045_stage15 rl_ug_w141_7045_stage15
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage15_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage15_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage15_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage15_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage15_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage15_5]
  exact ug_w141_7045_stage15_6
private def cML_other_w141_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_other_w141_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem cMF_other_w141_7045_stage15 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem root_other_w141_7045_stage15 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem cm_other_w141_7045_stage15 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_other_w141_7045_stage15 := by decide +kernel
private theorem rl_other_w141_7045_stage15 : buildRInf 15 304 200 1 = rIL_other_w141_7045_stage15 := by decide +kernel
private theorem other_w141_7045_stage15_0 : pluckerChunk 109 33 33 15 142 15 17 cML_other_w141_7045_stage15 rIL_other_w141_7045_stage15 304 26 149 0 0 = (143283, 2557260) := by decide +kernel
private theorem other_w141_7045_stage15_1 : pluckerChunk 109 33 33 15 142 15 17 cML_other_w141_7045_stage15 rIL_other_w141_7045_stage15 304 26 123 143283 2557260 = (647483, 15630534) := by decide +kernel
private theorem other_w141_7045_stage15_2 : pluckerChunk 109 33 33 15 142 15 17 cML_other_w141_7045_stage15 rIL_other_w141_7045_stage15 304 26 97 647483 15630534 = (983221, 32425416) := by decide +kernel
private theorem other_w141_7045_stage15_3 : pluckerChunk 109 33 33 15 142 15 17 cML_other_w141_7045_stage15 rIL_other_w141_7045_stage15 304 26 71 983221 32425416 = (1114080, 42172627) := by decide +kernel
private theorem other_w141_7045_stage15_4 : pluckerChunk 109 33 33 15 142 15 17 cML_other_w141_7045_stage15 rIL_other_w141_7045_stage15 304 26 45 1114080 42172627 = (1118810, 42626842) := by decide +kernel
private theorem other_w141_7045_stage15_5 : pluckerChunk 109 33 33 15 142 15 17 cML_other_w141_7045_stage15 rIL_other_w141_7045_stage15 304 26 19 1118810 42626842 = (1118810, 42626842) := by decide +kernel
private theorem other_w141_7045_stage15_6 : pluckerChunk 109 33 33 15 142 15 17 cML_other_w141_7045_stage15 rIL_other_w141_7045_stage15 304 19 0 1118810 42626842 = (1118810, 42626842) := by decide +kernel
private theorem other_w141_7045_stage15 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage15 root_other_w141_7045_stage15 cm_other_w141_7045_stage15 rl_other_w141_7045_stage15
  rw [show 33 + 142 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage15_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage15_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage15_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage15_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage15_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage15_5]
  exact other_w141_7045_stage15_6
theorem w141_7045_stage15 : skewCheck 2031 2100 25000 15 ⟨80,109,33,33,15,5,164⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage15 rank_w141_7045_stage15 other_w141_7045_stage15 ug_w141_7045_stage15 (by decide +kernel)

private theorem stats_w141_7045_stage16 : triStatsFast 104 31 31 13 = (23807, 1416317, 470729) := by decide +kernel
private theorem rank_w141_7045_stage16_0 : triRankChunk 76 31 31 13 70 35 0 = 259087 := by decide +kernel
private theorem rank_w141_7045_stage16_1 : triRankChunk 76 31 31 13 35 0 259087 = 531072 := by decide +kernel
private theorem rank_w141_7045_stage16 : triRankFastB 76 104 31 31 13 = 531072 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage16_0]
  exact rank_w141_7045_stage16_1
private def cML_ug_w141_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_ug_w141_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261]
private theorem cMF_ug_w141_7045_stage16 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem root_ug_w141_7045_stage16 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_ug_w141_7045_stage16 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_ug_w141_7045_stage16 := by decide +kernel
private theorem rl_ug_w141_7045_stage16 : buildRInf 5 266 200 1 = rIL_ug_w141_7045_stage16 := by decide +kernel
private theorem ug_w141_7045_stage16_0 : pluckerChunk 104 31 31 13 135 5 16 cML_ug_w141_7045_stage16 rIL_ug_w141_7045_stage16 266 26 140 0 0 = (151928, 1191980) := by decide +kernel
private theorem ug_w141_7045_stage16_1 : pluckerChunk 104 31 31 13 135 5 16 cML_ug_w141_7045_stage16 rIL_ug_w141_7045_stage16 266 26 114 151928 1191980 = (645085, 8984602) := by decide +kernel
private theorem ug_w141_7045_stage16_2 : pluckerChunk 104 31 31 13 135 5 16 cML_ug_w141_7045_stage16 rIL_ug_w141_7045_stage16 266 26 88 645085 8984602 = (983683, 22351241) := by decide +kernel
private theorem ug_w141_7045_stage16_3 : pluckerChunk 104 31 31 13 135 5 16 cML_ug_w141_7045_stage16 rIL_ug_w141_7045_stage16 266 26 62 983683 22351241 = (1142504, 32559222) := by decide +kernel
private theorem ug_w141_7045_stage16_4 : pluckerChunk 104 31 31 13 135 5 16 cML_ug_w141_7045_stage16 rIL_ug_w141_7045_stage16 266 26 36 1142504 32559222 = (1160674, 34108501) := by decide +kernel
private theorem ug_w141_7045_stage16_5 : pluckerChunk 104 31 31 13 135 5 16 cML_ug_w141_7045_stage16 rIL_ug_w141_7045_stage16 266 26 10 1160674 34108501 = (1160674, 34108501) := by decide +kernel
private theorem ug_w141_7045_stage16_6 : pluckerChunk 104 31 31 13 135 5 16 cML_ug_w141_7045_stage16 rIL_ug_w141_7045_stage16 266 10 0 1160674 34108501 = (1160674, 34108501) := by decide +kernel
private theorem ug_w141_7045_stage16 : pluckerUGFast 104 31 31 13 135 5 = (1160674, 34108501) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage16 root_ug_w141_7045_stage16 cm_ug_w141_7045_stage16 rl_ug_w141_7045_stage16
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage16_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage16_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage16_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage16_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage16_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage16_5]
  exact ug_w141_7045_stage16_6
private def cML_other_w141_7045_stage16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_other_w141_7045_stage16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256]
private theorem cMF_other_w141_7045_stage16 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem root_other_w141_7045_stage16 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_other_w141_7045_stage16 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_other_w141_7045_stage16 := by decide +kernel
private theorem rl_other_w141_7045_stage16 : buildRInf 13 266 200 1 = rIL_other_w141_7045_stage16 := by decide +kernel
private theorem other_w141_7045_stage16_0 : pluckerChunk 104 31 31 13 135 13 16 cML_other_w141_7045_stage16 rIL_other_w141_7045_stage16 266 26 140 0 0 = (138096, 2188668) := by decide +kernel
private theorem other_w141_7045_stage16_1 : pluckerChunk 104 31 31 13 135 13 16 cML_other_w141_7045_stage16 rIL_other_w141_7045_stage16 266 26 114 138096 2188668 = (568208, 12960890) := by decide +kernel
private theorem other_w141_7045_stage16_2 : pluckerChunk 104 31 31 13 135 13 16 cML_other_w141_7045_stage16 rIL_other_w141_7045_stage16 266 26 88 568208 12960890 = (835566, 26251427) := by decide +kernel
private theorem other_w141_7045_stage16_3 : pluckerChunk 104 31 31 13 135 13 16 cML_other_w141_7045_stage16 rIL_other_w141_7045_stage16 266 26 62 835566 26251427 = (924893, 32824355) := by decide +kernel
private theorem other_w141_7045_stage16_4 : pluckerChunk 104 31 31 13 135 13 16 cML_other_w141_7045_stage16 rIL_other_w141_7045_stage16 266 26 36 924893 32824355 = (925884, 32919210) := by decide +kernel
private theorem other_w141_7045_stage16_5 : pluckerChunk 104 31 31 13 135 13 16 cML_other_w141_7045_stage16 rIL_other_w141_7045_stage16 266 26 10 925884 32919210 = (925884, 32919210) := by decide +kernel
private theorem other_w141_7045_stage16_6 : pluckerChunk 104 31 31 13 135 13 16 cML_other_w141_7045_stage16 rIL_other_w141_7045_stage16 266 10 0 925884 32919210 = (925884, 32919210) := by decide +kernel
private theorem other_w141_7045_stage16 : pluckerUGFast 104 31 31 13 135 13 = (925884, 32919210) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage16 root_other_w141_7045_stage16 cm_other_w141_7045_stage16 rl_other_w141_7045_stage16
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage16_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage16_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage16_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage16_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage16_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage16_5]
  exact other_w141_7045_stage16_6
theorem w141_7045_stage16 : skewCheck 2031 2100 25000 13 ⟨76,104,31,31,13,5,183⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage16 rank_w141_7045_stage16 other_w141_7045_stage16 ug_w141_7045_stage16 (by decide +kernel)

private theorem stats_w141_7045_stage17 : triStatsFast 105 32 32 14 = (25650, 1544890, 525680) := by decide +kernel
private theorem rank_w141_7045_stage17_0 : triRankChunk 77 32 32 14 70 36 0 = 279555 := by decide +kernel
private theorem rank_w141_7045_stage17_1 : triRankChunk 77 32 32 14 36 0 279555 = 580040 := by decide +kernel
private theorem rank_w141_7045_stage17 : triRankFastB 77 105 32 32 14 = 580040 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage17_0]
  exact rank_w141_7045_stage17_1
private def cML_ug_w141_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_ug_w141_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279]
private theorem cMF_ug_w141_7045_stage17 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_ug_w141_7045_stage17 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_ug_w141_7045_stage17 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_ug_w141_7045_stage17 := by decide +kernel
private theorem rl_ug_w141_7045_stage17 : buildRInf 6 285 200 1 = rIL_ug_w141_7045_stage17 := by decide +kernel
private theorem ug_w141_7045_stage17_0 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w141_7045_stage17 rIL_ug_w141_7045_stage17 285 26 143 0 0 = (151928, 1343908) := by decide +kernel
private theorem ug_w141_7045_stage17_1 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w141_7045_stage17 rIL_ug_w141_7045_stage17 285 26 117 151928 1343908 = (673477, 9924801) := by decide +kernel
private theorem ug_w141_7045_stage17_2 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w141_7045_stage17 rIL_ug_w141_7045_stage17 285 26 91 673477 9924801 = (1036528, 24435544) := by decide +kernel
private theorem ug_w141_7045_stage17_3 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w141_7045_stage17 rIL_ug_w141_7045_stage17 285 26 65 1036528 24435544 = (1206958, 35479373) := by decide +kernel
private theorem ug_w141_7045_stage17_4 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w141_7045_stage17 rIL_ug_w141_7045_stage17 285 26 39 1206958 35479373 = (1226458, 37154749) := by decide +kernel
private theorem ug_w141_7045_stage17_5 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w141_7045_stage17 rIL_ug_w141_7045_stage17 285 26 13 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w141_7045_stage17_6 : pluckerChunk 105 32 32 14 137 6 16 cML_ug_w141_7045_stage17 rIL_ug_w141_7045_stage17 285 13 0 1226458 37154749 = (1226458, 37154749) := by decide +kernel
private theorem ug_w141_7045_stage17 : pluckerUGFast 105 32 32 14 137 6 = (1226458, 37154749) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage17 root_ug_w141_7045_stage17 cm_ug_w141_7045_stage17 rl_ug_w141_7045_stage17
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage17_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage17_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage17_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage17_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage17_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage17_5]
  exact ug_w141_7045_stage17_6
private def cML_other_w141_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_other_w141_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_other_w141_7045_stage17 : cFastB 32 32 14 137 32 32 = 285 := by decide +kernel
private theorem root_other_w141_7045_stage17 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_other_w141_7045_stage17 : buildCMid 32 32 14 137 (nmin (105 + 1) 32) 0 = cML_other_w141_7045_stage17 := by decide +kernel
private theorem rl_other_w141_7045_stage17 : buildRInf 14 285 200 1 = rIL_other_w141_7045_stage17 := by decide +kernel
private theorem other_w141_7045_stage17_0 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w141_7045_stage17 rIL_other_w141_7045_stage17 285 26 143 0 0 = (138096, 2326764) := by decide +kernel
private theorem other_w141_7045_stage17_1 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w141_7045_stage17 rIL_other_w141_7045_stage17 285 26 117 138096 2326764 = (594782, 13954105) := by decide +kernel
private theorem other_w141_7045_stage17_2 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w141_7045_stage17 rIL_other_w141_7045_stage17 285 26 91 594782 13954105 = (884227, 28378970) := by decide +kernel
private theorem other_w141_7045_stage17_3 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w141_7045_stage17 rIL_other_w141_7045_stage17 285 26 65 884227 28378970 = (982797, 35654841) := by decide +kernel
private theorem other_w141_7045_stage17_4 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w141_7045_stage17 rIL_other_w141_7045_stage17 285 26 39 982797 35654841 = (984117, 35781496) := by decide +kernel
private theorem other_w141_7045_stage17_5 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w141_7045_stage17 rIL_other_w141_7045_stage17 285 26 13 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w141_7045_stage17_6 : pluckerChunk 105 32 32 14 137 14 16 cML_other_w141_7045_stage17 rIL_other_w141_7045_stage17 285 13 0 984117 35781496 = (984117, 35781496) := by decide +kernel
private theorem other_w141_7045_stage17 : pluckerUGFast 105 32 32 14 137 14 = (984117, 35781496) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage17 root_other_w141_7045_stage17 cm_other_w141_7045_stage17 rl_other_w141_7045_stage17
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage17_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage17_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage17_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage17_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage17_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage17_5]
  exact other_w141_7045_stage17_6
theorem w141_7045_stage17 : skewCheck 2031 2100 25000 14 ⟨77,105,32,32,14,6,219⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage17 rank_w141_7045_stage17 other_w141_7045_stage17 ug_w141_7045_stage17 (by decide +kernel)

private theorem stats_w141_7045_stage18 : triStatsFast 104 31 31 14 = (24165, 1437705, 481285) := by decide +kernel
private theorem rank_w141_7045_stage18_0 : triRankChunk 76 31 31 14 70 35 0 = 262961 := by decide +kernel
private theorem rank_w141_7045_stage18_1 : triRankChunk 76 31 31 14 35 0 262961 = 538946 := by decide +kernel
private theorem rank_w141_7045_stage18 : triRankFastB 76 104 31 31 14 = 538946 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage18_0]
  exact rank_w141_7045_stage18_1
private def cML_ug_w141_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_ug_w141_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259]
private theorem cMF_ug_w141_7045_stage18 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_ug_w141_7045_stage18 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_ug_w141_7045_stage18 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_ug_w141_7045_stage18 := by decide +kernel
private theorem rl_ug_w141_7045_stage18 : buildRInf 4 270 200 1 = rIL_ug_w141_7045_stage18 := by decide +kernel
private theorem ug_w141_7045_stage18_0 : pluckerChunk 104 31 31 14 135 4 16 cML_ug_w141_7045_stage18 rIL_ug_w141_7045_stage18 270 26 140 0 0 = (153657, 1051833) := by decide +kernel
private theorem ug_w141_7045_stage18_1 : pluckerChunk 104 31 31 14 135 4 16 cML_ug_w141_7045_stage18 rIL_ug_w141_7045_stage18 270 26 114 153657 1051833 = (663519, 8368986) := by decide +kernel
private theorem ug_w141_7045_stage18_2 : pluckerChunk 104 31 31 14 135 4 16 cML_ug_w141_7045_stage18 rIL_ug_w141_7045_stage18 270 26 88 663519 8368986 = (1020447, 21779669) := by decide +kernel
private theorem ug_w141_7045_stage18_3 : pluckerChunk 104 31 31 14 135 4 16 cML_ug_w141_7045_stage18 rIL_ug_w141_7045_stage18 270 26 62 1020447 21779669 = (1194871, 32670775) := by decide +kernel
private theorem ug_w141_7045_stage18_4 : pluckerChunk 104 31 31 14 135 4 16 cML_ug_w141_7045_stage18 rIL_ug_w141_7045_stage18 270 26 36 1194871 32670775 = (1219577, 34736226) := by decide +kernel
private theorem ug_w141_7045_stage18_5 : pluckerChunk 104 31 31 14 135 4 16 cML_ug_w141_7045_stage18 rIL_ug_w141_7045_stage18 270 26 10 1219577 34736226 = (1219577, 34736226) := by decide +kernel
private theorem ug_w141_7045_stage18_6 : pluckerChunk 104 31 31 14 135 4 16 cML_ug_w141_7045_stage18 rIL_ug_w141_7045_stage18 270 10 0 1219577 34736226 = (1219577, 34736226) := by decide +kernel
private theorem ug_w141_7045_stage18 : pluckerUGFast 104 31 31 14 135 4 = (1219577, 34736226) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage18 root_ug_w141_7045_stage18 cm_ug_w141_7045_stage18 rl_ug_w141_7045_stage18
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage18_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage18_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage18_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage18_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage18_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage18_5]
  exact ug_w141_7045_stage18_6
private def cML_other_w141_7045_stage18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_other_w141_7045_stage18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_other_w141_7045_stage18 : cFastB 31 31 14 135 31 31 = 270 := by decide +kernel
private theorem root_other_w141_7045_stage18 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_other_w141_7045_stage18 : buildCMid 31 31 14 135 (nmin (104 + 1) 31) 0 = cML_other_w141_7045_stage18 := by decide +kernel
private theorem rl_other_w141_7045_stage18 : buildRInf 14 270 200 1 = rIL_other_w141_7045_stage18 := by decide +kernel
private theorem other_w141_7045_stage18_0 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w141_7045_stage18 rIL_other_w141_7045_stage18 270 26 140 0 0 = (136367, 2297693) := by decide +kernel
private theorem other_w141_7045_stage18_1 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w141_7045_stage18 rIL_other_w141_7045_stage18 270 26 114 136367 2297693 = (565693, 13458032) := by decide +kernel
private theorem other_w141_7045_stage18_2 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w141_7045_stage18 rIL_other_w141_7045_stage18 270 26 88 565693 13458032 = (830373, 26858757) := by decide +kernel
private theorem other_w141_7045_stage18_3 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w141_7045_stage18 rIL_other_w141_7045_stage18 270 26 62 830373 26858757 = (914934, 33144146) := by decide +kernel
private theorem other_w141_7045_stage18_4 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w141_7045_stage18 rIL_other_w141_7045_stage18 270 26 36 914934 33144146 = (915538, 33202635) := by decide +kernel
private theorem other_w141_7045_stage18_5 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w141_7045_stage18 rIL_other_w141_7045_stage18 270 26 10 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem other_w141_7045_stage18_6 : pluckerChunk 104 31 31 14 135 14 16 cML_other_w141_7045_stage18 rIL_other_w141_7045_stage18 270 10 0 915538 33202635 = (915538, 33202635) := by decide +kernel
private theorem other_w141_7045_stage18 : pluckerUGFast 104 31 31 14 135 14 = (915538, 33202635) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage18 root_other_w141_7045_stage18 cm_other_w141_7045_stage18 rl_other_w141_7045_stage18
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage18_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage18_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage18_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage18_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage18_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage18_5]
  exact other_w141_7045_stage18_6
theorem w141_7045_stage18 : skewCheck 2031 2100 25000 14 ⟨76,104,31,31,14,4,161⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage18 rank_w141_7045_stage18 other_w141_7045_stage18 ug_w141_7045_stage18 (by decide +kernel)

private theorem stats_w141_7045_stage19 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem rank_w141_7045_stage19_0 : triRankChunk 130 55 55 25 70 108 0 = 456579 := by decide +kernel
private theorem rank_w141_7045_stage19_1 : triRankChunk 130 55 55 25 70 38 456579 = 3634976 := by decide +kernel
private theorem rank_w141_7045_stage19_2 : triRankChunk 130 55 55 25 38 0 3634976 = 4602415 := by decide +kernel
private theorem rank_w141_7045_stage19 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage19_0]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage19_1]
  exact rank_w141_7045_stage19_2
private def cML_ug_w141_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_ug_w141_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801]
private theorem cMF_ug_w141_7045_stage19 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem root_ug_w141_7045_stage19 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_ug_w141_7045_stage19 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_ug_w141_7045_stage19 := by decide +kernel
private theorem rl_ug_w141_7045_stage19 : buildRInf 22 806 200 1 = rIL_ug_w141_7045_stage19 := by decide +kernel
private theorem ug_w141_7045_stage19_0 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 261 0 0 = (248752, 6177324) := by decide +kernel
private theorem ug_w141_7045_stage19_1 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 235 248752 6177324 = (1682964, 45530475) := by decide +kernel
private theorem ug_w141_7045_stage19_2 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 209 1682964 45530475 = (4011157, 135225101) := by decide +kernel
private theorem ug_w141_7045_stage19_3 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 183 4011157 135225101 = (5815791, 250987930) := by decide +kernel
private theorem ug_w141_7045_stage19_4 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 157 5815791 250987930 = (7075569, 364424643) := by decide +kernel
private theorem ug_w141_7045_stage19_5 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 131 7075569 364424643 = (7790491, 447202602) := by decide +kernel
private theorem ug_w141_7045_stage19_6 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 105 7790491 447202602 = (7993757, 475782363) := by decide +kernel
private theorem ug_w141_7045_stage19_7 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 79 7993757 475782363 = (7996057, 476164457) := by decide +kernel
private theorem ug_w141_7045_stage19_8 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 53 7996057 476164457 = (7996057, 476164457) := by decide +kernel
private theorem ug_w141_7045_stage19_9 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 27 7996057 476164457 = (7996057, 476164457) := by decide +kernel
private theorem ug_w141_7045_stage19_10 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 26 1 7996057 476164457 = (7996057, 476164457) := by decide +kernel
private theorem ug_w141_7045_stage19_11 : pluckerChunk 177 55 55 25 232 22 28 cML_ug_w141_7045_stage19 rIL_ug_w141_7045_stage19 806 1 0 7996057 476164457 = (7996057, 476164457) := by decide +kernel
private theorem ug_w141_7045_stage19 : pluckerUGFast 177 55 55 25 232 22 = (7996057, 476164457) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage19 root_ug_w141_7045_stage19 cm_ug_w141_7045_stage19 rl_ug_w141_7045_stage19
  rw [show 55 + 232 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage19_10]
  exact ug_w141_7045_stage19_11
private def cML_other_w141_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_other_w141_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783]
private theorem cMF_other_w141_7045_stage19 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem root_other_w141_7045_stage19 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem cm_other_w141_7045_stage19 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_other_w141_7045_stage19 := by decide +kernel
private theorem rl_other_w141_7045_stage19 : buildRInf 18 806 200 1 = rIL_other_w141_7045_stage19 := by decide +kernel
private theorem other_w141_7045_stage19_0 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 261 0 0 = (255668, 5326264) := by decide +kernel
private theorem other_w141_7045_stage19_1 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 235 255668 5326264 = (1733976, 39970347) := by decide +kernel
private theorem other_w141_7045_stage19_2 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 209 1733976 39970347 = (4152679, 122637867) := by decide +kernel
private theorem other_w141_7045_stage19_3 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 183 4152679 122637867 = (6051979, 235831168) := by decide +kernel
private theorem other_w141_7045_stage19_4 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 157 6051979 235831168 = (7406423, 351620985) := by decide +kernel
private theorem other_w141_7045_stage19_5 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 131 7406423 351620985 = (8216011, 441674805) := by decide +kernel
private theorem other_w141_7045_stage19_6 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 105 8216011 441674805 = (8498218, 480123113) := by decide +kernel
private theorem other_w141_7045_stage19_7 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 79 8498218 480123113 = (8509888, 481992210) := by decide +kernel
private theorem other_w141_7045_stage19_8 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 53 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w141_7045_stage19_9 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 27 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w141_7045_stage19_10 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 26 1 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w141_7045_stage19_11 : pluckerChunk 177 55 55 25 232 18 28 cML_other_w141_7045_stage19 rIL_other_w141_7045_stage19 806 1 0 8509888 481992210 = (8509888, 481992210) := by decide +kernel
private theorem other_w141_7045_stage19 : pluckerUGFast 177 55 55 25 232 18 = (8509888, 481992210) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage19 root_other_w141_7045_stage19 cm_other_w141_7045_stage19 rl_other_w141_7045_stage19
  rw [show 55 + 232 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage19_10]
  exact other_w141_7045_stage19_11
theorem w141_7045_stage19 : skewCheck 2031 2100 25000 18 ⟨130,177,55,55,25,22,157⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage19 rank_w141_7045_stage19 other_w141_7045_stage19 ug_w141_7045_stage19 (by decide +kernel)

private theorem stats_w141_7045_stage20 : triStatsFast 161 50 50 23 = (92064, 8523928, 2969188) := by decide +kernel
private theorem rank_w141_7045_stage20_0 : triRankChunk 118 50 50 23 70 92 0 = 418888 := by decide +kernel
private theorem rank_w141_7045_stage20_1 : triRankChunk 118 50 50 23 70 22 418888 = 2957212 := by decide +kernel
private theorem rank_w141_7045_stage20_2 : triRankChunk 118 50 50 23 22 0 2957212 = 3164166 := by decide +kernel
private theorem rank_w141_7045_stage20 : triRankFastB 118 161 50 50 23 = 3164166 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage20_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage20_1]
  exact rank_w141_7045_stage20_2
private def cML_ug_w141_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_ug_w141_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem cMF_ug_w141_7045_stage20 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem root_ug_w141_7045_stage20 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_ug_w141_7045_stage20 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_ug_w141_7045_stage20 := by decide +kernel
private theorem rl_ug_w141_7045_stage20 : buildRInf 16 672 200 1 = rIL_ug_w141_7045_stage20 := by decide +kernel
private theorem ug_w141_7045_stage20_0 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 235 0 0 = (231462, 4359522) := by decide +kernel
private theorem ug_w141_7045_stage20_1 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 209 231462 4359522 = (1550858, 32733135) := by decide +kernel
private theorem ug_w141_7045_stage20_2 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 183 1550858 32733135 = (3309674, 96143825) := by decide +kernel
private theorem ug_w141_7045_stage20_3 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 157 3309674 96143825 = (4615498, 176914905) := by decide +kernel
private theorem ug_w141_7045_stage20_4 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 131 4615498 176914905 = (5467050, 251542497) := by decide +kernel
private theorem ug_w141_7045_stage20_5 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 105 5467050 251542497 = (5865245, 296511365) := by decide +kernel
private theorem ug_w141_7045_stage20_6 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 79 5865245 296511365 = (5916734, 303519174) := by decide +kernel
private theorem ug_w141_7045_stage20_7 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 53 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem ug_w141_7045_stage20_8 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 27 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem ug_w141_7045_stage20_9 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 26 1 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem ug_w141_7045_stage20_10 : pluckerChunk 161 50 50 23 211 16 25 cML_ug_w141_7045_stage20 rIL_ug_w141_7045_stage20 672 1 0 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem ug_w141_7045_stage20 : pluckerUGFast 161 50 50 23 211 16 = (5916734, 303519174) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage20 root_ug_w141_7045_stage20 cm_ug_w141_7045_stage20 rl_ug_w141_7045_stage20
  rw [show 50 + 211 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_0]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_1]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_2]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_3]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_4]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_5]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_6]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_7]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_8]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage20_9]
  exact ug_w141_7045_stage20_10
private def cML_other_w141_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_other_w141_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem cMF_other_w141_7045_stage20 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem root_other_w141_7045_stage20 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_other_w141_7045_stage20 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_other_w141_7045_stage20 := by decide +kernel
private theorem rl_other_w141_7045_stage20 : buildRInf 16 672 200 1 = rIL_other_w141_7045_stage20 := by decide +kernel
private theorem other_w141_7045_stage20_0 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 235 0 0 = (231462, 4359522) := by decide +kernel
private theorem other_w141_7045_stage20_1 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 209 231462 4359522 = (1550858, 32733135) := by decide +kernel
private theorem other_w141_7045_stage20_2 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 183 1550858 32733135 = (3309674, 96143825) := by decide +kernel
private theorem other_w141_7045_stage20_3 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 157 3309674 96143825 = (4615498, 176914905) := by decide +kernel
private theorem other_w141_7045_stage20_4 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 131 4615498 176914905 = (5467050, 251542497) := by decide +kernel
private theorem other_w141_7045_stage20_5 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 105 5467050 251542497 = (5865245, 296511365) := by decide +kernel
private theorem other_w141_7045_stage20_6 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 79 5865245 296511365 = (5916734, 303519174) := by decide +kernel
private theorem other_w141_7045_stage20_7 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 53 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w141_7045_stage20_8 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 27 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w141_7045_stage20_9 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 26 1 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w141_7045_stage20_10 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w141_7045_stage20 rIL_other_w141_7045_stage20 672 1 0 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w141_7045_stage20 : pluckerUGFast 161 50 50 23 211 16 = (5916734, 303519174) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage20 root_other_w141_7045_stage20 cm_other_w141_7045_stage20 rl_other_w141_7045_stage20
  rw [show 50 + 211 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_0]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_1]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_2]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_3]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_4]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_5]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_6]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_7]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_8]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage20_9]
  exact other_w141_7045_stage20_10
theorem w141_7045_stage20 : skewCheck 2031 2100 25000 16 ⟨118,161,50,50,23,16,134⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage20 rank_w141_7045_stage20 other_w141_7045_stage20 ug_w141_7045_stage20 (by decide +kernel)

private theorem stats_w141_7045_stage21 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem rank_w141_7045_stage21_0 : triRankChunk 136 58 58 28 70 116 0 = 491776 := by decide +kernel
private theorem rank_w141_7045_stage21_1 : triRankChunk 136 58 58 28 70 46 491776 = 3986177 := by decide +kernel
private theorem rank_w141_7045_stage21_2 : triRankChunk 136 58 58 28 46 0 3986177 = 5598378 := by decide +kernel
private theorem rank_w141_7045_stage21 : triRankFastB 136 185 58 58 28 = 5598378 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage21_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage21_1]
  exact rank_w141_7045_stage21_2
private def cML_ug_w141_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_ug_w141_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w141_7045_stage21 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_ug_w141_7045_stage21 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_ug_w141_7045_stage21 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_ug_w141_7045_stage21 := by decide +kernel
private theorem rl_ug_w141_7045_stage21 : buildRInf 37 899 200 1 = rIL_ug_w141_7045_stage21 := by decide +kernel
private theorem ug_w141_7045_stage21_0 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 275 0 0 = (236649, 9426738) := by decide +kernel
private theorem ug_w141_7045_stage21_1 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 249 236649 9426738 = (1593693, 67028262) := by decide +kernel
private theorem ug_w141_7045_stage21_2 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 223 1593693 67028262 = (3998136, 191353562) := by decide +kernel
private theorem ug_w141_7045_stage21_3 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 197 3998136 191353562 = (5869889, 334986740) := by decide +kernel
private theorem ug_w141_7045_stage21_4 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 171 5869889 334986740 = (7133918, 464737582) := by decide +kernel
private theorem ug_w141_7045_stage21_5 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 145 7133918 464737582 = (7790479, 549034604) := by decide +kernel
private theorem ug_w141_7045_stage21_6 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 119 7790479 549034604 = (7922325, 569197078) := by decide +kernel
private theorem ug_w141_7045_stage21_7 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 93 7922325 569197078 = (7922325, 569197078) := by decide +kernel
private theorem ug_w141_7045_stage21_8 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 67 7922325 569197078 = (7922325, 569197078) := by decide +kernel
private theorem ug_w141_7045_stage21_9 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 41 7922325 569197078 = (7922325, 569197078) := by decide +kernel
private theorem ug_w141_7045_stage21_10 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 26 15 7922325 569197078 = (7922325, 569197078) := by decide +kernel
private theorem ug_w141_7045_stage21_11 : pluckerChunk 185 58 58 28 243 37 29 cML_ug_w141_7045_stage21 rIL_ug_w141_7045_stage21 899 15 0 7922325 569197078 = (7922325, 569197078) := by decide +kernel
private theorem ug_w141_7045_stage21 : pluckerUGFast 185 58 58 28 243 37 = (7922325, 569197078) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage21 root_ug_w141_7045_stage21 cm_ug_w141_7045_stage21 rl_ug_w141_7045_stage21
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage21_10]
  exact ug_w141_7045_stage21_11
private def cML_other_w141_7045_stage21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_other_w141_7045_stage21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w141_7045_stage21 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem root_other_w141_7045_stage21 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_other_w141_7045_stage21 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_other_w141_7045_stage21 := by decide +kernel
private theorem rl_other_w141_7045_stage21 : buildRInf 8 899 200 1 = rIL_other_w141_7045_stage21 := by decide +kernel
private theorem other_w141_7045_stage21_0 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 275 0 0 = (286790, 3106130) := by decide +kernel
private theorem other_w141_7045_stage21_1 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 249 286790 3106130 = (1963530, 25607823) := by decide +kernel
private theorem other_w141_7045_stage21_2 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 223 1963530 25607823 = (5080232, 89526065) := by decide +kernel
private theorem other_w141_7045_stage21_3 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 197 5080232 89526065 = (7757789, 202083142) := by decide +kernel
private theorem other_w141_7045_stage21_4 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 171 7757789 202083142 = (9831120, 342479502) := by decide +kernel
private theorem other_w141_7045_stage21_5 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 145 9831120 342479502 = (11296727, 479475582) := by decide +kernel
private theorem other_w141_7045_stage21_6 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 119 11296727 479475582 = (12154649, 581474865) := by decide +kernel
private theorem other_w141_7045_stage21_7 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 93 12154649 581474865 = (12451863, 624070001) := by decide +kernel
private theorem other_w141_7045_stage21_8 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 67 12451863 624070001 = (12470239, 627122094) := by decide +kernel
private theorem other_w141_7045_stage21_9 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 41 12470239 627122094 = (12470239, 627122094) := by decide +kernel
private theorem other_w141_7045_stage21_10 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 26 15 12470239 627122094 = (12470239, 627122094) := by decide +kernel
private theorem other_w141_7045_stage21_11 : pluckerChunk 185 58 58 28 243 8 29 cML_other_w141_7045_stage21 rIL_other_w141_7045_stage21 899 15 0 12470239 627122094 = (12470239, 627122094) := by decide +kernel
private theorem other_w141_7045_stage21 : pluckerUGFast 185 58 58 28 243 8 = (12470239, 627122094) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage21 root_other_w141_7045_stage21 cm_other_w141_7045_stage21 rl_other_w141_7045_stage21
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage21_10]
  exact other_w141_7045_stage21_11
theorem w141_7045_stage21 : skewCheck 2031 2100 25000 8 ⟨136,185,58,58,28,37,133⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage21 rank_w141_7045_stage21 other_w141_7045_stage21 ug_w141_7045_stage21 (by decide +kernel)

private theorem stats_w141_7045_stage22 : triStatsFast 178 57 57 27 = (130634, 13424922, 4810624) := by decide +kernel
private theorem rank_w141_7045_stage22_0 : triRankChunk 131 57 57 27 70 109 0 = 509164 := by decide +kernel
private theorem rank_w141_7045_stage22_1 : triRankChunk 131 57 57 27 70 39 509164 = 3927310 := by decide +kernel
private theorem rank_w141_7045_stage22_2 : triRankChunk 131 57 57 27 39 0 3927310 = 4981277 := by decide +kernel
private theorem rank_w141_7045_stage22 : triRankFastB 131 178 57 57 27 = 4981277 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 70 + 109 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage22_0]
  rw [show 109 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, rank_w141_7045_stage22_1]
  exact rank_w141_7045_stage22_2
private def cML_ug_w141_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_ug_w141_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857]
private theorem cMF_ug_w141_7045_stage22 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem root_ug_w141_7045_stage22 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_ug_w141_7045_stage22 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_ug_w141_7045_stage22 := by decide +kernel
private theorem rl_ug_w141_7045_stage22 : buildRInf 29 868 200 1 = rIL_ug_w141_7045_stage22 := by decide +kernel
private theorem ug_w141_7045_stage22_0 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 266 0 0 = (238378, 7588552) := by decide +kernel
private theorem ug_w141_7045_stage22_1 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 240 238378 7588552 = (1606446, 54711933) := by decide +kernel
private theorem ug_w141_7045_stage22_2 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 214 1606446 54711933 = (3961881, 159099766) := by decide +kernel
private theorem ug_w141_7045_stage22_3 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 188 3961881 159099766 = (5782973, 285859412) := by decide +kernel
private theorem ug_w141_7045_stage22_4 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 162 5782973 285859412 = (7017297, 403751290) := by decide +kernel
private theorem ug_w141_7045_stage22_5 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 136 7017297 403751290 = (7665003, 482279346) := by decide +kernel
private theorem ug_w141_7045_stage22_6 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 110 7665003 482279346 = (7799756, 501918638) := by decide +kernel
private theorem ug_w141_7045_stage22_7 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 84 7799756 501918638 = (7799767, 501920578) := by decide +kernel
private theorem ug_w141_7045_stage22_8 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 58 7799767 501920578 = (7799767, 501920578) := by decide +kernel
private theorem ug_w141_7045_stage22_9 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 32 7799767 501920578 = (7799767, 501920578) := by decide +kernel
private theorem ug_w141_7045_stage22_10 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 26 6 7799767 501920578 = (7799767, 501920578) := by decide +kernel
private theorem ug_w141_7045_stage22_11 : pluckerChunk 178 57 57 27 235 29 29 cML_ug_w141_7045_stage22 rIL_ug_w141_7045_stage22 868 6 0 7799767 501920578 = (7799767, 501920578) := by decide +kernel
private theorem ug_w141_7045_stage22 : pluckerUGFast 178 57 57 27 235 29 = (7799767, 501920578) := by
  apply pluckerUGFast_of_chunk cMF_ug_w141_7045_stage22 root_ug_w141_7045_stage22 cm_ug_w141_7045_stage22 rl_ug_w141_7045_stage22
  rw [show 57 + 235 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w141_7045_stage22_10]
  exact ug_w141_7045_stage22_11
private def cML_other_w141_7045_stage22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_other_w141_7045_stage22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem cMF_other_w141_7045_stage22 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem root_other_w141_7045_stage22 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_other_w141_7045_stage22 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_other_w141_7045_stage22 := by decide +kernel
private theorem rl_other_w141_7045_stage22 : buildRInf 12 868 200 1 = rIL_other_w141_7045_stage22 := by decide +kernel
private theorem other_w141_7045_stage22_0 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 266 0 0 = (267771, 3971547) := by decide +kernel
private theorem other_w141_7045_stage22_1 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 240 267771 3971547 = (1823247, 31081389) := by decide +kernel
private theorem other_w141_7045_stage22_2 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 214 1823247 31081389 = (4588169, 102618247) := by decide +kernel
private theorem other_w141_7045_stage22_3 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 188 4588169 102618247 = (6858070, 215101978) := by decide +kernel
private theorem other_w141_7045_stage22_4 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 162 6858070 215101978 = (8541388, 342049526) := by decide +kernel
private theorem other_w141_7045_stage22_5 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 136 8541388 342049526 = (9637938, 452965058) := by decide +kernel
private theorem other_w141_7045_stage22_6 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 110 9637938 452965058 = (10151811, 517887135) := by decide +kernel
private theorem other_w141_7045_stage22_7 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 84 10151811 517887135 = (10233750, 530167795) := by decide +kernel
private theorem other_w141_7045_stage22_8 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 58 10233750 530167795 = (10233750, 530167795) := by decide +kernel
private theorem other_w141_7045_stage22_9 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 32 10233750 530167795 = (10233750, 530167795) := by decide +kernel
private theorem other_w141_7045_stage22_10 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 26 6 10233750 530167795 = (10233750, 530167795) := by decide +kernel
private theorem other_w141_7045_stage22_11 : pluckerChunk 178 57 57 27 235 12 29 cML_other_w141_7045_stage22 rIL_other_w141_7045_stage22 868 6 0 10233750 530167795 = (10233750, 530167795) := by decide +kernel
private theorem other_w141_7045_stage22 : pluckerUGFast 178 57 57 27 235 12 = (10233750, 530167795) := by
  apply pluckerUGFast_of_chunk cMF_other_w141_7045_stage22 root_other_w141_7045_stage22 cm_other_w141_7045_stage22 rl_other_w141_7045_stage22
  rw [show 57 + 235 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w141_7045_stage22_10]
  exact other_w141_7045_stage22_11
theorem w141_7045_stage22 : skewCheck 2031 2100 25000 12 ⟨131,178,57,57,27,29,142⟩ = true :=
  skewCheck_of_vals stats_w141_7045_stage22 rank_w141_7045_stage22 other_w141_7045_stage22 ug_w141_7045_stage22 (by decide +kernel)

theorem w141_7045_window_dimensions : windowCheck win704641 = true :=
  windowCheck_of_rows (W := win704641) (by decide) (by decide) (by decide) w141_7045_row0 w141_7045_row0 w141_7045_row0 w141_7045_row0 w141_7045_row4 w141_7045_row4 w141_7045_row6 w141_7045_row7 w141_7045_row8 w141_7045_row9 w141_7045_row10 w141_7045_row10

#print axioms w141_7045_window_dimensions

end Koala7000.MiddleBanks
