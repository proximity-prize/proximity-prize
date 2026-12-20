import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats275_88_88_41 : triStatsFast 275 88 88 41 = (467712, 74258520, 26621224) := by decide +kernel

private theorem shapeRank202_275_88_88_41_0 : triRankChunk 202 88 88 41 70 206 0 = 731303 := by decide +kernel
private theorem shapeRank202_275_88_88_41_1 : triRankChunk 202 88 88 41 70 136 731303 = 6151568 := by decide +kernel
private theorem shapeRank202_275_88_88_41_2 : triRankChunk 202 88 88 41 70 66 6151568 = 20214796 := by decide +kernel
private theorem shapeRank202_275_88_88_41_3 : triRankChunk 202 88 88 41 66 0 20214796 = 27362898 := by decide +kernel
theorem shapeRank202_275_88_88_41 : triRankFastB 202 275 88 88 41 = 27362898 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, shapeRank202_275_88_88_41_0]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, shapeRank202_275_88_88_41_1]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, shapeRank202_275_88_88_41_2]
  exact shapeRank202_275_88_88_41_3

private def cML_shapeUG275_88_88_41_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_shapeUG275_88_88_41_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980]
private theorem cMF_shapeUG275_88_88_41_5 : cFastB 88 88 41 363 88 88 = 2016 := by decide +kernel
private theorem root_shapeUG275_88_88_41_5 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_shapeUG275_88_88_41_5 : buildCMid 88 88 41 363 (nmin (275 + 1) 88) 0 = cML_shapeUG275_88_88_41_5 := by decide +kernel
private theorem rl_shapeUG275_88_88_41_5 : buildRInf 5 2016 200 1 = rIL_shapeUG275_88_88_41_5 := by decide +kernel
private theorem shapeUG275_88_88_41_5_0 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 425 0 0 = (447587, 3502190) := by decide +kernel
private theorem shapeUG275_88_88_41_5_1 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 399 447587 3502190 = (3149559, 31541532) := by decide +kernel
private theorem shapeUG275_88_88_41_5_2 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 373 3149559 31541532 = (9839349, 120411156) := by decide +kernel
private theorem shapeUG275_88_88_41_5_3 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 347 9839349 120411156 = (20621995, 315383325) := by decide +kernel
private theorem shapeUG275_88_88_41_5_4 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 321 20621995 315383325 = (31063677, 657538709) := by decide +kernel
private theorem shapeUG275_88_88_41_5_5 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 295 31063677 657538709 = (40348061, 1163165791) := by decide +kernel
private theorem shapeUG275_88_88_41_5_6 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 269 40348061 1163165791 = (48298609, 1796987865) := by decide +kernel
private theorem shapeUG275_88_88_41_5_7 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 243 48298609 1796987865 = (54886411, 2492626965) := by decide +kernel
private theorem shapeUG275_88_88_41_5_8 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 217 54886411 2492626965 = (60111397, 3179225241) := by decide +kernel
private theorem shapeUG275_88_88_41_5_9 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 191 60111397 3179225241 = (63973567, 3785916261) := by decide +kernel
private theorem shapeUG275_88_88_41_5_10 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 165 63973567 3785916261 = (66476522, 4242542198) := by decide +kernel
private theorem shapeUG275_88_88_41_5_11 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 139 66476522 4242542198 = (67730125, 4502504343) := by decide +kernel
private theorem shapeUG275_88_88_41_5_12 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 113 67730125 4502504343 = (68084141, 4584793806) := by decide +kernel
private theorem shapeUG275_88_88_41_5_13 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 87 68084141 4584793806 = (68096122, 4587883244) := by decide +kernel
private theorem shapeUG275_88_88_41_5_14 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 61 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem shapeUG275_88_88_41_5_15 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 35 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem shapeUG275_88_88_41_5_16 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 26 9 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
private theorem shapeUG275_88_88_41_5_17 : pluckerChunk 275 88 88 41 363 5 44 cML_shapeUG275_88_88_41_5 rIL_shapeUG275_88_88_41_5 2016 9 0 68096122 4587883244 = (68096122, 4587883244) := by decide +kernel
theorem shapeUG275_88_88_41_5 : pluckerUGFast 275 88 88 41 363 5 = (68096122, 4587883244) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG275_88_88_41_5 root_shapeUG275_88_88_41_5 cm_shapeUG275_88_88_41_5 rl_shapeUG275_88_88_41_5
  rw [show 88 + 363 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_0]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_1]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_2]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_3]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_4]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_5]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_6]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_7]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_8]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_9]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_10]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_11]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_12]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_13]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_14]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_15]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG275_88_88_41_5_16]
  exact shapeUG275_88_88_41_5_17

end Koala7000.MiddleBanks
