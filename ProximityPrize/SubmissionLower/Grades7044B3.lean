import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m366_498_162_162_78_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3712, 3789, 3865, 3940, 4014, 4087, 4159, 4230, 4300, 4369, 4437, 4504, 4570, 4635, 4699, 4762, 4824, 4885, 4945, 5004, 5062, 5119, 5175, 5230, 5284, 5337, 5389, 5440, 5490, 5539, 5587, 5634, 5680, 5725, 5769, 5812, 5854, 5895, 5935, 5974, 6012, 6049, 6085, 6120, 6154, 6187, 6219, 6250, 6280, 6309, 6337, 6364, 6390, 6415, 6439, 6462, 6484, 6505, 6525, 6544, 6562, 6579, 6595, 6610, 6624, 6637, 6649, 6660, 6670, 6679, 6687, 6694, 6700, 6705, 6709, 6712, 6714]
private def rIL_m366_498_162_162_78_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415, 5490, 5565, 5641, 5717, 5794, 5871, 5949, 6027, 6106, 6185, 6265, 6345, 6426, 6507, 6589, 6671]
private theorem hMF_m366_498_162_162_78_9 : cFastB 162 162 78 660 162 162 = 6715 := by decide +kernel
private theorem hsB_m366_498_162_162_78_9 : Nat.sqrt 6715 = 81 := by decide +kernel
private theorem hML_m366_498_162_162_78_9 : buildCMid 162 162 78 660 (nmin (498 + 1) 162) 0 = cML_m366_498_162_162_78_9 := by decide +kernel
private theorem hRL_m366_498_162_162_78_9 : buildRInf 9 6715 200 1 = rIL_m366_498_162_162_78_9 := by decide +kernel
theorem hTS_m366_498_162_162_78_9 : triStatsFast 498 162 162 78 = (2806870, 808821750, 294947290) := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_0 : triRankChunk 366 162 162 78 50 449 0 = 598586 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_1 : triRankChunk 366 162 162 78 50 399 598586 = 4049672 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_2 : triRankChunk 366 162 162 78 50 349 4049672 = 13673700 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_3 : triRankChunk 366 162 162 78 50 299 13673700 = 32887311 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_4 : triRankChunk 366 162 162 78 50 249 32887311 = 65082060 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_5 : triRankChunk 366 162 162 78 50 199 65082060 = 112991175 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_6 : triRankChunk 366 162 162 78 50 149 112991175 = 177525680 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_7 : triRankChunk 366 162 162 78 50 99 177525680 = 248056905 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_8 : triRankChunk 366 162 162 78 50 49 248056905 = 289357845 := by decide +kernel
private theorem hTR_m366_498_162_162_78_9_9 : triRankChunk 366 162 162 78 49 0 289357845 = 296230095 := by decide +kernel
theorem hTR_m366_498_162_162_78_9 : triRankFastB 366 498 162 162 78 = 296230095 := by
  apply triRankFastB_of_chunk
  rw [show 498 + 1 = 50 + 449 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_0]
  rw [show 449 = 50 + 399 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_1]
  rw [show 399 = 50 + 349 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_2]
  rw [show 349 = 50 + 299 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_3]
  rw [show 299 = 50 + 249 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_4]
  rw [show 249 = 50 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_5]
  rw [show 199 = 50 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_6]
  rw [show 149 = 50 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_7]
  rw [show 99 = 50 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_m366_498_162_162_78_9_8]
  exact hTR_m366_498_162_162_78_9_9
private theorem hPK_m366_498_162_162_78_9_0 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 794 0 0 = (1018300, 12205076) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_1 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 766 1018300 12205076 = (7349093, 105311498) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_2 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 738 7349093 105311498 = (23500771, 392355847) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_3 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 710 23500771 392355847 = (53418291, 1019162144) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_4 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 682 53418291 1019162144 = (100483176, 2158445128) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_5 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 654 100483176 2158445128 = (167018634, 4003372431) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_6 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 626 167018634 4003372431 = (238533339, 6734937434) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_7 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 598 238533339 6734937434 = (306756044, 10510810796) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_8 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 570 306756044 10510810796 = (370859720, 15438156986) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_9 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 542 370859720 15438156986 = (430191834, 21486980385) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_10 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 514 430191834 21486980385 = (484384725, 28484484449) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_11 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 486 484384725 28484484449 = (533318211, 36167915491) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_12 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 458 533318211 36167915491 = (576987137, 44243627989) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_13 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 430 576987137 44243627989 = (615391503, 52416806583) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_14 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 402 615391503 52416806583 = (648531309, 60392635913) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_15 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 374 648531309 60392635913 = (676406555, 67876300619) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_16 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 346 676406555 67876300619 = (699017241, 74572985341) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_17 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 318 699017241 74572985341 = (716366496, 80188938573) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_18 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 290 716366496 80188938573 = (728606248, 84485165142) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_19 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 262 728606248 84485165142 = (736254504, 87379038580) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_20 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 234 736254504 87379038580 = (740145440, 88960672044) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_21 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 206 740145440 88960672044 = (741420560, 89517335956) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_22 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 178 741420560 89517335956 = (741520240, 89563929811) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_23 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 150 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_24 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 122 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_25 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 94 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_26 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 66 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_27 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 38 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_28 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 28 10 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
private theorem hPK_m366_498_162_162_78_9_29 : pluckerChunk 498 162 162 78 660 9 81 cML_m366_498_162_162_78_9 rIL_m366_498_162_162_78_9 6715 10 0 741520240 89563929811 = (741520240, 89563929811) := by decide +kernel
theorem hPK_m366_498_162_162_78_9 : pluckerUGFast 498 162 162 78 660 9 = (741520240, 89563929811) := by
  apply pluckerUGFast_of_chunk hMF_m366_498_162_162_78_9 hsB_m366_498_162_162_78_9 hML_m366_498_162_162_78_9 hRL_m366_498_162_162_78_9
  rw [show 162 + 660 = 28 + 794 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_0]
  rw [show 794 = 28 + 766 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_1]
  rw [show 766 = 28 + 738 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_2]
  rw [show 738 = 28 + 710 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_3]
  rw [show 710 = 28 + 682 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_4]
  rw [show 682 = 28 + 654 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_5]
  rw [show 654 = 28 + 626 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_6]
  rw [show 626 = 28 + 598 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_7]
  rw [show 598 = 28 + 570 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_8]
  rw [show 570 = 28 + 542 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_9]
  rw [show 542 = 28 + 514 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_10]
  rw [show 514 = 28 + 486 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_11]
  rw [show 486 = 28 + 458 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_12]
  rw [show 458 = 28 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_13]
  rw [show 430 = 28 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_14]
  rw [show 402 = 28 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_15]
  rw [show 374 = 28 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_16]
  rw [show 346 = 28 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_17]
  rw [show 318 = 28 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_18]
  rw [show 290 = 28 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_19]
  rw [show 262 = 28 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_20]
  rw [show 234 = 28 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_21]
  rw [show 206 = 28 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_22]
  rw [show 178 = 28 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_23]
  rw [show 150 = 28 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_24]
  rw [show 122 = 28 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_25]
  rw [show 94 = 28 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_26]
  rw [show 66 = 28 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_27]
  rw [show 38 = 28 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m366_498_162_162_78_9_28]
  exact hPK_m366_498_162_162_78_9_29

private def cML_m164_223_72_72_36_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_m164_223_72_72_36_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906, 949, 992, 1036, 1080, 1125, 1170, 1216, 1262, 1309, 1356]
private theorem hMF_m164_223_72_72_36_24 : cFastB 72 72 36 295 72 72 = 1369 := by decide +kernel
private theorem hsB_m164_223_72_72_36_24 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem hML_m164_223_72_72_36_24 : buildCMid 72 72 36 295 (nmin (223 + 1) 72) 0 = cML_m164_223_72_72_36_24 := by decide +kernel
private theorem hRL_m164_223_72_72_36_24 : buildRInf 24 1369 200 1 = rIL_m164_223_72_72_36_24 := by decide +kernel
theorem hTS_m164_223_72_72_36_24 : triStatsFast 223 72 72 36 = (257372, 33173608, 11999988) := by decide +kernel
private theorem hTR_m164_223_72_72_36_24_0 : triRankChunk 164 72 72 36 80 144 0 = 954704 := by decide +kernel
private theorem hTR_m164_223_72_72_36_24_1 : triRankChunk 164 72 72 36 80 64 954704 = 7681395 := by decide +kernel
private theorem hTR_m164_223_72_72_36_24_2 : triRankChunk 164 72 72 36 64 0 7681395 = 12238265 := by decide +kernel
theorem hTR_m164_223_72_72_36_24 : triRankFastB 164 223 72 72 36 = 12238265 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_24_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_24_1]
  exact hTR_m164_223_72_72_36_24_2
private theorem hPK_m164_223_72_72_36_24_0 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 327 0 0 = (1079701, 30241769) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_1 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 287 1079701 30241769 = (7182106, 230238236) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_2 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 247 7182106 230238236 = (14213716, 644940715) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_3 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 207 14213716 644940715 = (19056176, 1122716375) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_4 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 167 19056176 1122716375 = (21708236, 1488477173) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_5 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 127 21708236 1488477173 = (22343446, 1599284875) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_6 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 87 22343446 1599284875 = (22344577, 1599526905) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_7 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 47 22344577 1599526905 = (22344577, 1599526905) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_8 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 40 7 22344577 1599526905 = (22344577, 1599526905) := by decide +kernel
private theorem hPK_m164_223_72_72_36_24_9 : pluckerChunk 223 72 72 36 295 24 37 cML_m164_223_72_72_36_24 rIL_m164_223_72_72_36_24 1369 7 0 22344577 1599526905 = (22344577, 1599526905) := by decide +kernel
theorem hPK_m164_223_72_72_36_24 : pluckerUGFast 223 72 72 36 295 24 = (22344577, 1599526905) := by
  apply pluckerUGFast_of_chunk hMF_m164_223_72_72_36_24 hsB_m164_223_72_72_36_24 hML_m164_223_72_72_36_24 hRL_m164_223_72_72_36_24
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_24_8]
  exact hPK_m164_223_72_72_36_24_9

private def cML_m154_210_67_67_30_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_m154_210_67_67_30_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167]
private theorem hMF_m154_210_67_67_30_10 : cFastB 67 67 30 277 67 67 = 1178 := by decide +kernel
private theorem hsB_m154_210_67_67_30_10 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_m154_210_67_67_30_10 : buildCMid 67 67 30 277 (nmin (210 + 1) 67) 0 = cML_m154_210_67_67_30_10 := by decide +kernel
private theorem hRL_m154_210_67_67_30_10 : buildRInf 10 1178 200 1 = rIL_m154_210_67_67_30_10 := by decide +kernel
theorem hTS_m154_210_67_67_30_10 : triStatsFast 210 67 67 30 = (209095, 25339369, 9024813) := by decide +kernel
private theorem hTR_m154_210_67_67_30_10_0 : triRankChunk 154 67 67 30 80 131 0 = 849300 := by decide +kernel
private theorem hTR_m154_210_67_67_30_10_1 : triRankChunk 154 67 67 30 80 51 849300 = 6811444 := by decide +kernel
private theorem hTR_m154_210_67_67_30_10_2 : triRankChunk 154 67 67 30 51 0 6811444 = 9324413 := by decide +kernel
theorem hTR_m154_210_67_67_30_10 : triRankFastB 154 210 67 67 30 = 9324413 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_210_67_67_30_10_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_210_67_67_30_10_1]
  exact hTR_m154_210_67_67_30_10_2
private theorem hPK_m154_210_67_67_30_10_0 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 304 0 0 = (1085651, 15209094) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_1 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 264 1085651 15209094 = (6923500, 128392813) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_2 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 224 6923500 128392813 = (13135496, 407139630) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_3 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 184 13135496 407139630 = (17482976, 771964290) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_4 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 144 17482976 771964290 = (19945656, 1074643350) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_5 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 104 19945656 1074643350 = (20652071, 1187085185) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_6 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 64 20652071 1187085185 = (20662930, 1189186160) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_7 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 40 24 20662930 1189186160 = (20662930, 1189186160) := by decide +kernel
private theorem hPK_m154_210_67_67_30_10_8 : pluckerChunk 210 67 67 30 277 10 34 cML_m154_210_67_67_30_10 rIL_m154_210_67_67_30_10 1178 24 0 20662930 1189186160 = (20662930, 1189186160) := by decide +kernel
theorem hPK_m154_210_67_67_30_10 : pluckerUGFast 210 67 67 30 277 10 = (20662930, 1189186160) := by
  apply pluckerUGFast_of_chunk hMF_m154_210_67_67_30_10 hsB_m154_210_67_67_30_10 hML_m154_210_67_67_30_10 hRL_m154_210_67_67_30_10
  rw [show 67 + 277 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_0]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_1]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_2]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_3]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_4]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_5]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_6]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_10_7]
  exact hPK_m154_210_67_67_30_10_8

private def cML_m147_200_63_63_29_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_m147_200_63_63_29_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_m147_200_63_63_29_47 : cFastB 63 63 29 263 63 63 = 1050 := by decide +kernel
private theorem hsB_m147_200_63_63_29_47 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_m147_200_63_63_29_47 : buildCMid 63 63 29 263 (nmin (200 + 1) 63) 0 = cML_m147_200_63_63_29_47 := by decide +kernel
private theorem hRL_m147_200_63_63_29_47 : buildRInf 47 1050 200 1 = rIL_m147_200_63_63_29_47 := by decide +kernel
theorem hTS_m147_200_63_63_29_47 : triStatsFast 200 63 63 29 = (177975, 20507725, 7239185) := by decide +kernel
private theorem hTR_m147_200_63_63_29_47_0 : triRankChunk 147 63 63 29 80 121 0 = 799413 := by decide +kernel
private theorem hTR_m147_200_63_63_29_47_1 : triRankChunk 147 63 63 29 80 41 799413 = 6211826 := by decide +kernel
private theorem hTR_m147_200_63_63_29_47_2 : triRankChunk 147 63 63 29 41 0 6211826 = 7618344 := by decide +kernel
theorem hTR_m147_200_63_63_29_47 : triRankFastB 147 200 63 63 29 = 7618344 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_m147_200_63_63_29_47_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_m147_200_63_63_29_47_1]
  exact hTR_m147_200_63_63_29_47_2
private theorem hPK_m147_200_63_63_29_47_0 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 286 0 0 = (806001, 41123598) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_1 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 246 806001 41123598 = (4692021, 268220758) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_2 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 206 4692021 268220758 = (7965581, 564421978) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_3 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 166 7965581 564421978 = (9559291, 770564610) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_4 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 126 9559291 770564610 = (9768946, 804892331) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_5 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 86 9768946 804892331 = (9768946, 804892331) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_6 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 46 9768946 804892331 = (9768946, 804892331) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_7 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 40 6 9768946 804892331 = (9768946, 804892331) := by decide +kernel
private theorem hPK_m147_200_63_63_29_47_8 : pluckerChunk 200 63 63 29 263 47 32 cML_m147_200_63_63_29_47 rIL_m147_200_63_63_29_47 1050 6 0 9768946 804892331 = (9768946, 804892331) := by decide +kernel
theorem hPK_m147_200_63_63_29_47 : pluckerUGFast 200 63 63 29 263 47 = (9768946, 804892331) := by
  apply pluckerUGFast_of_chunk hMF_m147_200_63_63_29_47 hsB_m147_200_63_63_29_47 hML_m147_200_63_63_29_47 hRL_m147_200_63_63_29_47
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_47_7]
  exact hPK_m147_200_63_63_29_47_8

private def cML_m140_191_59_59_27_40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_m140_191_59_59_27_40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_m140_191_59_59_27_40 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem hsB_m140_191_59_59_27_40 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_m140_191_59_59_27_40 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_m140_191_59_59_27_40 := by decide +kernel
private theorem hRL_m140_191_59_59_27_40 : buildRInf 40 924 200 1 = rIL_m140_191_59_59_27_40 := by decide +kernel
theorem hTS_m140_191_59_59_27_40 : triStatsFast 191 59 59 27 = (150150, 16482004, 5718608) := by decide +kernel
private theorem hTR_m140_191_59_59_27_40_0 : triRankChunk 140 59 59 27 80 112 0 = 717202 := by decide +kernel
private theorem hTR_m140_191_59_59_27_40_1 : triRankChunk 140 59 59 27 80 32 717202 = 5425238 := by decide +kernel
private theorem hTR_m140_191_59_59_27_40_2 : triRankChunk 140 59 59 27 32 0 5425238 = 6121675 := by decide +kernel
theorem hTR_m140_191_59_59_27_40 : triRankFastB 140 191 59 59 27 = 6121675 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_59_59_27_40_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_59_59_27_40_1]
  exact hTR_m140_191_59_59_27_40_2
private theorem hPK_m140_191_59_59_27_40_0 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 40 269 0 0 = (794101, 34958313) := by decide +kernel
private theorem hPK_m140_191_59_59_27_40_1 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 40 229 794101 34958313 = (4336100, 222401832) := by decide +kernel
private theorem hPK_m140_191_59_59_27_40_2 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 40 189 4336100 222401832 = (7085660, 461343272) := by decide +kernel
private theorem hPK_m140_191_59_59_27_40_3 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 40 149 7085660 461343272 = (8357230, 620925347) := by decide +kernel
private theorem hPK_m140_191_59_59_27_40_4 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 40 109 8357230 620925347 = (8484071, 641121616) := by decide +kernel
private theorem hPK_m140_191_59_59_27_40_5 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 40 69 8484071 641121616 = (8484071, 641121616) := by decide +kernel
private theorem hPK_m140_191_59_59_27_40_6 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 40 29 8484071 641121616 = (8484071, 641121616) := by decide +kernel
private theorem hPK_m140_191_59_59_27_40_7 : pluckerChunk 191 59 59 27 250 40 30 cML_m140_191_59_59_27_40 rIL_m140_191_59_59_27_40 924 29 0 8484071 641121616 = (8484071, 641121616) := by decide +kernel
theorem hPK_m140_191_59_59_27_40 : pluckerUGFast 191 59 59 27 250 40 = (8484071, 641121616) := by
  apply pluckerUGFast_of_chunk hMF_m140_191_59_59_27_40 hsB_m140_191_59_59_27_40 hML_m140_191_59_59_27_40 hRL_m140_191_59_59_27_40
  rw [show 59 + 250 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_40_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_40_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_40_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_40_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_40_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_40_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_40_6]
  exact hPK_m140_191_59_59_27_40_7

private def cML_m135_184_58_58_26_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_m135_184_58_58_26_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_m135_184_58_58_26_36 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem hsB_m135_184_58_58_26_36 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_m135_184_58_58_26_36 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_m135_184_58_58_26_36 := by decide +kernel
private theorem hRL_m135_184_58_58_26_36 : buildRInf 36 891 200 1 = rIL_m135_184_58_58_26_36 := by decide +kernel
theorem hTS_m135_184_58_58_26_36 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem hTR_m135_184_58_58_26_36_0 : triRankChunk 135 58 58 26 80 105 0 = 737274 := by decide +kernel
private theorem hTR_m135_184_58_58_26_36_1 : triRankChunk 135 58 58 26 80 25 737274 = 5111454 := by decide +kernel
private theorem hTR_m135_184_58_58_26_36_2 : triRankChunk 135 58 58 26 25 0 5111454 = 5453679 := by decide +kernel
theorem hTR_m135_184_58_58_26_36 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_26_36_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_26_36_1]
  exact hTR_m135_184_58_58_26_36_2
private theorem hPK_m135_184_58_58_26_36_0 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 40 260 0 0 = (776251, 31068392) := by decide +kernel
private theorem hPK_m135_184_58_58_26_36_1 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 40 220 776251 31068392 = (4141964, 197116329) := by decide +kernel
private theorem hPK_m135_184_58_58_26_36_2 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 40 180 4141964 197116329 = (6671544, 408955349) := by decide +kernel
private theorem hPK_m135_184_58_58_26_36_3 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 40 140 6671544 408955349 = (7776820, 543909841) := by decide +kernel
private theorem hPK_m135_184_58_58_26_36_4 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 40 100 7776820 543909841 = (7858572, 556636354) := by decide +kernel
private theorem hPK_m135_184_58_58_26_36_5 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 40 60 7858572 556636354 = (7858572, 556636354) := by decide +kernel
private theorem hPK_m135_184_58_58_26_36_6 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 40 20 7858572 556636354 = (7858572, 556636354) := by decide +kernel
private theorem hPK_m135_184_58_58_26_36_7 : pluckerChunk 184 58 58 26 242 36 29 cML_m135_184_58_58_26_36 rIL_m135_184_58_58_26_36 891 20 0 7858572 556636354 = (7858572, 556636354) := by decide +kernel
theorem hPK_m135_184_58_58_26_36 : pluckerUGFast 184 58 58 26 242 36 = (7858572, 556636354) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_58_58_26_36 hsB_m135_184_58_58_26_36 hML_m135_184_58_58_26_36 hRL_m135_184_58_58_26_36
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_36_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_36_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_36_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_36_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_36_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_36_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_36_6]
  exact hPK_m135_184_58_58_26_36_7

private def cML_m134_183_55_55_22_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_m134_183_55_55_22_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781]
private theorem hMF_m134_183_55_55_22_24 : cFastB 55 55 22 238 55 55 = 782 := by decide +kernel
private theorem hsB_m134_183_55_55_22_24 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem hML_m134_183_55_55_22_24 : buildCMid 55 55 22 238 (nmin (183 + 1) 55) 0 = cML_m134_183_55_55_22_24 := by decide +kernel
private theorem hRL_m134_183_55_55_22_24 : buildRInf 24 782 200 1 = rIL_m134_183_55_55_22_24 := by decide +kernel
theorem hTS_m134_183_55_55_22_24 : triStatsFast 183 55 55 22 = (122383, 12825973, 4285314) := by decide +kernel
private theorem hTR_m134_183_55_55_22_24_0 : triRankChunk 134 55 55 22 80 104 0 = 621697 := by decide +kernel
private theorem hTR_m134_183_55_55_22_24_1 : triRankChunk 134 55 55 22 80 24 621697 = 4492712 := by decide +kernel
private theorem hTR_m134_183_55_55_22_24_2 : triRankChunk 134 55 55 22 24 0 4492712 = 4796151 := by decide +kernel
theorem hTR_m134_183_55_55_22_24 : triRankFastB 134 183 55 55 22 = 4796151 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_55_55_22_24_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_55_55_22_24_1]
  exact hTR_m134_183_55_55_22_24_2
private theorem hPK_m134_183_55_55_22_24_0 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 40 253 0 0 = (841701, 23584209) := by decide +kernel
private theorem hPK_m134_183_55_55_22_24_1 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 40 213 841701 23584209 = (4220240, 154701336) := by decide +kernel
private theorem hPK_m134_183_55_55_22_24_2 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 40 173 4220240 154701336 = (6742400, 343136076) := by decide +kernel
private theorem hPK_m134_183_55_55_22_24_3 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 40 133 6742400 343136076 = (8013360, 487482564) := by decide +kernel
private theorem hPK_m134_183_55_55_22_24_4 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 40 93 8013360 487482564 = (8203174, 515478706) := by decide +kernel
private theorem hPK_m134_183_55_55_22_24_5 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 40 53 8203174 515478706 = (8203174, 515478706) := by decide +kernel
private theorem hPK_m134_183_55_55_22_24_6 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 40 13 8203174 515478706 = (8203174, 515478706) := by decide +kernel
private theorem hPK_m134_183_55_55_22_24_7 : pluckerChunk 183 55 55 22 238 24 27 cML_m134_183_55_55_22_24 rIL_m134_183_55_55_22_24 782 13 0 8203174 515478706 = (8203174, 515478706) := by decide +kernel
theorem hPK_m134_183_55_55_22_24 : pluckerUGFast 183 55 55 22 238 24 = (8203174, 515478706) := by
  apply pluckerUGFast_of_chunk hMF_m134_183_55_55_22_24 hsB_m134_183_55_55_22_24 hML_m134_183_55_55_22_24 hRL_m134_183_55_55_22_24
  rw [show 55 + 238 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_24_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_24_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_24_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_24_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_24_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_24_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_24_6]
  exact hPK_m134_183_55_55_22_24_7

private def cML_m129_176_53_53_20_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 524, 543, 561, 578, 594, 609, 623, 636, 648, 659, 669, 678, 686, 693, 699, 704, 708, 711, 713]
private def rIL_m129_176_53_53_20_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem hMF_m129_176_53_53_20_20 : cFastB 53 53 20 229 53 53 = 714 := by decide +kernel
private theorem hsB_m129_176_53_53_20_20 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem hML_m129_176_53_53_20_20 : buildCMid 53 53 20 229 (nmin (176 + 1) 53) 0 = cML_m129_176_53_53_20_20 := by decide +kernel
private theorem hRL_m129_176_53_53_20_20 : buildRInf 20 714 200 1 = rIL_m129_176_53_53_20_20 := by decide +kernel
theorem hTS_m129_176_53_53_20_20 : triStatsFast 176 53 53 20 = (107457, 10832570, 3595508) := by decide +kernel
private theorem hTR_m129_176_53_53_20_20_0 : triRankChunk 129 53 53 20 80 97 0 = 599434 := by decide +kernel
private theorem hTR_m129_176_53_53_20_20_1 : triRankChunk 129 53 53 20 80 17 599434 = 3947358 := by decide +kernel
private theorem hTR_m129_176_53_53_20_20_2 : triRankChunk 129 53 53 20 17 0 3947358 = 4060731 := by decide +kernel
theorem hTR_m129_176_53_53_20_20 : triRankFastB 129 176 53 53 20 = 4060731 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_m129_176_53_53_20_20_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_m129_176_53_53_20_20_1]
  exact hTR_m129_176_53_53_20_20_2
private theorem hPK_m129_176_53_53_20_20_0 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 40 242 0 0 = (823851, 19789488) := by decide +kernel
private theorem hPK_m129_176_53_53_20_20_1 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 40 202 823851 19789488 = (3891454, 129573385) := by decide +kernel
private theorem hPK_m129_176_53_53_20_20_2 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 40 162 3891454 129573385 = (6087094, 288481325) := by decide +kernel
private theorem hPK_m129_176_53_53_20_20_3 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 40 122 6087094 288481325 = (7140350, 405414122) := by decide +kernel
private theorem hPK_m129_176_53_53_20_20_4 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 40 82 7140350 405414122 = (7262695, 423080784) := by decide +kernel
private theorem hPK_m129_176_53_53_20_20_5 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 40 42 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem hPK_m129_176_53_53_20_20_6 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 40 2 7262695 423080784 = (7262695, 423080784) := by decide +kernel
private theorem hPK_m129_176_53_53_20_20_7 : pluckerChunk 176 53 53 20 229 20 26 cML_m129_176_53_53_20_20 rIL_m129_176_53_53_20_20 714 2 0 7262695 423080784 = (7262695, 423080784) := by decide +kernel
theorem hPK_m129_176_53_53_20_20 : pluckerUGFast 176 53 53 20 229 20 = (7262695, 423080784) := by
  apply pluckerUGFast_of_chunk hMF_m129_176_53_53_20_20 hsB_m129_176_53_53_20_20 hML_m129_176_53_53_20_20 hRL_m129_176_53_53_20_20
  rw [show 53 + 229 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_20_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_20_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_20_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_20_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_20_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_20_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m129_176_53_53_20_20_6]
  exact hPK_m129_176_53_53_20_20_7

private def cML_m118_161_49_49_19_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_m118_161_49_49_19_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem hMF_m118_161_49_49_19_19 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem hsB_m118_161_49_49_19_19 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem hML_m118_161_49_49_19_19 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_m118_161_49_49_19_19 := by decide +kernel
private theorem hRL_m118_161_49_49_19_19 : buildRInf 19 620 200 1 = rIL_m118_161_49_49_19_19 := by decide +kernel
theorem hTS_m118_161_49_49_19_19 : triStatsFast 161 49 49 19 = (85250, 7871830, 2645410) := by decide +kernel
private theorem hTR_m118_161_49_49_19_19_0 : triRankChunk 118 49 49 19 80 82 0 = 580646 := by decide +kernel
private theorem hTR_m118_161_49_49_19_19_1 : triRankChunk 118 49 49 19 80 2 580646 = 2942042 := by decide +kernel
private theorem hTR_m118_161_49_49_19_19_2 : triRankChunk 118 49 49 19 2 0 2942042 = 2942511 := by decide +kernel
theorem hTR_m118_161_49_49_19_19 : triRankFastB 118 161 49 49 19 = 2942511 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_m118_161_49_49_19_19_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_m118_161_49_49_19_19_1]
  exact hTR_m118_161_49_49_19_19_2
private theorem hPK_m118_161_49_49_19_19_0 : pluckerChunk 161 49 49 19 210 19 24 cML_m118_161_49_49_19_19 rIL_m118_161_49_49_19_19 620 40 219 0 0 = (740551, 17051991) := by decide +kernel
private theorem hPK_m118_161_49_49_19_19_1 : pluckerChunk 161 49 49 19 210 19 24 cML_m118_161_49_49_19_19 rIL_m118_161_49_49_19_19 620 40 179 740551 17051991 = (3141011, 105255876) := by decide +kernel
private theorem hPK_m118_161_49_49_19_19_2 : pluckerChunk 161 49 49 19 210 19 24 cML_m118_161_49_49_19_19 rIL_m118_161_49_49_19_19 620 40 139 3141011 105255876 = (4664011, 218617676) := by decide +kernel
private theorem hPK_m118_161_49_49_19_19_3 : pluckerChunk 161 49 49 19 210 19 24 cML_m118_161_49_49_19_19 rIL_m118_161_49_49_19_19 620 40 99 4664011 218617676 = (5201572, 278560501) := by decide +kernel
private theorem hPK_m118_161_49_49_19_19_4 : pluckerChunk 161 49 49 19 210 19 24 cML_m118_161_49_49_19_19 rIL_m118_161_49_49_19_19 620 40 59 5201572 278560501 = (5211001, 279928887) := by decide +kernel
private theorem hPK_m118_161_49_49_19_19_5 : pluckerChunk 161 49 49 19 210 19 24 cML_m118_161_49_49_19_19 rIL_m118_161_49_49_19_19 620 40 19 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem hPK_m118_161_49_49_19_19_6 : pluckerChunk 161 49 49 19 210 19 24 cML_m118_161_49_49_19_19 rIL_m118_161_49_49_19_19 620 19 0 5211001 279928887 = (5211001, 279928887) := by decide +kernel
theorem hPK_m118_161_49_49_19_19 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := by
  apply pluckerUGFast_of_chunk hMF_m118_161_49_49_19_19 hsB_m118_161_49_49_19_19 hML_m118_161_49_49_19_19 hRL_m118_161_49_49_19_19
  rw [show 49 + 210 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_m118_161_49_49_19_19_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_m118_161_49_49_19_19_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_m118_161_49_49_19_19_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_m118_161_49_49_19_19_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_m118_161_49_49_19_19_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_m118_161_49_49_19_19_5]
  exact hPK_m118_161_49_49_19_19_6

private def cML_m100_137_41_41_16_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_m100_137_41_41_16_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem hMF_m100_137_41_41_16_16 : cFastB 41 41 16 178 41 41 = 442 := by decide +kernel
private theorem hsB_m100_137_41_41_16_16 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem hML_m100_137_41_41_16_16 : buildCMid 41 41 16 178 (nmin (137 + 1) 41) 0 = cML_m100_137_41_41_16_16 := by decide +kernel
private theorem hRL_m100_137_41_41_16_16 : buildRInf 16 442 200 1 = rIL_m100_137_41_41_16_16 := by decide +kernel
theorem hTS_m100_137_41_41_16_16 : triStatsFast 137 41 41 16 = (51935, 4072146, 1348797) := by decide +kernel
private theorem hTR_m100_137_41_41_16_16_0 : triRankChunk 100 41 41 16 80 58 0 = 484337 := by decide +kernel
private theorem hTR_m100_137_41_41_16_16_1 : triRankChunk 100 41 41 16 58 0 484337 = 1517291 := by decide +kernel
theorem hTR_m100_137_41_41_16_16 : triRankFastB 100 137 41 41 16 = 1517291 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_m100_137_41_41_16_16_0]
  exact hTR_m100_137_41_41_16_16_1
private theorem hPK_m100_137_41_41_16_16_0 : pluckerChunk 137 41 41 16 178 16 21 cML_m100_137_41_41_16_16 rIL_m100_137_41_41_16_16 442 40 179 0 0 = (611928, 12292090) := by decide +kernel
private theorem hPK_m100_137_41_41_16_16_1 : pluckerChunk 137 41 41 16 178 16 21 cML_m100_137_41_41_16_16 rIL_m100_137_41_41_16_16 442 40 139 611928 12292090 = (1978166, 65222928) := by decide +kernel
private theorem hPK_m100_137_41_41_16_16_2 : pluckerChunk 137 41 41 16 178 16 21 cML_m100_137_41_41_16_16 rIL_m100_137_41_41_16_16 442 40 99 1978166 65222928 = (2639206, 116215942) := by decide +kernel
private theorem hPK_m100_137_41_41_16_16_3 : pluckerChunk 137 41 41 16 178 16 21 cML_m100_137_41_41_16_16 rIL_m100_137_41_41_16_16 442 40 59 2639206 116215942 = (2713850, 124367983) := by decide +kernel
private theorem hPK_m100_137_41_41_16_16_4 : pluckerChunk 137 41 41 16 178 16 21 cML_m100_137_41_41_16_16 rIL_m100_137_41_41_16_16 442 40 19 2713850 124367983 = (2713850, 124367983) := by decide +kernel
private theorem hPK_m100_137_41_41_16_16_5 : pluckerChunk 137 41 41 16 178 16 21 cML_m100_137_41_41_16_16 rIL_m100_137_41_41_16_16 442 19 0 2713850 124367983 = (2713850, 124367983) := by decide +kernel
theorem hPK_m100_137_41_41_16_16 : pluckerUGFast 137 41 41 16 178 16 = (2713850, 124367983) := by
  apply pluckerUGFast_of_chunk hMF_m100_137_41_41_16_16 hsB_m100_137_41_41_16_16 hML_m100_137_41_41_16_16 hRL_m100_137_41_41_16_16
  rw [show 41 + 178 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_16_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_16_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_16_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_16_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_16_4]
  exact hPK_m100_137_41_41_16_16_5

private def cML_m93_127_38_38_15_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_m93_127_38_38_15_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377]
private theorem hMF_m93_127_38_38_15_13 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem hsB_m93_127_38_38_15_13 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_m93_127_38_38_15_13 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_m93_127_38_38_15_13 := by decide +kernel
private theorem hRL_m93_127_38_38_15_13 : buildRInf 13 384 200 1 = rIL_m93_127_38_38_15_13 := by decide +kernel
theorem hTS_m93_127_38_38_15_13 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem hTR_m93_127_38_38_15_13_0 : triRankChunk 93 38 38 15 80 48 0 = 461430 := by decide +kernel
private theorem hTR_m93_127_38_38_15_13_1 : triRankChunk 93 38 38 15 48 0 461430 = 1142870 := by decide +kernel
theorem hTR_m93_127_38_38_15_13 : triRankFastB 93 127 38 38 15 = 1142870 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_m93_127_38_38_15_13_0]
  exact hTR_m93_127_38_38_15_13_1
private theorem hPK_m93_127_38_38_15_13_0 : pluckerChunk 127 38 38 15 165 13 19 cML_m93_127_38_38_15_13 rIL_m93_127_38_38_15_13 384 40 163 0 0 = (565363, 9713118) := by decide +kernel
private theorem hPK_m93_127_38_38_15_13_1 : pluckerChunk 127 38 38 15 165 13 19 cML_m93_127_38_38_15_13 rIL_m93_127_38_38_15_13 384 40 123 565363 9713118 = (1632576, 50127336) := by decide +kernel
private theorem hPK_m93_127_38_38_15_13_2 : pluckerChunk 127 38 38 15 165 13 19 cML_m93_127_38_38_15_13 rIL_m93_127_38_38_15_13 384 40 83 1632576 50127336 = (2085697, 84381629) := by decide +kernel
private theorem hPK_m93_127_38_38_15_13_3 : pluckerChunk 127 38 38 15 165 13 19 cML_m93_127_38_38_15_13 rIL_m93_127_38_38_15_13 384 40 43 2085697 84381629 = (2109277, 86900177) := by decide +kernel
private theorem hPK_m93_127_38_38_15_13_4 : pluckerChunk 127 38 38 15 165 13 19 cML_m93_127_38_38_15_13 rIL_m93_127_38_38_15_13 384 40 3 2109277 86900177 = (2109277, 86900177) := by decide +kernel
private theorem hPK_m93_127_38_38_15_13_5 : pluckerChunk 127 38 38 15 165 13 19 cML_m93_127_38_38_15_13 rIL_m93_127_38_38_15_13 384 3 0 2109277 86900177 = (2109277, 86900177) := by decide +kernel
theorem hPK_m93_127_38_38_15_13 : pluckerUGFast 127 38 38 15 165 13 = (2109277, 86900177) := by
  apply pluckerUGFast_of_chunk hMF_m93_127_38_38_15_13 hsB_m93_127_38_38_15_13 hML_m93_127_38_38_15_13 hRL_m93_127_38_38_15_13
  rw [show 38 + 165 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_13_0]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_13_1]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_13_2]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_13_3]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_13_4]
  exact hPK_m93_127_38_38_15_13_5

private def cML_m80_109_34_34_16_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_m80_109_34_34_16_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316]
private theorem hMF_m80_109_34_34_16_5 : cFastB 34 34 16 143 34 34 = 323 := by decide +kernel
private theorem hsB_m80_109_34_34_16_5 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem hML_m80_109_34_34_16_5 : buildCMid 34 34 16 143 (nmin (109 + 1) 34) 0 = cML_m80_109_34_34_16_5 := by decide +kernel
private theorem hRL_m80_109_34_34_16_5 : buildRInf 5 323 200 1 = rIL_m80_109_34_34_16_5 := by decide +kernel
theorem hTS_m80_109_34_34_16_5 : triStatsFast 109 34 34 16 = (30039, 1883736, 657645) := by decide +kernel
private theorem hTR_m80_109_34_34_16_5_0 : triRankChunk 80 34 34 16 80 30 0 = 454271 := by decide +kernel
private theorem hTR_m80_109_34_34_16_5_1 : triRankChunk 80 34 34 16 30 0 454271 = 703320 := by decide +kernel
theorem hTR_m80_109_34_34_16_5 : triRankFastB 80 109 34 34 16 = 703320 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_m80_109_34_34_16_5_0]
  exact hTR_m80_109_34_34_16_5_1
private theorem hPK_m80_109_34_34_16_5_0 : pluckerChunk 109 34 34 16 143 5 17 cML_m80_109_34_34_16_5 rIL_m80_109_34_34_16_5 323 40 137 0 0 = (490540, 4637034) := by decide +kernel
private theorem hPK_m80_109_34_34_16_5_1 : pluckerChunk 109 34 34 16 143 5 17 cML_m80_109_34_34_16_5 rIL_m80_109_34_34_16_5 323 40 97 490540 4637034 = (1275203, 28342088) := by decide +kernel
private theorem hPK_m80_109_34_34_16_5_2 : pluckerChunk 109 34 34 16 143 5 17 cML_m80_109_34_34_16_5 rIL_m80_109_34_34_16_5 323 40 57 1275203 28342088 = (1548584, 46429272) := by decide +kernel
private theorem hPK_m80_109_34_34_16_5_3 : pluckerChunk 109 34 34 16 143 5 17 cML_m80_109_34_34_16_5 rIL_m80_109_34_34_16_5 323 40 17 1548584 46429272 = (1552931, 46848560) := by decide +kernel
private theorem hPK_m80_109_34_34_16_5_4 : pluckerChunk 109 34 34 16 143 5 17 cML_m80_109_34_34_16_5 rIL_m80_109_34_34_16_5 323 17 0 1552931 46848560 = (1552931, 46848560) := by decide +kernel
theorem hPK_m80_109_34_34_16_5 : pluckerUGFast 109 34 34 16 143 5 = (1552931, 46848560) := by
  apply pluckerUGFast_of_chunk hMF_m80_109_34_34_16_5 hsB_m80_109_34_34_16_5 hML_m80_109_34_34_16_5 hRL_m80_109_34_34_16_5
  rw [show 34 + 143 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_34_34_16_5_0]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_34_34_16_5_1]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_34_34_16_5_2]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_34_34_16_5_3]
  exact hPK_m80_109_34_34_16_5_4

private def cML_m73_100_30_30_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_m73_100_30_30_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem hMF_m73_100_30_30_12_12 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem hsB_m73_100_30_30_12_12 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem hML_m73_100_30_30_12_12 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_m73_100_30_30_12_12 := by decide +kernel
private theorem hRL_m73_100_30_30_12_12 : buildRInf 12 247 200 1 = rIL_m73_100_30_30_12_12 := by decide +kernel
theorem hTS_m73_100_30_30_12_12 : triStatsFast 100 30 30 12 = (21242, 1215981, 403910) := by decide +kernel
private theorem hTR_m73_100_30_30_12_12_0 : triRankChunk 73 30 30 12 80 21 0 = 358398 := by decide +kernel
private theorem hTR_m73_100_30_30_12_12_1 : triRankChunk 73 30 30 12 21 0 358398 = 454333 := by decide +kernel
theorem hTR_m73_100_30_30_12_12 : triRankFastB 73 100 30 30 12 = 454333 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_m73_100_30_30_12_12_0]
  exact hTR_m73_100_30_30_12_12_1
private theorem hPK_m73_100_30_30_12_12_0 : pluckerChunk 100 30 30 12 130 12 15 cML_m73_100_30_30_12_12 rIL_m73_100_30_30_12_12 247 40 120 0 0 = (355160, 6313523) := by decide +kernel
private theorem hPK_m73_100_30_30_12_12_1 : pluckerChunk 100 30 30 12 130 12 15 cML_m73_100_30_30_12_12 rIL_m73_100_30_30_12_12 247 40 80 355160 6313523 = (752620, 23307903) := by decide +kernel
private theorem hPK_m73_100_30_30_12_12_2 : pluckerChunk 100 30 30 12 130 12 15 cML_m73_100_30_30_12_12 rIL_m73_100_30_30_12_12 247 40 40 752620 23307903 = (805569, 27236959) := by decide +kernel
private theorem hPK_m73_100_30_30_12_12_3 : pluckerChunk 100 30 30 12 130 12 15 cML_m73_100_30_30_12_12 rIL_m73_100_30_30_12_12 247 40 0 805569 27236959 = (805569, 27236959) := by decide +kernel
theorem hPK_m73_100_30_30_12_12 : pluckerUGFast 100 30 30 12 130 12 = (805569, 27236959) := by
  apply pluckerUGFast_of_chunk hMF_m73_100_30_30_12_12 hsB_m73_100_30_30_12_12 hML_m73_100_30_30_12_12 hRL_m73_100_30_30_12_12
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_m73_100_30_30_12_12_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_m73_100_30_30_12_12_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_m73_100_30_30_12_12_2]
  exact hPK_m73_100_30_30_12_12_3

private def cML_m66_90_26_26_11_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_m66_90_26_26_11_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182]
private theorem hMF_m66_90_26_26_11_11 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem hsB_m66_90_26_26_11_11 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_m66_90_26_26_11_11 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_m66_90_26_26_11_11 := by decide +kernel
private theorem hRL_m66_90_26_26_11_11 : buildRInf 11 192 200 1 = rIL_m66_90_26_26_11_11 := by decide +kernel
theorem hTS_m66_90_26_26_11_11 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem hTR_m66_90_26_26_11_11_0 : triRankChunk 66 26 26 11 80 11 0 = 276800 := by decide +kernel
private theorem hTR_m66_90_26_26_11_11_1 : triRankChunk 66 26 26 11 11 0 276800 = 293531 := by decide +kernel
theorem hTR_m66_90_26_26_11_11 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_m66_90_26_26_11_11_0]
  exact hTR_m66_90_26_26_11_11_1
private theorem hPK_m66_90_26_26_11_11_0 : pluckerChunk 90 26 26 11 116 11 13 cML_m66_90_26_26_11_11 rIL_m66_90_26_26_11_11 192 40 102 0 0 = (269673, 4846240) := by decide +kernel
private theorem hPK_m66_90_26_26_11_11_1 : pluckerChunk 90 26 26 11 116 11 13 cML_m66_90_26_26_11_11 rIL_m66_90_26_26_11_11 192 40 62 269673 4846240 = (498153, 14915314) := by decide +kernel
private theorem hPK_m66_90_26_26_11_11_2 : pluckerChunk 90 26 26 11 116 11 13 cML_m66_90_26_26_11_11 rIL_m66_90_26_26_11_11 192 40 22 498153 14915314 = (508714, 15694876) := by decide +kernel
private theorem hPK_m66_90_26_26_11_11_3 : pluckerChunk 90 26 26 11 116 11 13 cML_m66_90_26_26_11_11 rIL_m66_90_26_26_11_11 192 22 0 508714 15694876 = (508714, 15694876) := by decide +kernel
theorem hPK_m66_90_26_26_11_11 : pluckerUGFast 90 26 26 11 116 11 = (508714, 15694876) := by
  apply pluckerUGFast_of_chunk hMF_m66_90_26_26_11_11 hsB_m66_90_26_26_11_11 hML_m66_90_26_26_11_11 hRL_m66_90_26_26_11_11
  rw [show 26 + 116 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_m66_90_26_26_11_11_0]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_m66_90_26_26_11_11_1]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_m66_90_26_26_11_11_2]
  exact hPK_m66_90_26_26_11_11_3

private def cML_m60_82_24_24_11_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_m60_82_24_24_11_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem hMF_m60_82_24_24_11_11 : cFastB 24 24 11 106 24 24 = 168 := by decide +kernel
private theorem hsB_m60_82_24_24_11_11 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem hML_m60_82_24_24_11_11 : buildCMid 24 24 11 106 (nmin (82 + 1) 24) 0 = cML_m60_82_24_24_11_11 := by decide +kernel
private theorem hRL_m60_82_24_24_11_11 : buildRInf 11 168 200 1 = rIL_m60_82_24_24_11_11 := by decide +kernel
theorem hTS_m60_82_24_24_11_11 : triStatsFast 82 24 24 11 = (11928, 558250, 183702) := by decide +kernel
private theorem hTR_m60_82_24_24_11_11_0 : triRankChunk 60 24 24 11 80 3 0 = 211100 := by decide +kernel
private theorem hTR_m60_82_24_24_11_11_1 : triRankChunk 60 24 24 11 3 0 211100 = 211685 := by decide +kernel
theorem hTR_m60_82_24_24_11_11 : triRankFastB 60 82 24 24 11 = 211685 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_m60_82_24_24_11_11_0]
  exact hTR_m60_82_24_24_11_11_1
private theorem hPK_m60_82_24_24_11_11_0 : pluckerChunk 82 24 24 11 106 11 12 cML_m60_82_24_24_11_11 rIL_m60_82_24_24_11_11 168 40 90 0 0 = (215521, 4005623) := by decide +kernel
private theorem hPK_m60_82_24_24_11_11_1 : pluckerChunk 82 24 24 11 106 11 12 cML_m60_82_24_24_11_11 rIL_m60_82_24_24_11_11 168 40 50 215521 4005623 = (357131, 10245317) := by decide +kernel
private theorem hPK_m60_82_24_24_11_11_2 : pluckerChunk 82 24 24 11 106 11 12 cML_m60_82_24_24_11_11 rIL_m60_82_24_24_11_11 168 40 10 357131 10245317 = (357876, 10300792) := by decide +kernel
private theorem hPK_m60_82_24_24_11_11_3 : pluckerChunk 82 24 24 11 106 11 12 cML_m60_82_24_24_11_11 rIL_m60_82_24_24_11_11 168 10 0 357876 10300792 = (357876, 10300792) := by decide +kernel
theorem hPK_m60_82_24_24_11_11 : pluckerUGFast 82 24 24 11 106 11 = (357876, 10300792) := by
  apply pluckerUGFast_of_chunk hMF_m60_82_24_24_11_11 hsB_m60_82_24_24_11_11 hML_m60_82_24_24_11_11 hRL_m60_82_24_24_11_11
  rw [show 24 + 106 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m60_82_24_24_11_11_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m60_82_24_24_11_11_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m60_82_24_24_11_11_2]
  exact hPK_m60_82_24_24_11_11_3

end Koala7039
