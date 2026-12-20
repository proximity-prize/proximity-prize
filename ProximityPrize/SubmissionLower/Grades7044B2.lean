import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m367_499_163_163_78_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3713, 3791, 3868, 3944, 4019, 4093, 4166, 4238, 4309, 4379, 4448, 4516, 4583, 4649, 4714, 4778, 4841, 4903, 4964, 5024, 5083, 5141, 5198, 5254, 5309, 5363, 5416, 5468, 5519, 5569, 5618, 5666, 5713, 5759, 5804, 5848, 5891, 5933, 5974, 6014, 6053, 6091, 6128, 6164, 6199, 6233, 6266, 6298, 6329, 6359, 6388, 6416, 6443, 6469, 6494, 6518, 6541, 6563, 6584, 6604, 6623, 6641, 6658, 6674, 6689, 6703, 6716, 6728, 6739, 6749, 6758, 6766, 6773, 6779, 6784, 6788, 6791, 6793]
private def rIL_m367_499_163_163_78_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299, 5372, 5446, 5520, 5595, 5670, 5746, 5822, 5899, 5976, 6054, 6132, 6211, 6290, 6370, 6450, 6531, 6612, 6694, 6776]
private theorem hMF_m367_499_163_163_78_4 : cFastB 163 163 78 662 163 163 = 6794 := by decide +kernel
private theorem hsB_m367_499_163_163_78_4 : Nat.sqrt 6794 = 82 := by decide +kernel
private theorem hML_m367_499_163_163_78_4 : buildCMid 163 163 78 662 (nmin (499 + 1) 163) 0 = cML_m367_499_163_163_78_4 := by decide +kernel
private theorem hRL_m367_499_163_163_78_4 : buildRInf 4 6794 200 1 = rIL_m367_499_163_163_78_4 := by decide +kernel
theorem hTS_m367_499_163_163_78_4 : triStatsFast 499 163 163 78 = (2843289, 821404791, 300512682) := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_0 : triRankChunk 367 163 163 78 50 450 0 = 627388 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_1 : triRankChunk 367 163 163 78 50 400 627388 = 4170299 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_2 : triRankChunk 367 163 163 78 50 350 4170299 = 13971374 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_3 : triRankChunk 367 163 163 78 50 300 13971374 = 33468074 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_4 : triRankChunk 367 163 163 78 50 250 33468074 = 66072887 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_5 : triRankChunk 367 163 163 78 50 200 66072887 = 114550637 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_6 : triRankChunk 367 163 163 78 50 150 114550637 = 179845517 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_7 : triRankChunk 367 163 163 78 50 100 179845517 = 251334617 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_8 : triRankChunk 367 163 163 78 50 50 251334617 = 293665884 := by decide +kernel
private theorem hTR_m367_499_163_163_78_4_9 : triRankChunk 367 163 163 78 50 0 293665884 = 300964409 := by decide +kernel
theorem hTR_m367_499_163_163_78_4 : triRankFastB 367 499 163 163 78 = 300964409 := by
  apply triRankFastB_of_chunk
  rw [show 499 + 1 = 50 + 450 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_0]
  rw [show 450 = 50 + 400 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_1]
  rw [show 400 = 50 + 350 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_2]
  rw [show 350 = 50 + 300 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_3]
  rw [show 300 = 50 + 250 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_4]
  rw [show 250 = 50 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_5]
  rw [show 200 = 50 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_6]
  rw [show 150 = 50 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_7]
  rw [show 100 = 50 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_m367_499_163_163_78_4_8]
  exact hTR_m367_499_163_163_78_4_9
private theorem hPK_m367_499_163_163_78_4_0 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 797 0 0 = (1031110, 7202976) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_1 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 769 1031110 7202976 = (7444097, 69449779) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_2 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 741 7444097 69449779 = (23813209, 278486294) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_3 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 713 23813209 278486294 = (54149259, 762277679) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_4 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 685 54149259 762277679 = (101899626, 1679111632) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_5 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 657 101899626 1679111632 = (169600584, 3211447928) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_6 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 629 169600584 3211447928 = (243315816, 5541969249) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_7 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 601 243315816 5541969249 = (314125653, 8840096929) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_8 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 573 314125653 8840096929 = (381213442, 13248834263) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_9 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 545 381213442 13248834263 = (443789235, 18821606733) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_10 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 517 443789235 18821606733 = (501315842, 25457709223) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_11 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 489 501315842 25457709223 = (553553360, 32929970237) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_12 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 461 553553360 32929970237 = (600464504, 40949233139) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_13 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 433 600464504 40949233139 = (642049152, 49217239641) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_14 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 405 642049152 49217239641 = (678307304, 57435705967) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_15 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 377 678307304 57435705967 = (709238960, 65306348341) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_16 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 349 709238960 65306348341 = (734844120, 72530882987) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_17 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 321 734844120 72530882987 = (755123179, 78811154899) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_18 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 293 755123179 78811154899 = (770145711, 83873509846) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_19 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 265 770145711 83873509846 = (780258443, 87556044859) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_20 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 237 780258443 87556044859 = (786119935, 89851749967) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_21 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 209 786119935 89851749967 = (788696075, 90934921784) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_22 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 181 788696075 90934921784 = (789260079, 91189439760) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_23 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 153 789260079 91189439760 = (789265151, 91191898981) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_24 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 125 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_25 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 97 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_26 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 69 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_27 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 41 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_28 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 28 13 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
private theorem hPK_m367_499_163_163_78_4_29 : pluckerChunk 499 163 163 78 662 4 82 cML_m367_499_163_163_78_4 rIL_m367_499_163_163_78_4 6794 13 0 789265151 91191898981 = (789265151, 91191898981) := by decide +kernel
theorem hPK_m367_499_163_163_78_4 : pluckerUGFast 499 163 163 78 662 4 = (789265151, 91191898981) := by
  apply pluckerUGFast_of_chunk hMF_m367_499_163_163_78_4 hsB_m367_499_163_163_78_4 hML_m367_499_163_163_78_4 hRL_m367_499_163_163_78_4
  rw [show 163 + 662 = 28 + 797 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_0]
  rw [show 797 = 28 + 769 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_1]
  rw [show 769 = 28 + 741 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_2]
  rw [show 741 = 28 + 713 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_3]
  rw [show 713 = 28 + 685 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_4]
  rw [show 685 = 28 + 657 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_5]
  rw [show 657 = 28 + 629 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_6]
  rw [show 629 = 28 + 601 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_7]
  rw [show 601 = 28 + 573 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_8]
  rw [show 573 = 28 + 545 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_9]
  rw [show 545 = 28 + 517 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_10]
  rw [show 517 = 28 + 489 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_11]
  rw [show 489 = 28 + 461 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_12]
  rw [show 461 = 28 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_13]
  rw [show 433 = 28 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_14]
  rw [show 405 = 28 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_15]
  rw [show 377 = 28 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_16]
  rw [show 349 = 28 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_17]
  rw [show 321 = 28 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_18]
  rw [show 293 = 28 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_19]
  rw [show 265 = 28 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_20]
  rw [show 237 = 28 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_21]
  rw [show 209 = 28 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_22]
  rw [show 181 = 28 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_23]
  rw [show 153 = 28 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_24]
  rw [show 125 = 28 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_25]
  rw [show 97 = 28 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_26]
  rw [show 69 = 28 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_27]
  rw [show 41 = 28 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m367_499_163_163_78_4_28]
  exact hPK_m367_499_163_163_78_4_29

private def cML_m163_222_71_71_32_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_m163_222_71_71_32_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284]
private theorem hMF_m163_222_71_71_32_11 : cFastB 71 71 32 293 71 71 = 1320 := by decide +kernel
private theorem hsB_m163_222_71_71_32_11 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_m163_222_71_71_32_11 : buildCMid 71 71 32 293 (nmin (222 + 1) 71) 0 = cML_m163_222_71_71_32_11 := by decide +kernel
private theorem hRL_m163_222_71_71_32_11 : buildRInf 11 1320 200 1 = rIL_m163_222_71_71_32_11 := by decide +kernel
theorem hTS_m163_222_71_71_32_11 : triStatsFast 222 71 71 32 = (247500, 31717840, 11328680) := by decide +kernel
private theorem hTR_m163_222_71_71_32_11_0 : triRankChunk 163 71 71 32 80 143 0 = 904742 := by decide +kernel
private theorem hTR_m163_222_71_71_32_11_1 : triRankChunk 163 71 71 32 80 63 904742 = 7385529 := by decide +kernel
private theorem hTR_m163_222_71_71_32_11_2 : triRankChunk 163 71 71 32 63 0 7385529 = 11692379 := by decide +kernel
theorem hTR_m163_222_71_71_32_11 : triRankFastB 163 222 71 71 32 = 11692379 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_71_71_32_11_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_71_71_32_11_1]
  exact hTR_m163_222_71_71_32_11_2
private theorem hPK_m163_222_71_71_32_11_0 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 324 0 0 = (1151101, 17274724) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_1 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 284 1151101 17274724 = (7646460, 145282959) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_2 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 244 7646460 145282959 = (15256303, 470528688) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_3 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 204 15256303 470528688 = (20793543, 921794208) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_4 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 164 20793543 921794208 = (24218783, 1335558928) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_5 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 124 24218783 1335558928 = (25572352, 1549964799) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_6 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 84 25572352 1549964799 = (25675988, 1569862619) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_7 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 44 25675988 1569862619 = (25675988, 1569862619) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_8 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 40 4 25675988 1569862619 = (25675988, 1569862619) := by decide +kernel
private theorem hPK_m163_222_71_71_32_11_9 : pluckerChunk 222 71 71 32 293 11 36 cML_m163_222_71_71_32_11 rIL_m163_222_71_71_32_11 1320 4 0 25675988 1569862619 = (25675988, 1569862619) := by decide +kernel
theorem hPK_m163_222_71_71_32_11 : pluckerUGFast 222 71 71 32 293 11 = (25675988, 1569862619) := by
  apply pluckerUGFast_of_chunk hMF_m163_222_71_71_32_11 hsB_m163_222_71_71_32_11 hML_m163_222_71_71_32_11 hRL_m163_222_71_71_32_11
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_11_8]
  exact hPK_m163_222_71_71_32_11_9

private def cML_m154_209_67_67_31_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_m154_209_67_67_31_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_m154_209_67_67_31_50 : cFastB 67 67 31 276 67 67 = 1184 := by decide +kernel
private theorem hsB_m154_209_67_67_31_50 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_m154_209_67_67_31_50 : buildCMid 67 67 31 276 (nmin (209 + 1) 67) 0 = cML_m154_209_67_67_31_50 := by decide +kernel
private theorem hRL_m154_209_67_67_31_50 : buildRInf 50 1184 200 1 = rIL_m154_209_67_67_31_50 := by decide +kernel
theorem hTS_m154_209_67_67_31_50 : triStatsFast 209 67 67 31 = (208976, 25220384, 9040928) := by decide +kernel
private theorem hTR_m154_209_67_67_31_50_0 : triRankChunk 154 67 67 31 80 130 0 = 887115 := by decide +kernel
private theorem hTR_m154_209_67_67_31_50_1 : triRankChunk 154 67 67 31 80 50 887115 = 6953695 := by decide +kernel
private theorem hTR_m154_209_67_67_31_50_2 : triRankChunk 154 67 67 31 50 0 6953695 = 9371235 := by decide +kernel
theorem hTR_m154_209_67_67_31_50 : triRankFastB 154 209 67 67 31 = 9371235 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_31_50_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_31_50_1]
  exact hTR_m154_209_67_67_31_50_2
private theorem hPK_m154_209_67_67_31_50_0 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 303 0 0 = (841701, 45468435) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_1 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 263 841701 45468435 = (5179971, 306553462) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_2 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 223 5179971 306553462 = (9228531, 671355062) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_3 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 183 9228531 671355062 = (11382691, 949903400) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_4 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 143 11382691 949903400 = (11819045, 1021896584) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_5 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 103 11819045 1021896584 = (11819045, 1021896584) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_6 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 63 11819045 1021896584 = (11819045, 1021896584) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_7 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 40 23 11819045 1021896584 = (11819045, 1021896584) := by decide +kernel
private theorem hPK_m154_209_67_67_31_50_8 : pluckerChunk 209 67 67 31 276 50 34 cML_m154_209_67_67_31_50 rIL_m154_209_67_67_31_50 1184 23 0 11819045 1021896584 = (11819045, 1021896584) := by decide +kernel
theorem hPK_m154_209_67_67_31_50 : pluckerUGFast 209 67 67 31 276 50 = (11819045, 1021896584) := by
  apply pluckerUGFast_of_chunk hMF_m154_209_67_67_31_50 hsB_m154_209_67_67_31_50 hML_m154_209_67_67_31_50 hRL_m154_209_67_67_31_50
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_50_7]
  exact hPK_m154_209_67_67_31_50_8

private def cML_m147_200_63_63_29_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_m147_200_63_63_29_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem hMF_m147_200_63_63_29_9 : cFastB 63 63 29 263 63 63 = 1050 := by decide +kernel
private theorem hsB_m147_200_63_63_29_9 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_m147_200_63_63_29_9 : buildCMid 63 63 29 263 (nmin (200 + 1) 63) 0 = cML_m147_200_63_63_29_9 := by decide +kernel
private theorem hRL_m147_200_63_63_29_9 : buildRInf 9 1050 200 1 = rIL_m147_200_63_63_29_9 := by decide +kernel
theorem hTS_m147_200_63_63_29_9 : triStatsFast 200 63 63 29 = (177975, 20507725, 7239185) := by decide +kernel
private theorem hTR_m147_200_63_63_29_9_0 : triRankChunk 147 63 63 29 80 121 0 = 799413 := by decide +kernel
private theorem hTR_m147_200_63_63_29_9_1 : triRankChunk 147 63 63 29 80 41 799413 = 6211826 := by decide +kernel
private theorem hTR_m147_200_63_63_29_9_2 : triRankChunk 147 63 63 29 41 0 6211826 = 7618344 := by decide +kernel
theorem hTR_m147_200_63_63_29_9 : triRankFastB 147 200 63 63 29 = 7618344 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_m147_200_63_63_29_9_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_m147_200_63_63_29_9_1]
  exact hTR_m147_200_63_63_29_9_2
private theorem hPK_m147_200_63_63_29_9_0 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 286 0 0 = (1032101, 13428742) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_1 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 246 1032101 13428742 = (6264875, 113955881) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_2 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 206 6264875 113955881 = (11370051, 353859313) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_3 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 166 11370051 353859313 = (14804451, 649880813) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_4 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 126 14804451 649880813 = (16559261, 868753706) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_5 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 86 16559261 868753706 = (16892281, 921759718) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_6 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 46 16892281 921759718 = (16892281, 921759718) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_7 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 40 6 16892281 921759718 = (16892281, 921759718) := by decide +kernel
private theorem hPK_m147_200_63_63_29_9_8 : pluckerChunk 200 63 63 29 263 9 32 cML_m147_200_63_63_29_9 rIL_m147_200_63_63_29_9 1050 6 0 16892281 921759718 = (16892281, 921759718) := by decide +kernel
theorem hPK_m147_200_63_63_29_9 : pluckerUGFast 200 63 63 29 263 9 = (16892281, 921759718) := by
  apply pluckerUGFast_of_chunk hMF_m147_200_63_63_29_9 hsB_m147_200_63_63_29_9 hML_m147_200_63_63_29_9 hRL_m147_200_63_63_29_9
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m147_200_63_63_29_9_7]
  exact hPK_m147_200_63_63_29_9_8

private def cML_m137_186_60_60_27_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_m137_186_60_60_27_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947]
private theorem hMF_m137_186_60_60_27_5 : cFastB 60 60 27 246 60 60 = 952 := by decide +kernel
private theorem hsB_m137_186_60_60_27_5 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_m137_186_60_60_27_5 : buildCMid 60 60 27 246 (nmin (186 + 1) 60) 0 = cML_m137_186_60_60_27_5 := by decide +kernel
private theorem hRL_m137_186_60_60_27_5 : buildRInf 5 952 200 1 = rIL_m137_186_60_60_27_5 := by decide +kernel
theorem hTS_m137_186_60_60_27_5 : triStatsFast 186 60 60 27 = (149464, 16065238, 5774258) := by decide +kernel
private theorem hTR_m137_186_60_60_27_5_0 : triRankChunk 137 60 60 27 80 107 0 = 809347 := by decide +kernel
private theorem hTR_m137_186_60_60_27_5_1 : triRankChunk 137 60 60 27 80 27 809347 = 5528436 := by decide +kernel
private theorem hTR_m137_186_60_60_27_5_2 : triRankChunk 137 60 60 27 27 0 5528436 = 5957781 := by decide +kernel
theorem hTR_m137_186_60_60_27_5 : triRankFastB 137 186 60 60 27 = 5957781 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_m137_186_60_60_27_5_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_m137_186_60_60_27_5_1]
  exact hTR_m137_186_60_60_27_5_2
private theorem hPK_m137_186_60_60_27_5_0 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 40 266 0 0 = (972601, 8766448) := by decide +kernel
private theorem hPK_m137_186_60_60_27_5_1 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 40 226 972601 8766448 = (5628385, 80687987) := by decide +kernel
private theorem hPK_m137_186_60_60_27_5_2 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 40 186 5628385 80687987 = (9942806, 264410149) := by decide +kernel
private theorem hPK_m137_186_60_60_27_5_3 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 40 146 9942806 264410149 = (12747966, 492793989) := by decide +kernel
private theorem hPK_m137_186_60_60_27_5_4 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 40 106 12747966 492793989 = (14036706, 646478141) := by decide +kernel
private theorem hPK_m137_186_60_60_27_5_5 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 40 66 14036706 646478141 = (14203255, 671807079) := by decide +kernel
private theorem hPK_m137_186_60_60_27_5_6 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 40 26 14203255 671807079 = (14203255, 671807079) := by decide +kernel
private theorem hPK_m137_186_60_60_27_5_7 : pluckerChunk 186 60 60 27 246 5 30 cML_m137_186_60_60_27_5 rIL_m137_186_60_60_27_5 952 26 0 14203255 671807079 = (14203255, 671807079) := by decide +kernel
theorem hPK_m137_186_60_60_27_5 : pluckerUGFast 186 60 60 27 246 5 = (14203255, 671807079) := by
  apply pluckerUGFast_of_chunk hMF_m137_186_60_60_27_5 hsB_m137_186_60_60_27_5 hML_m137_186_60_60_27_5 hRL_m137_186_60_60_27_5
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_186_60_60_27_5_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_186_60_60_27_5_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_186_60_60_27_5_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_186_60_60_27_5_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_186_60_60_27_5_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_186_60_60_27_5_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m137_186_60_60_27_5_6]
  exact hPK_m137_186_60_60_27_5_7

private def cML_m135_184_58_58_26_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_m135_184_58_58_26_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858]
private theorem hMF_m135_184_58_58_26_11 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem hsB_m135_184_58_58_26_11 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_m135_184_58_58_26_11 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_m135_184_58_58_26_11 := by decide +kernel
private theorem hRL_m135_184_58_58_26_11 : buildRInf 11 891 200 1 = rIL_m135_184_58_58_26_11 := by decide +kernel
theorem hTS_m135_184_58_58_26_11 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem hTR_m135_184_58_58_26_11_0 : triRankChunk 135 58 58 26 80 105 0 = 737274 := by decide +kernel
private theorem hTR_m135_184_58_58_26_11_1 : triRankChunk 135 58 58 26 80 25 737274 = 5111454 := by decide +kernel
private theorem hTR_m135_184_58_58_26_11_2 : triRankChunk 135 58 58 26 25 0 5111454 = 5453679 := by decide +kernel
theorem hTR_m135_184_58_58_26_11 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_26_11_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_26_11_1]
  exact hTR_m135_184_58_58_26_11_2
private theorem hPK_m135_184_58_58_26_11_0 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 40 260 0 0 = (925001, 13889342) := by decide +kernel
private theorem hPK_m135_184_58_58_26_11_1 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 40 220 925001 13889342 = (5112826, 110711070) := by decide +kernel
private theorem hPK_m135_184_58_58_26_11_2 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 40 180 5112826 110711070 = (8659560, 306932371) := by decide +kernel
private theorem hPK_m135_184_58_58_26_11_3 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 40 140 8659560 306932371 = (10781020, 507470511) := by decide +kernel
private theorem hPK_m135_184_58_58_26_11_4 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 40 100 10781020 507470511 = (11507715, 602912200) := by decide +kernel
private theorem hPK_m135_184_58_58_26_11_5 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 40 60 11507715 602912200 = (11528811, 606379345) := by decide +kernel
private theorem hPK_m135_184_58_58_26_11_6 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 40 20 11528811 606379345 = (11528811, 606379345) := by decide +kernel
private theorem hPK_m135_184_58_58_26_11_7 : pluckerChunk 184 58 58 26 242 11 29 cML_m135_184_58_58_26_11 rIL_m135_184_58_58_26_11 891 20 0 11528811 606379345 = (11528811, 606379345) := by decide +kernel
theorem hPK_m135_184_58_58_26_11 : pluckerUGFast 184 58 58 26 242 11 = (11528811, 606379345) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_58_58_26_11 hsB_m135_184_58_58_26_11 hML_m135_184_58_58_26_11 hRL_m135_184_58_58_26_11
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_11_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_11_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_11_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_11_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_11_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_11_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_26_11_6]
  exact hPK_m135_184_58_58_26_11_7

private def cML_m133_182_55_55_21_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 560, 580, 599, 617, 634, 650, 665, 679, 692, 704, 715, 725, 734, 742, 749, 755, 760, 764, 767, 769]
private def rIL_m133_182_55_55_21_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747]
private theorem hMF_m133_182_55_55_21_25 : cFastB 55 55 21 237 55 55 = 770 := by decide +kernel
private theorem hsB_m133_182_55_55_21_25 : Nat.sqrt 770 = 27 := by decide +kernel
private theorem hML_m133_182_55_55_21_25 : buildCMid 55 55 21 237 (nmin (182 + 1) 55) 0 = cML_m133_182_55_55_21_25 := by decide +kernel
private theorem hRL_m133_182_55_55_21_25 : buildRInf 25 770 200 1 = rIL_m133_182_55_55_21_25 := by decide +kernel
theorem hTS_m133_182_55_55_21_25 : triStatsFast 182 55 55 21 = (119735, 12487475, 4165007) := by decide +kernel
private theorem hTR_m133_182_55_55_21_25_0 : triRankChunk 133 55 55 21 80 103 0 = 612797 := by decide +kernel
private theorem hTR_m133_182_55_55_21_25_1 : triRankChunk 133 55 55 21 80 23 612797 = 4374221 := by decide +kernel
private theorem hTR_m133_182_55_55_21_25_2 : triRankChunk 133 55 55 21 23 0 4374221 = 4642060 := by decide +kernel
theorem hTR_m133_182_55_55_21_25 : triRankFastB 133 182 55 55 21 = 4642060 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_55_55_21_25_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_55_55_21_25_1]
  exact hTR_m133_182_55_55_21_25_2
private theorem hPK_m133_182_55_55_21_25_0 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 40 252 0 0 = (829801, 24081132) := by decide +kernel
private theorem hPK_m133_182_55_55_21_25_1 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 40 212 829801 24081132 = (4104837, 154924310) := by decide +kernel
private theorem hPK_m133_182_55_55_21_25_2 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 40 172 4104837 154924310 = (6520317, 338280810) := by decide +kernel
private theorem hPK_m133_182_55_55_21_25_3 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 40 132 6520317 338280810 = (7703802, 474019603) := by decide +kernel
private theorem hPK_m133_182_55_55_21_25_4 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 40 92 7703802 474019603 = (7856901, 496744728) := by decide +kernel
private theorem hPK_m133_182_55_55_21_25_5 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 40 52 7856901 496744728 = (7856901, 496744728) := by decide +kernel
private theorem hPK_m133_182_55_55_21_25_6 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 40 12 7856901 496744728 = (7856901, 496744728) := by decide +kernel
private theorem hPK_m133_182_55_55_21_25_7 : pluckerChunk 182 55 55 21 237 25 27 cML_m133_182_55_55_21_25 rIL_m133_182_55_55_21_25 770 12 0 7856901 496744728 = (7856901, 496744728) := by decide +kernel
theorem hPK_m133_182_55_55_21_25 : pluckerUGFast 182 55 55 21 237 25 = (7856901, 496744728) := by
  apply pluckerUGFast_of_chunk hMF_m133_182_55_55_21_25 hsB_m133_182_55_55_21_25 hML_m133_182_55_55_21_25 hRL_m133_182_55_55_21_25
  rw [show 55 + 237 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_25_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_25_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_25_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_25_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_25_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_25_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_25_6]
  exact hPK_m133_182_55_55_21_25_7

private def cML_m128_175_53_53_22_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_m128_175_53_53_22_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem hMF_m128_175_53_53_22_22 : cFastB 53 53 22 228 53 53 = 736 := by decide +kernel
private theorem hsB_m128_175_53_53_22_22 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem hML_m128_175_53_53_22_22 : buildCMid 53 53 22 228 (nmin (175 + 1) 53) 0 = cML_m128_175_53_53_22_22 := by decide +kernel
private theorem hRL_m128_175_53_53_22_22 : buildRInf 22 736 200 1 = rIL_m128_175_53_53_22_22 := by decide +kernel
theorem hTS_m128_175_53_53_22_22 : triStatsFast 175 53 53 22 = (110032, 11038160, 3728484) := by decide +kernel
private theorem hTR_m128_175_53_53_22_22_0 : triRankChunk 128 53 53 22 80 96 0 = 616803 := by decide +kernel
private theorem hTR_m128_175_53_53_22_22_1 : triRankChunk 128 53 53 22 80 16 616803 = 4012585 := by decide +kernel
private theorem hTR_m128_175_53_53_22_22_2 : triRankChunk 128 53 53 22 16 0 4012585 = 4107853 := by decide +kernel
theorem hTR_m128_175_53_53_22_22 : triRankFastB 128 175 53 53 22 = 4107853 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_53_53_22_22_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_53_53_22_22_1]
  exact hTR_m128_175_53_53_22_22_2
private theorem hPK_m128_175_53_53_22_22_0 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 40 241 0 0 = (806001, 20973573) := by decide +kernel
private theorem hPK_m128_175_53_53_22_22_1 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 40 201 806001 20973573 = (3876596, 136439021) := by decide +kernel
private theorem hPK_m128_175_53_53_22_22_2 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 40 161 3876596 136439021 = (6056956, 298051181) := by decide +kernel
private theorem hPK_m128_175_53_53_22_22_3 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 40 121 6056956 298051181 = (7059866, 410953358) := by decide +kernel
private theorem hPK_m128_175_53_53_22_22_4 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 40 81 7059866 410953358 = (7153647, 424614441) := by decide +kernel
private theorem hPK_m128_175_53_53_22_22_5 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 40 41 7153647 424614441 = (7153647, 424614441) := by decide +kernel
private theorem hPK_m128_175_53_53_22_22_6 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 40 1 7153647 424614441 = (7153647, 424614441) := by decide +kernel
private theorem hPK_m128_175_53_53_22_22_7 : pluckerChunk 175 53 53 22 228 22 27 cML_m128_175_53_53_22_22 rIL_m128_175_53_53_22_22 736 1 0 7153647 424614441 = (7153647, 424614441) := by decide +kernel
theorem hPK_m128_175_53_53_22_22 : pluckerUGFast 175 53 53 22 228 22 = (7153647, 424614441) := by
  apply pluckerUGFast_of_chunk hMF_m128_175_53_53_22_22 hsB_m128_175_53_53_22_22 hML_m128_175_53_53_22_22 hRL_m128_175_53_53_22_22
  rw [show 53 + 228 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_22_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_22_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_22_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_22_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_22_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_22_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_22_6]
  exact hPK_m128_175_53_53_22_22_7

private def cML_m114_156_48_48_19_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_m114_156_48_48_19_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem hMF_m114_156_48_48_19_17 : cFastB 48 48 19 204 48 48 = 600 := by decide +kernel
private theorem hsB_m114_156_48_48_19_17 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem hML_m114_156_48_48_19_17 : buildCMid 48 48 19 204 (nmin (156 + 1) 48) 0 = cML_m114_156_48_48_19_17 := by decide +kernel
private theorem hRL_m114_156_48_48_19_17 : buildRInf 17 600 200 1 = rIL_m114_156_48_48_19_17 := by decide +kernel
theorem hTS_m114_156_48_48_19_17 : triStatsFast 156 48 48 19 = (79800, 7149550, 2431510) := by decide +kernel
private theorem hTR_m114_156_48_48_19_17_0 : triRankChunk 114 48 48 19 80 77 0 = 577836 := by decide +kernel
private theorem hTR_m114_156_48_48_19_17_1 : triRankChunk 114 48 48 19 77 0 577836 = 2645811 := by decide +kernel
theorem hTR_m114_156_48_48_19_17 : triRankFastB 114 156 48 48 19 = 2645811 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_m114_156_48_48_19_17_0]
  exact hTR_m114_156_48_48_19_17_1
private theorem hPK_m114_156_48_48_19_17_0 : pluckerChunk 156 48 48 19 204 17 24 cML_m114_156_48_48_19_17 rIL_m114_156_48_48_19_17 600 40 212 0 0 = (722701, 15196522) := by decide +kernel
private theorem hPK_m114_156_48_48_19_17_1 : pluckerChunk 156 48 48 19 204 17 24 cML_m114_156_48_48_19_17 rIL_m114_156_48_48_19_17 600 40 172 722701 15196522 = (2990564, 94807743) := by decide +kernel
private theorem hPK_m114_156_48_48_19_17_2 : pluckerChunk 156 48 48 19 204 17 24 cML_m114_156_48_48_19_17 rIL_m114_156_48_48_19_17 600 40 132 2990564 94807743 = (4389324, 196809343) := by decide +kernel
private theorem hPK_m114_156_48_48_19_17_3 : pluckerChunk 156 48 48 19 204 17 24 cML_m114_156_48_48_19_17 rIL_m114_156_48_48_19_17 600 40 92 4389324 196809343 = (4840234, 246148146) := by decide +kernel
private theorem hPK_m114_156_48_48_19_17_4 : pluckerChunk 156 48 48 19 204 17 24 cML_m114_156_48_48_19_17 rIL_m114_156_48_48_19_17 600 40 52 4840234 246148146 = (4844129, 246707322) := by decide +kernel
private theorem hPK_m114_156_48_48_19_17_5 : pluckerChunk 156 48 48 19 204 17 24 cML_m114_156_48_48_19_17 rIL_m114_156_48_48_19_17 600 40 12 4844129 246707322 = (4844129, 246707322) := by decide +kernel
private theorem hPK_m114_156_48_48_19_17_6 : pluckerChunk 156 48 48 19 204 17 24 cML_m114_156_48_48_19_17 rIL_m114_156_48_48_19_17 600 12 0 4844129 246707322 = (4844129, 246707322) := by decide +kernel
theorem hPK_m114_156_48_48_19_17 : pluckerUGFast 156 48 48 19 204 17 = (4844129, 246707322) := by
  apply pluckerUGFast_of_chunk hMF_m114_156_48_48_19_17 hsB_m114_156_48_48_19_17 hML_m114_156_48_48_19_17 hRL_m114_156_48_48_19_17
  rw [show 48 + 204 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_17_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_17_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_17_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_17_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_17_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_17_5]
  exact hPK_m114_156_48_48_19_17_6

private def cML_m102_140_42_42_16_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 339, 354, 368, 381, 393, 404, 414, 423, 431, 438, 444, 449, 453, 456, 458]
private def rIL_m102_140_42_42_16_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem hMF_m102_140_42_42_16_16 : cFastB 42 42 16 182 42 42 = 459 := by decide +kernel
private theorem hsB_m102_140_42_42_16_16 : Nat.sqrt 459 = 21 := by decide +kernel
private theorem hML_m102_140_42_42_16_16 : buildCMid 42 42 16 182 (nmin (140 + 1) 42) 0 = cML_m102_140_42_42_16_16 := by decide +kernel
private theorem hRL_m102_140_42_42_16_16 : buildRInf 16 459 200 1 = rIL_m102_140_42_42_16_16 := by decide +kernel
theorem hTS_m102_140_42_42_16_16 : triStatsFast 140 42 42 16 = (55080, 4414509, 1460538) := by decide +kernel
private theorem hTR_m102_140_42_42_16_16_0 : triRankChunk 102 42 42 16 80 61 0 = 488009 := by decide +kernel
private theorem hTR_m102_140_42_42_16_16_1 : triRankChunk 102 42 42 16 61 0 488009 = 1636580 := by decide +kernel
theorem hTR_m102_140_42_42_16_16 : triRankFastB 102 140 42 42 16 = 1636580 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_m102_140_42_42_16_16_0]
  exact hTR_m102_140_42_42_16_16_1
private theorem hPK_m102_140_42_42_16_16_0 : pluckerChunk 140 42 42 16 182 16 21 cML_m102_140_42_42_16_16 rIL_m102_140_42_42_16_16 459 40 184 0 0 = (629676, 12647470) := by decide +kernel
private theorem hPK_m102_140_42_42_16_16_1 : pluckerChunk 140 42 42 16 182 16 21 cML_m102_140_42_42_16_16 rIL_m102_140_42_42_16_16 459 40 144 629676 12647470 = (2105954, 68863343) := by decide +kernel
private theorem hPK_m102_140_42_42_16_16_2 : pluckerChunk 140 42 42 16 182 16 21 cML_m102_140_42_42_16_16 rIL_m102_140_42_42_16_16 459 40 104 2105954 68863343 = (2853694, 126126323) := by decide +kernel
private theorem hPK_m102_140_42_42_16_16_3 : pluckerChunk 140 42 42 16 182 16 21 cML_m102_140_42_42_16_16 rIL_m102_140_42_42_16_16 459 40 64 2853694 126126323 = (2960780, 137822348) := by decide +kernel
private theorem hPK_m102_140_42_42_16_16_4 : pluckerChunk 140 42 42 16 182 16 21 cML_m102_140_42_42_16_16 rIL_m102_140_42_42_16_16 459 40 24 2960780 137822348 = (2960780, 137822348) := by decide +kernel
private theorem hPK_m102_140_42_42_16_16_5 : pluckerChunk 140 42 42 16 182 16 21 cML_m102_140_42_42_16_16 rIL_m102_140_42_42_16_16 459 24 0 2960780 137822348 = (2960780, 137822348) := by decide +kernel
theorem hPK_m102_140_42_42_16_16 : pluckerUGFast 140 42 42 16 182 16 = (2960780, 137822348) := by
  apply pluckerUGFast_of_chunk hMF_m102_140_42_42_16_16 hsB_m102_140_42_42_16_16 hML_m102_140_42_42_16_16 hRL_m102_140_42_42_16_16
  rw [show 42 + 182 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m102_140_42_42_16_16_0]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m102_140_42_42_16_16_1]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m102_140_42_42_16_16_2]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m102_140_42_42_16_16_3]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m102_140_42_42_16_16_4]
  exact hPK_m102_140_42_42_16_16_5

private def cML_m95_130_38_38_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_m95_130_38_38_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem hMF_m95_130_38_38_15_15 : cFastB 38 38 15 168 38 38 = 384 := by decide +kernel
private theorem hsB_m95_130_38_38_15_15 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_m95_130_38_38_15_15 : buildCMid 38 38 15 168 (nmin (130 + 1) 38) 0 = cML_m95_130_38_38_15_15 := by decide +kernel
private theorem hRL_m95_130_38_38_15_15 : buildRInf 15 384 200 1 = rIL_m95_130_38_38_15_15 := by decide +kernel
theorem hTS_m95_130_38_38_15_15 : triStatsFast 130 38 38 15 = (43008, 3190816, 1036992) := by decide +kernel
private theorem hTR_m95_130_38_38_15_15_0 : triRankChunk 95 38 38 15 80 51 0 = 444156 := by decide +kernel
private theorem hTR_m95_130_38_38_15_15_1 : triRankChunk 95 38 38 15 51 0 444156 = 1200860 := by decide +kernel
theorem hTR_m95_130_38_38_15_15 : triRankFastB 95 130 38 38 15 = 1200860 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_m95_130_38_38_15_15_0]
  exact hTR_m95_130_38_38_15_15_1
private theorem hPK_m95_130_38_38_15_15_0 : pluckerChunk 130 38 38 15 168 15 19 cML_m95_130_38_38_15_15 rIL_m95_130_38_38_15_15 384 40 166 0 0 = (571210, 10957190) := by decide +kernel
private theorem hPK_m95_130_38_38_15_15_1 : pluckerChunk 130 38 38 15 168 15 19 cML_m95_130_38_38_15_15 rIL_m95_130_38_38_15_15 384 40 126 571210 10957190 = (1650447, 54249405) := by decide +kernel
private theorem hPK_m95_130_38_38_15_15_2 : pluckerChunk 130 38 38 15 168 15 19 cML_m95_130_38_38_15_15 rIL_m95_130_38_38_15_15 384 40 86 1650447 54249405 = (2115366, 90495311) := by decide +kernel
private theorem hPK_m95_130_38_38_15_15_3 : pluckerChunk 130 38 38 15 168 15 19 cML_m95_130_38_38_15_15 rIL_m95_130_38_38_15_15 384 40 46 2115366 90495311 = (2141439, 93342964) := by decide +kernel
private theorem hPK_m95_130_38_38_15_15_4 : pluckerChunk 130 38 38 15 168 15 19 cML_m95_130_38_38_15_15 rIL_m95_130_38_38_15_15 384 40 6 2141439 93342964 = (2141439, 93342964) := by decide +kernel
private theorem hPK_m95_130_38_38_15_15_5 : pluckerChunk 130 38 38 15 168 15 19 cML_m95_130_38_38_15_15 rIL_m95_130_38_38_15_15 384 6 0 2141439 93342964 = (2141439, 93342964) := by decide +kernel
theorem hPK_m95_130_38_38_15_15 : pluckerUGFast 130 38 38 15 168 15 = (2141439, 93342964) := by
  apply pluckerUGFast_of_chunk hMF_m95_130_38_38_15_15 hsB_m95_130_38_38_15_15 hML_m95_130_38_38_15_15 hRL_m95_130_38_38_15_15
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_15_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_15_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_15_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_15_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_15_4]
  exact hPK_m95_130_38_38_15_15_5

private def cML_m80_109_33_33_15_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_m80_109_33_33_15_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296]
private theorem hMF_m80_109_33_33_15_7 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem hsB_m80_109_33_33_15_7 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_m80_109_33_33_15_7 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_m80_109_33_33_15_7 := by decide +kernel
private theorem hRL_m80_109_33_33_15_7 : buildRInf 7 304 200 1 = rIL_m80_109_33_33_15_7 := by decide +kernel
theorem hTS_m80_109_33_33_15_7 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem hTR_m80_109_33_33_15_7_0 : triRankChunk 80 33 33 15 80 30 0 = 425735 := by decide +kernel
private theorem hTR_m80_109_33_33_15_7_1 : triRankChunk 80 33 33 15 30 0 425735 = 668974 := by decide +kernel
theorem hTR_m80_109_33_33_15_7 : triRankFastB 80 109 33 33 15 = 668974 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_m80_109_33_33_15_7_0]
  exact hTR_m80_109_33_33_15_7_1
private theorem hPK_m80_109_33_33_15_7_0 : pluckerChunk 109 33 33 15 142 7 17 cML_m80_109_33_33_15_7 rIL_m80_109_33_33_15_7 304 40 135 0 0 = (468910, 5498271) := by decide +kernel
private theorem hPK_m80_109_33_33_15_7_1 : pluckerChunk 109 33 33 15 142 7 17 cML_m80_109_33_33_15_7 rIL_m80_109_33_33_15_7 304 40 95 468910 5498271 = (1162709, 29263841) := by decide +kernel
private theorem hPK_m80_109_33_33_15_7_2 : pluckerChunk 109 33 33 15 142 7 17 cML_m80_109_33_33_15_7 rIL_m80_109_33_33_15_7 304 40 55 1162709 29263841 = (1376535, 44160300) := by decide +kernel
private theorem hPK_m80_109_33_33_15_7_3 : pluckerChunk 109 33 33 15 142 7 17 cML_m80_109_33_33_15_7 rIL_m80_109_33_33_15_7 304 40 15 1376535 44160300 = (1377357, 44243512) := by decide +kernel
private theorem hPK_m80_109_33_33_15_7_4 : pluckerChunk 109 33 33 15 142 7 17 cML_m80_109_33_33_15_7 rIL_m80_109_33_33_15_7 304 15 0 1377357 44243512 = (1377357, 44243512) := by decide +kernel
theorem hPK_m80_109_33_33_15_7 : pluckerUGFast 109 33 33 15 142 7 = (1377357, 44243512) := by
  apply pluckerUGFast_of_chunk hMF_m80_109_33_33_15_7 hsB_m80_109_33_33_15_7 hML_m80_109_33_33_15_7 hRL_m80_109_33_33_15_7
  rw [show 33 + 142 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_7_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_7_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_7_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_7_3]
  exact hPK_m80_109_33_33_15_7_4

private def cML_m73_100_30_30_12_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_m73_100_30_30_12_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem hMF_m73_100_30_30_12_7 : cFastB 30 30 12 130 30 30 = 247 := by decide +kernel
private theorem hsB_m73_100_30_30_12_7 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem hML_m73_100_30_30_12_7 : buildCMid 30 30 12 130 (nmin (100 + 1) 30) 0 = cML_m73_100_30_30_12_7 := by decide +kernel
private theorem hRL_m73_100_30_30_12_7 : buildRInf 7 247 200 1 = rIL_m73_100_30_30_12_7 := by decide +kernel
theorem hTS_m73_100_30_30_12_7 : triStatsFast 100 30 30 12 = (21242, 1215981, 403910) := by decide +kernel
private theorem hTR_m73_100_30_30_12_7_0 : triRankChunk 73 30 30 12 80 21 0 = 358398 := by decide +kernel
private theorem hTR_m73_100_30_30_12_7_1 : triRankChunk 73 30 30 12 21 0 358398 = 454333 := by decide +kernel
theorem hTR_m73_100_30_30_12_7 : triRankFastB 73 100 30 30 12 = 454333 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_m73_100_30_30_12_7_0]
  exact hTR_m73_100_30_30_12_7_1
private theorem hPK_m73_100_30_30_12_7_0 : pluckerChunk 100 30 30 12 130 7 15 cML_m73_100_30_30_12_7 rIL_m73_100_30_30_12_7 247 40 120 0 0 = (381907, 4783241) := by decide +kernel
private theorem hPK_m73_100_30_30_12_7_1 : pluckerChunk 100 30 30 12 130 7 15 cML_m73_100_30_30_12_7 rIL_m73_100_30_30_12_7 247 40 80 381907 4783241 = (839112, 21707798) := by decide +kernel
private theorem hPK_m73_100_30_30_12_7_2 : pluckerChunk 100 30 30 12 130 7 15 cML_m73_100_30_30_12_7 rIL_m73_100_30_30_12_7 247 40 40 839112 21707798 = (927813, 27892509) := by decide +kernel
private theorem hPK_m73_100_30_30_12_7_3 : pluckerChunk 100 30 30 12 130 7 15 cML_m73_100_30_30_12_7 rIL_m73_100_30_30_12_7 247 40 0 927813 27892509 = (927813, 27892509) := by decide +kernel
theorem hPK_m73_100_30_30_12_7 : pluckerUGFast 100 30 30 12 130 7 = (927813, 27892509) := by
  apply pluckerUGFast_of_chunk hMF_m73_100_30_30_12_7 hsB_m73_100_30_30_12_7 hML_m73_100_30_30_12_7 hRL_m73_100_30_30_12_7
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_m73_100_30_30_12_7_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_m73_100_30_30_12_7_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_m73_100_30_30_12_7_2]
  exact hPK_m73_100_30_30_12_7_3

private def cML_m66_90_26_26_11_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_m66_90_26_26_11_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem hMF_m66_90_26_26_11_5 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem hsB_m66_90_26_26_11_5 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_m66_90_26_26_11_5 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_m66_90_26_26_11_5 := by decide +kernel
private theorem hRL_m66_90_26_26_11_5 : buildRInf 5 192 200 1 = rIL_m66_90_26_26_11_5 := by decide +kernel
theorem hTS_m66_90_26_26_11_5 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem hTR_m66_90_26_26_11_5_0 : triRankChunk 66 26 26 11 80 11 0 = 276800 := by decide +kernel
private theorem hTR_m66_90_26_26_11_5_1 : triRankChunk 66 26 26 11 11 0 276800 = 293531 := by decide +kernel
theorem hTR_m66_90_26_26_11_5 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_m66_90_26_26_11_5_0]
  exact hTR_m66_90_26_26_11_5_1
private theorem hPK_m66_90_26_26_11_5_0 : pluckerChunk 90 26 26 11 116 5 13 cML_m66_90_26_26_11_5 rIL_m66_90_26_26_11_5 192 40 102 0 0 = (298847, 3425772) := by decide +kernel
private theorem hPK_m66_90_26_26_11_5_1 : pluckerChunk 90 26 26 11 116 5 13 cML_m66_90_26_26_11_5 rIL_m66_90_26_26_11_5 192 40 62 298847 3425772 = (584607, 14090572) := by decide +kernel
private theorem hPK_m66_90_26_26_11_5_2 : pluckerChunk 90 26 26 11 116 5 13 cML_m66_90_26_26_11_5 rIL_m66_90_26_26_11_5 192 40 22 584607 14090572 = (615387, 16178596) := by decide +kernel
private theorem hPK_m66_90_26_26_11_5_3 : pluckerChunk 90 26 26 11 116 5 13 cML_m66_90_26_26_11_5 rIL_m66_90_26_26_11_5 192 22 0 615387 16178596 = (615387, 16178596) := by decide +kernel
theorem hPK_m66_90_26_26_11_5 : pluckerUGFast 90 26 26 11 116 5 = (615387, 16178596) := by
  apply pluckerUGFast_of_chunk hMF_m66_90_26_26_11_5 hsB_m66_90_26_26_11_5 hML_m66_90_26_26_11_5 hRL_m66_90_26_26_11_5
  rw [show 26 + 116 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_m66_90_26_26_11_5_0]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_m66_90_26_26_11_5_1]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_m66_90_26_26_11_5_2]
  exact hPK_m66_90_26_26_11_5_3

private def cML_m60_82_24_24_11_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_m60_82_24_24_11_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem hMF_m60_82_24_24_11_4 : cFastB 24 24 11 106 24 24 = 168 := by decide +kernel
private theorem hsB_m60_82_24_24_11_4 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem hML_m60_82_24_24_11_4 : buildCMid 24 24 11 106 (nmin (82 + 1) 24) 0 = cML_m60_82_24_24_11_4 := by decide +kernel
private theorem hRL_m60_82_24_24_11_4 : buildRInf 4 168 200 1 = rIL_m60_82_24_24_11_4 := by decide +kernel
theorem hTS_m60_82_24_24_11_4 : triStatsFast 82 24 24 11 = (11928, 558250, 183702) := by decide +kernel
private theorem hTR_m60_82_24_24_11_4_0 : triRankChunk 60 24 24 11 80 3 0 = 211100 := by decide +kernel
private theorem hTR_m60_82_24_24_11_4_1 : triRankChunk 60 24 24 11 3 0 211100 = 211685 := by decide +kernel
theorem hTR_m60_82_24_24_11_4 : triRankFastB 60 82 24 24 11 = 211685 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_m60_82_24_24_11_4_0]
  exact hTR_m60_82_24_24_11_4_1
private theorem hPK_m60_82_24_24_11_4_0 : pluckerChunk 82 24 24 11 106 4 12 cML_m60_82_24_24_11_4 rIL_m60_82_24_24_11_4 168 40 90 0 0 = (247454, 2698654) := by decide +kernel
private theorem hPK_m60_82_24_24_11_4_1 : pluckerChunk 82 24 24 11 106 4 12 cML_m60_82_24_24_11_4 rIL_m60_82_24_24_11_4 168 40 50 247454 2698654 = (447655, 10067874) := by decide +kernel
private theorem hPK_m60_82_24_24_11_4_2 : pluckerChunk 82 24 24 11 106 4 12 cML_m60_82_24_24_11_4 rIL_m60_82_24_24_11_4 168 40 10 447655 10067874 = (457668, 10729764) := by decide +kernel
private theorem hPK_m60_82_24_24_11_4_3 : pluckerChunk 82 24 24 11 106 4 12 cML_m60_82_24_24_11_4 rIL_m60_82_24_24_11_4 168 10 0 457668 10729764 = (457668, 10729764) := by decide +kernel
theorem hPK_m60_82_24_24_11_4 : pluckerUGFast 82 24 24 11 106 4 = (457668, 10729764) := by
  apply pluckerUGFast_of_chunk hMF_m60_82_24_24_11_4 hsB_m60_82_24_24_11_4 hML_m60_82_24_24_11_4 hRL_m60_82_24_24_11_4
  rw [show 24 + 106 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m60_82_24_24_11_4_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m60_82_24_24_11_4_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m60_82_24_24_11_4_2]
  exact hPK_m60_82_24_24_11_4_3

end Koala7039
