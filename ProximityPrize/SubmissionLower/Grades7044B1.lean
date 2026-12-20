import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m368_500_163_163_78_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3239, 3318, 3397, 3476, 3555, 3634, 3713, 3791, 3868, 3944, 4019, 4093, 4166, 4238, 4309, 4379, 4448, 4516, 4583, 4649, 4714, 4778, 4841, 4903, 4964, 5024, 5083, 5141, 5198, 5254, 5309, 5363, 5416, 5468, 5519, 5569, 5618, 5666, 5713, 5759, 5804, 5848, 5891, 5933, 5974, 6014, 6053, 6091, 6128, 6164, 6199, 6233, 6266, 6298, 6329, 6359, 6388, 6416, 6443, 6469, 6494, 6518, 6541, 6563, 6584, 6604, 6623, 6641, 6658, 6674, 6689, 6703, 6716, 6728, 6739, 6749, 6758, 6766, 6773, 6779, 6784, 6788, 6791, 6793]
private def rIL_m368_500_163_163_78_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584, 3646, 3708, 3771, 3834, 3898, 3962, 4027, 4092, 4158, 4224, 4291, 4358, 4426, 4494, 4563, 4632, 4702, 4772, 4843, 4914, 4986, 5058, 5131, 5204, 5278, 5352, 5427, 5502, 5578, 5654, 5731, 5808, 5886, 5964, 6043, 6122, 6202, 6282, 6363, 6444, 6526, 6608, 6691, 6774]
private theorem hMF_m368_500_163_163_78_11 : cFastB 163 163 78 663 163 163 = 6794 := by decide +kernel
private theorem hsB_m368_500_163_163_78_11 : Nat.sqrt 6794 = 82 := by decide +kernel
private theorem hML_m368_500_163_163_78_11 : buildCMid 163 163 78 663 (nmin (500 + 1) 163) 0 = cML_m368_500_163_163_78_11 := by decide +kernel
private theorem hRL_m368_500_163_163_78_11 : buildRInf 11 6794 200 1 = rIL_m368_500_163_163_78_11 := by decide +kernel
theorem hTS_m368_500_163_163_78_11 : triStatsFast 500 163 163 78 = (2850083, 824801791, 301249199) := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_0 : triRankChunk 368 163 163 78 50 451 0 = 627388 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_1 : triRankChunk 368 163 163 78 50 401 627388 = 4170299 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_2 : triRankChunk 368 163 163 78 50 351 4170299 = 13971374 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_3 : triRankChunk 368 163 163 78 50 301 13971374 = 33468074 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_4 : triRankChunk 368 163 163 78 50 251 33468074 = 66072887 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_5 : triRankChunk 368 163 163 78 50 201 66072887 = 114550637 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_6 : triRankChunk 368 163 163 78 50 151 114550637 = 179864900 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_7 : triRankChunk 368 163 163 78 50 101 179864900 = 251831225 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_8 : triRankChunk 368 163 163 78 50 51 251831225 = 295168597 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_9 : triRankChunk 368 163 163 78 50 1 295168597 = 302910522 := by decide +kernel
private theorem hTR_m368_500_163_163_78_11_10 : triRankChunk 368 163 163 78 1 0 302910522 = 302910890 := by decide +kernel
theorem hTR_m368_500_163_163_78_11 : triRankFastB 368 500 163 163 78 = 302910890 := by
  apply triRankFastB_of_chunk
  rw [show 500 + 1 = 50 + 451 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_0]
  rw [show 451 = 50 + 401 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_1]
  rw [show 401 = 50 + 351 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_2]
  rw [show 351 = 50 + 301 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_3]
  rw [show 301 = 50 + 251 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_4]
  rw [show 251 = 50 + 201 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_5]
  rw [show 201 = 50 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_6]
  rw [show 151 = 50 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_7]
  rw [show 101 = 50 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_8]
  rw [show 51 = 50 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_m368_500_163_163_78_11_9]
  exact hTR_m368_500_163_163_78_11_10
private theorem hPK_m368_500_163_163_78_11_0 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 798 0 0 = (1018300, 14241676) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_1 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 770 1018300 14241676 = (7349093, 120009684) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_2 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 742 7349093 120009684 = (23500771, 439357389) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_3 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 714 23500771 439357389 = (53418291, 1125998726) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_4 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 686 53418291 1125998726 = (100483176, 2359411480) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_5 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 658 100483176 2359411480 = (167164929, 4338509857) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_6 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 630 167164929 4338509857 = (239417280, 7246427561) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_7 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 602 239417280 7246427561 = (308224122, 11237390977) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_8 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 574 308224122 11237390977 = (372764878, 16404452750) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_9 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 546 372764878 16404452750 = (432426305, 22694671626) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_10 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 518 432426305 22694671626 = (486865209, 29921153375) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_11 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 490 486865209 29921153375 = (535980205, 37812172161) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_12 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 462 535980205 37812172161 = (579768705, 46070023763) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_13 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 434 579768705 46070023763 = (618230709, 54396424405) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_14 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 406 618230709 54396424405 = (651366217, 62493090311) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_15 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 378 651366217 62493090311 = (679175229, 70061737705) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_16 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 350 679175229 70061737705 = (701657745, 76804082811) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_17 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 322 701657745 76804082811 = (718816924, 82422925334) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_18 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 294 718816924 82422925334 = (730816044, 86680433569) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_19 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 266 730816044 86680433569 = (738212692, 89508065327) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_20 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 238 738212692 89508065327 = (741884948, 91015886726) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_21 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 210 741884948 91015886726 = (743018220, 91515587425) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_22 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 182 743018220 91515587425 = (743087664, 91548371782) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_23 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 154 743087664 91548371782 = (743087664, 91548371782) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_24 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 126 743087664 91548371782 = (743087664, 91548371782) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_25 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 98 743087664 91548371782 = (743087664, 91548371782) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_26 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 70 743087664 91548371782 = (743087664, 91548371782) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_27 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 42 743087664 91548371782 = (743087664, 91548371782) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_28 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 28 14 743087664 91548371782 = (743087664, 91548371782) := by decide +kernel
private theorem hPK_m368_500_163_163_78_11_29 : pluckerChunk 500 163 163 78 663 11 82 cML_m368_500_163_163_78_11 rIL_m368_500_163_163_78_11 6794 14 0 743087664 91548371782 = (743087664, 91548371782) := by decide +kernel
theorem hPK_m368_500_163_163_78_11 : pluckerUGFast 500 163 163 78 663 11 = (743087664, 91548371782) := by
  apply pluckerUGFast_of_chunk hMF_m368_500_163_163_78_11 hsB_m368_500_163_163_78_11 hML_m368_500_163_163_78_11 hRL_m368_500_163_163_78_11
  rw [show 163 + 663 = 28 + 798 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_0]
  rw [show 798 = 28 + 770 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_1]
  rw [show 770 = 28 + 742 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_2]
  rw [show 742 = 28 + 714 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_3]
  rw [show 714 = 28 + 686 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_4]
  rw [show 686 = 28 + 658 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_5]
  rw [show 658 = 28 + 630 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_6]
  rw [show 630 = 28 + 602 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_7]
  rw [show 602 = 28 + 574 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_8]
  rw [show 574 = 28 + 546 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_9]
  rw [show 546 = 28 + 518 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_10]
  rw [show 518 = 28 + 490 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_11]
  rw [show 490 = 28 + 462 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_12]
  rw [show 462 = 28 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_13]
  rw [show 434 = 28 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_14]
  rw [show 406 = 28 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_15]
  rw [show 378 = 28 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_16]
  rw [show 350 = 28 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_17]
  rw [show 322 = 28 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_18]
  rw [show 294 = 28 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_19]
  rw [show 266 = 28 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_20]
  rw [show 238 = 28 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_21]
  rw [show 210 = 28 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_22]
  rw [show 182 = 28 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_23]
  rw [show 154 = 28 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_24]
  rw [show 126 = 28 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_25]
  rw [show 98 = 28 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_26]
  rw [show 70 = 28 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_27]
  rw [show 42 = 28 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m368_500_163_163_78_11_28]
  exact hPK_m368_500_163_163_78_11_29

private def cML_m162_220_71_71_33_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_m162_220_71_71_33_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_m162_220_71_71_33_5 : cFastB 71 71 33 291 71 71 = 1326 := by decide +kernel
private theorem hsB_m162_220_71_71_33_5 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_m162_220_71_71_33_5 : buildCMid 71 71 33 291 (nmin (220 + 1) 71) 0 = cML_m162_220_71_71_33_5 := by decide +kernel
private theorem hRL_m162_220_71_71_33_5 : buildRInf 5 1326 200 1 = rIL_m162_220_71_71_33_5 := by decide +kernel
theorem hTS_m162_220_71_71_33_5 : triStatsFast 220 71 71 33 = (245973, 31275257, 11280911) := by decide +kernel
private theorem hTR_m162_220_71_71_33_5_0 : triRankChunk 162 71 71 33 80 141 0 = 944384 := by decide +kernel
private theorem hTR_m162_220_71_71_33_5_1 : triRankChunk 162 71 71 33 80 61 944384 = 7543071 := by decide +kernel
private theorem hTR_m162_220_71_71_33_5_2 : triRankChunk 162 71 71 33 61 0 7543071 = 11575725 := by decide +kernel
theorem hTR_m162_220_71_71_33_5 : triRankFastB 162 220 71 71 33 = 11575725 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_m162_220_71_71_33_5_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_m162_220_71_71_33_5_1]
  exact hTR_m162_220_71_71_33_5_2
private theorem hPK_m162_220_71_71_33_5_0 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 322 0 0 = (1174901, 10581674) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_1 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 282 1174901 10581674 = (7842240, 100367926) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_2 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 242 7842240 100367926 = (15920754, 364197201) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_3 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 202 15920754 364197201 = (22006293, 786857909) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_4 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 162 22006293 786857909 = (25970453, 1217936249) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_5 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 122 25970453 1217936249 = (27831442, 1490831351) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_6 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 82 27831442 1490831351 = (28127747, 1544327600) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_7 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 42 28127747 1544327600 = (28127747, 1544327600) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_8 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 40 2 28127747 1544327600 = (28127747, 1544327600) := by decide +kernel
private theorem hPK_m162_220_71_71_33_5_9 : pluckerChunk 220 71 71 33 291 5 36 cML_m162_220_71_71_33_5 rIL_m162_220_71_71_33_5 1326 2 0 28127747 1544327600 = (28127747, 1544327600) := by decide +kernel
theorem hPK_m162_220_71_71_33_5 : pluckerUGFast 220 71 71 33 291 5 = (28127747, 1544327600) := by
  apply pluckerUGFast_of_chunk hMF_m162_220_71_71_33_5 hsB_m162_220_71_71_33_5 hML_m162_220_71_71_33_5 hRL_m162_220_71_71_33_5
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m162_220_71_71_33_5_8]
  exact hPK_m162_220_71_71_33_5_9

private def cML_m154_209_67_67_31_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_m154_209_67_67_31_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167]
private theorem hMF_m154_209_67_67_31_10 : cFastB 67 67 31 276 67 67 = 1184 := by decide +kernel
private theorem hsB_m154_209_67_67_31_10 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_m154_209_67_67_31_10 : buildCMid 67 67 31 276 (nmin (209 + 1) 67) 0 = cML_m154_209_67_67_31_10 := by decide +kernel
private theorem hRL_m154_209_67_67_31_10 : buildRInf 10 1184 200 1 = rIL_m154_209_67_67_31_10 := by decide +kernel
theorem hTS_m154_209_67_67_31_10 : triStatsFast 209 67 67 31 = (208976, 25220384, 9040928) := by decide +kernel
private theorem hTR_m154_209_67_67_31_10_0 : triRankChunk 154 67 67 31 80 130 0 = 887115 := by decide +kernel
private theorem hTR_m154_209_67_67_31_10_1 : triRankChunk 154 67 67 31 80 50 887115 = 6953695 := by decide +kernel
private theorem hTR_m154_209_67_67_31_10_2 : triRankChunk 154 67 67 31 50 0 6953695 = 9371235 := by decide +kernel
theorem hTR_m154_209_67_67_31_10 : triRankFastB 154 209 67 67 31 = 9371235 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_31_10_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_31_10_1]
  exact hTR_m154_209_67_67_31_10_2
private theorem hPK_m154_209_67_67_31_10_0 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 303 0 0 = (1079701, 15125955) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_1 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 263 1079701 15125955 = (6897487, 127692639) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_2 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 223 6897487 127692639 = (13098383, 405258427) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_3 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 183 13098383 405258427 = (17425503, 767822507) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_4 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 143 17425503 767822507 = (19858223, 1066418586) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_5 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 103 19858223 1066418586 = (20537193, 1174292772) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_6 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 63 20537193 1174292772 = (20546035, 1176002506) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_7 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 40 23 20546035 1176002506 = (20546035, 1176002506) := by decide +kernel
private theorem hPK_m154_209_67_67_31_10_8 : pluckerChunk 209 67 67 31 276 10 34 cML_m154_209_67_67_31_10 rIL_m154_209_67_67_31_10 1184 23 0 20546035 1176002506 = (20546035, 1176002506) := by decide +kernel
theorem hPK_m154_209_67_67_31_10 : pluckerUGFast 209 67 67 31 276 10 = (20546035, 1176002506) := by
  apply pluckerUGFast_of_chunk hMF_m154_209_67_67_31_10 hsB_m154_209_67_67_31_10 hML_m154_209_67_67_31_10 hRL_m154_209_67_67_31_10
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_31_10_7]
  exact hPK_m154_209_67_67_31_10_8

private def cML_m146_199_63_63_30_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_m146_199_63_63_30_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_m146_199_63_63_30_39 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem hsB_m146_199_63_63_30_39 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_m146_199_63_63_30_39 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_m146_199_63_63_30_39 := by decide +kernel
private theorem hRL_m146_199_63_63_30_39 : buildRInf 39 1054 200 1 = rIL_m146_199_63_63_30_39 := by decide +kernel
theorem hTS_m146_199_63_63_30_39 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem hTR_m146_199_63_63_30_39_0 : triRankChunk 146 63 63 30 80 120 0 = 802667 := by decide +kernel
private theorem hTR_m146_199_63_63_30_39_1 : triRankChunk 146 63 63 30 80 40 802667 = 6209148 := by decide +kernel
private theorem hTR_m146_199_63_63_30_39_2 : triRankChunk 146 63 63 30 40 0 6209148 = 7525391 := by decide +kernel
theorem hTR_m146_199_63_63_30_39 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_30_39_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_30_39_1]
  exact hTR_m146_199_63_63_30_39_2
private theorem hPK_m146_199_63_63_30_39_0 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 285 0 0 = (847651, 36465413) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_1 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 245 847651 36465413 = (4982834, 244971380) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_2 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 205 4982834 244971380 = (8565994, 540650080) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_3 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 165 8565994 540650080 = (10462754, 771366928) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_4 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 125 10462754 771366928 = (10832969, 829429768) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_5 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 85 10832969 829429768 = (10832969, 829429768) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_6 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 45 10832969 829429768 = (10832969, 829429768) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_7 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 40 5 10832969 829429768 = (10832969, 829429768) := by decide +kernel
private theorem hPK_m146_199_63_63_30_39_8 : pluckerChunk 199 63 63 30 262 39 32 cML_m146_199_63_63_30_39 rIL_m146_199_63_63_30_39 1054 5 0 10832969 829429768 = (10832969, 829429768) := by decide +kernel
theorem hPK_m146_199_63_63_30_39 : pluckerUGFast 199 63 63 30 262 39 = (10832969, 829429768) := by
  apply pluckerUGFast_of_chunk hMF_m146_199_63_63_30_39 hsB_m146_199_63_63_30_39 hML_m146_199_63_63_30_39 hRL_m146_199_63_63_30_39
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_39_7]
  exact hPK_m146_199_63_63_30_39_8

private def cML_m140_191_59_59_27_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_m140_191_59_59_27_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917]
private theorem hMF_m140_191_59_59_27_13 : cFastB 59 59 27 250 59 59 = 924 := by decide +kernel
private theorem hsB_m140_191_59_59_27_13 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_m140_191_59_59_27_13 : buildCMid 59 59 27 250 (nmin (191 + 1) 59) 0 = cML_m140_191_59_59_27_13 := by decide +kernel
private theorem hRL_m140_191_59_59_27_13 : buildRInf 13 924 200 1 = rIL_m140_191_59_59_27_13 := by decide +kernel
theorem hTS_m140_191_59_59_27_13 : triStatsFast 191 59 59 27 = (150150, 16482004, 5718608) := by decide +kernel
private theorem hTR_m140_191_59_59_27_13_0 : triRankChunk 140 59 59 27 80 112 0 = 717202 := by decide +kernel
private theorem hTR_m140_191_59_59_27_13_1 : triRankChunk 140 59 59 27 80 32 717202 = 5425238 := by decide +kernel
private theorem hTR_m140_191_59_59_27_13_2 : triRankChunk 140 59 59 27 32 0 5425238 = 6121675 := by decide +kernel
theorem hTR_m140_191_59_59_27_13 : triRankFastB 140 191 59 59 27 = 6121675 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_59_59_27_13_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_59_59_27_13_1]
  exact hTR_m140_191_59_59_27_13_2
private theorem hPK_m140_191_59_59_27_13_0 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 40 269 0 0 = (954751, 16244289) := by decide +kernel
private theorem hPK_m140_191_59_59_27_13_1 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 40 229 954751 16244289 = (5391184, 127094321) := by decide +kernel
private theorem hPK_m140_191_59_59_27_13_2 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 40 189 5391184 127094321 = (9239340, 347696727) := by decide +kernel
private theorem hPK_m140_191_59_59_27_13_3 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 40 149 9239340 347696727 = (11609260, 576772847) := by decide +kernel
private theorem hPK_m140_191_59_59_27_13_4 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 40 109 11609260 576772847 = (12515211, 698244536) := by decide +kernel
private theorem hPK_m140_191_59_59_27_13_5 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 40 69 12515211 698244536 = (12559216, 705597778) := by decide +kernel
private theorem hPK_m140_191_59_59_27_13_6 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 40 29 12559216 705597778 = (12559216, 705597778) := by decide +kernel
private theorem hPK_m140_191_59_59_27_13_7 : pluckerChunk 191 59 59 27 250 13 30 cML_m140_191_59_59_27_13 rIL_m140_191_59_59_27_13 924 29 0 12559216 705597778 = (12559216, 705597778) := by decide +kernel
theorem hPK_m140_191_59_59_27_13 : pluckerUGFast 191 59 59 27 250 13 = (12559216, 705597778) := by
  apply pluckerUGFast_of_chunk hMF_m140_191_59_59_27_13 hsB_m140_191_59_59_27_13 hML_m140_191_59_59_27_13 hRL_m140_191_59_59_27_13
  rw [show 59 + 250 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_13_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_13_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_13_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_13_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_13_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_13_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_59_59_27_13_6]
  exact hPK_m140_191_59_59_27_13_7

private def cML_m135_184_58_58_27_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_m135_184_58_58_27_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874]
private theorem hMF_m135_184_58_58_27_19 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem hsB_m135_184_58_58_27_19 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_m135_184_58_58_27_19 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_m135_184_58_58_27_19 := by decide +kernel
private theorem hRL_m135_184_58_58_27_19 : buildRInf 19 896 200 1 = rIL_m135_184_58_58_27_19 := by decide +kernel
theorem hTS_m135_184_58_58_27_19 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem hTR_m135_184_58_58_27_19_0 : triRankChunk 135 58 58 27 80 105 0 = 741509 := by decide +kernel
private theorem hTR_m135_184_58_58_27_19_1 : triRankChunk 135 58 58 27 80 25 741509 = 5141724 := by decide +kernel
private theorem hTR_m135_184_58_58_27_19_2 : triRankChunk 135 58 58 27 25 0 5141724 = 5483949 := by decide +kernel
theorem hTR_m135_184_58_58_27_19 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_27_19_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_27_19_1]
  exact hTR_m135_184_58_58_27_19_2
private theorem hPK_m135_184_58_58_27_19_0 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 40 260 0 0 = (877401, 20195838) := by decide +kernel
private theorem hPK_m135_184_58_58_27_19_1 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 40 220 877401 20195838 = (4801861, 145599677) := by decide +kernel
private theorem hPK_m135_184_58_58_27_19_2 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 40 180 4801861 145599677 = (7986781, 355893437) := by decide +kernel
private theorem hPK_m135_184_58_58_27_19_3 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 40 140 7986781 355893437 = (9738101, 539995197) := by decide +kernel
private theorem hPK_m135_184_58_58_27_19_4 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 40 100 9738101 539995197 = (10147230, 597480911) := by decide +kernel
private theorem hPK_m135_184_58_58_27_19_5 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 40 60 10147230 597480911 = (10147334, 597499606) := by decide +kernel
private theorem hPK_m135_184_58_58_27_19_6 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 40 20 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem hPK_m135_184_58_58_27_19_7 : pluckerChunk 184 58 58 27 242 19 29 cML_m135_184_58_58_27_19 rIL_m135_184_58_58_27_19 896 20 0 10147334 597499606 = (10147334, 597499606) := by decide +kernel
theorem hPK_m135_184_58_58_27_19 : pluckerUGFast 184 58 58 27 242 19 = (10147334, 597499606) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_58_58_27_19 hsB_m135_184_58_58_27_19 hML_m135_184_58_58_27_19 hRL_m135_184_58_58_27_19
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_19_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_19_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_19_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_19_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_19_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_19_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_19_6]
  exact hPK_m135_184_58_58_27_19_7

private def cML_m133_182_55_55_21_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 560, 580, 599, 617, 634, 650, 665, 679, 692, 704, 715, 725, 734, 742, 749, 755, 760, 764, 767, 769]
private def rIL_m133_182_55_55_21_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751]
private theorem hMF_m133_182_55_55_21_21 : cFastB 55 55 21 237 55 55 = 770 := by decide +kernel
private theorem hsB_m133_182_55_55_21_21 : Nat.sqrt 770 = 27 := by decide +kernel
private theorem hML_m133_182_55_55_21_21 : buildCMid 55 55 21 237 (nmin (182 + 1) 55) 0 = cML_m133_182_55_55_21_21 := by decide +kernel
private theorem hRL_m133_182_55_55_21_21 : buildRInf 21 770 200 1 = rIL_m133_182_55_55_21_21 := by decide +kernel
theorem hTS_m133_182_55_55_21_21 : triStatsFast 182 55 55 21 = (119735, 12487475, 4165007) := by decide +kernel
private theorem hTR_m133_182_55_55_21_21_0 : triRankChunk 133 55 55 21 80 103 0 = 612797 := by decide +kernel
private theorem hTR_m133_182_55_55_21_21_1 : triRankChunk 133 55 55 21 80 23 612797 = 4374221 := by decide +kernel
private theorem hTR_m133_182_55_55_21_21_2 : triRankChunk 133 55 55 21 23 0 4374221 = 4642060 := by decide +kernel
theorem hTR_m133_182_55_55_21_21 : triRankFastB 133 182 55 55 21 = 4642060 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_55_55_21_21_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_m133_182_55_55_21_21_1]
  exact hTR_m133_182_55_55_21_21_2
private theorem hPK_m133_182_55_55_21_21_0 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 40 252 0 0 = (853601, 21356284) := by decide +kernel
private theorem hPK_m133_182_55_55_21_21_1 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 40 212 853601 21356284 = (4245171, 142886925) := by decide +kernel
private theorem hPK_m133_182_55_55_21_21_2 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 40 172 4245171 142886925 = (6791171, 325454225) := by decide +kernel
private theorem hPK_m133_182_55_55_21_21_3 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 40 132 6791171 325454225 = (8105171, 470845469) := by decide +kernel
private theorem hPK_m133_182_55_55_21_21_4 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 40 92 8105171 470845469 = (8326816, 502956532) := by decide +kernel
private theorem hPK_m133_182_55_55_21_21_5 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 40 52 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem hPK_m133_182_55_55_21_21_6 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 40 12 8326816 502956532 = (8326816, 502956532) := by decide +kernel
private theorem hPK_m133_182_55_55_21_21_7 : pluckerChunk 182 55 55 21 237 21 27 cML_m133_182_55_55_21_21 rIL_m133_182_55_55_21_21 770 12 0 8326816 502956532 = (8326816, 502956532) := by decide +kernel
theorem hPK_m133_182_55_55_21_21 : pluckerUGFast 182 55 55 21 237 21 = (8326816, 502956532) := by
  apply pluckerUGFast_of_chunk hMF_m133_182_55_55_21_21 hsB_m133_182_55_55_21_21 hML_m133_182_55_55_21_21 hRL_m133_182_55_55_21_21
  rw [show 55 + 237 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_21_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_21_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_21_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_21_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_21_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_21_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_m133_182_55_55_21_21_6]
  exact hPK_m133_182_55_55_21_21_7

private def cML_m127_173_53_53_22_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_m127_173_53_53_22_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726]
private theorem hMF_m127_173_53_53_22_19 : cFastB 53 53 22 226 53 53 = 736 := by decide +kernel
private theorem hsB_m127_173_53_53_22_19 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem hML_m127_173_53_53_22_19 : buildCMid 53 53 22 226 (nmin (173 + 1) 53) 0 = cML_m127_173_53_53_22_19 := by decide +kernel
private theorem hRL_m127_173_53_53_22_19 : buildRInf 19 736 200 1 = rIL_m127_173_53_53_22_19 := by decide +kernel
theorem hTS_m127_173_53_53_22_19 : triStatsFast 173 53 53 22 = (108560, 10781296, 3677332) := by decide +kernel
private theorem hTR_m127_173_53_53_22_19_0 : triRankChunk 127 53 53 22 80 94 0 = 641652 := by decide +kernel
private theorem hTR_m127_173_53_53_22_19_1 : triRankChunk 127 53 53 22 80 14 641652 = 3967462 := by decide +kernel
private theorem hTR_m127_173_53_53_22_19_2 : triRankChunk 127 53 53 22 14 0 3967462 = 4033122 := by decide +kernel
theorem hTR_m127_173_53_53_22_19 : triRankFastB 127 173 53 53 22 = 4033122 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_m127_173_53_53_22_19_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_m127_173_53_53_22_19_1]
  exact hTR_m127_173_53_53_22_19_2
private theorem hPK_m127_173_53_53_22_19_0 : pluckerChunk 173 53 53 22 226 19 27 cML_m127_173_53_53_22_19 rIL_m127_173_53_53_22_19 736 40 239 0 0 = (811951, 18692259) := by decide +kernel
private theorem hPK_m127_173_53_53_22_19_1 : pluckerChunk 173 53 53 22 226 19 27 cML_m127_173_53_53_22_19 rIL_m127_173_53_53_22_19 736 40 199 811951 18692259 = (3914585, 125562618) := by decide +kernel
private theorem hPK_m127_173_53_53_22_19_2 : pluckerChunk 173 53 53 22 226 19 27 cML_m127_173_53_53_22_19 rIL_m127_173_53_53_22_19 736 40 159 3914585 125562618 = (6132745, 282675698) := by decide +kernel
private theorem hPK_m127_173_53_53_22_19_3 : pluckerChunk 173 53 53 22 226 19 27 cML_m127_173_53_53_22_19 rIL_m127_173_53_53_22_19 736 40 119 6132745 282675698 = (7173386, 396450268) := by decide +kernel
private theorem hPK_m127_173_53_53_22_19_4 : pluckerChunk 173 53 53 22 226 19 27 cML_m127_173_53_53_22_19 rIL_m127_173_53_53_22_19 736 40 79 7173386 396450268 = (7282726, 412027915) := by decide +kernel
private theorem hPK_m127_173_53_53_22_19_5 : pluckerChunk 173 53 53 22 226 19 27 cML_m127_173_53_53_22_19 rIL_m127_173_53_53_22_19 736 40 39 7282726 412027915 = (7282726, 412027915) := by decide +kernel
private theorem hPK_m127_173_53_53_22_19_6 : pluckerChunk 173 53 53 22 226 19 27 cML_m127_173_53_53_22_19 rIL_m127_173_53_53_22_19 736 39 0 7282726 412027915 = (7282726, 412027915) := by decide +kernel
theorem hPK_m127_173_53_53_22_19 : pluckerUGFast 173 53 53 22 226 19 = (7282726, 412027915) := by
  apply pluckerUGFast_of_chunk hMF_m127_173_53_53_22_19 hsB_m127_173_53_53_22_19 hML_m127_173_53_53_22_19 hRL_m127_173_53_53_22_19
  rw [show 53 + 226 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_19_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_19_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_19_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_19_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_19_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_19_5]
  exact hPK_m127_173_53_53_22_19_6

private def cML_m117_160_48_48_19_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_m117_160_48_48_19_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem hMF_m117_160_48_48_19_19 : cFastB 48 48 19 208 48 48 = 600 := by decide +kernel
private theorem hsB_m117_160_48_48_19_19 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem hML_m117_160_48_48_19_19 : buildCMid 48 48 19 208 (nmin (160 + 1) 48) 0 = cML_m117_160_48_48_19_19 := by decide +kernel
private theorem hRL_m117_160_48_48_19_19 : buildRInf 19 600 200 1 = rIL_m117_160_48_48_19_19 := by decide +kernel
theorem hTS_m117_160_48_48_19_19 : triStatsFast 160 48 48 19 = (82200, 7529950, 2506590) := by decide +kernel
private theorem hTR_m117_160_48_48_19_19_0 : triRankChunk 117 48 48 19 80 81 0 = 555534 := by decide +kernel
private theorem hTR_m117_160_48_48_19_19_1 : triRankChunk 117 48 48 19 80 1 555534 = 2811312 := by decide +kernel
private theorem hTR_m117_160_48_48_19_19_2 : triRankChunk 117 48 48 19 1 0 2811312 = 2811429 := by decide +kernel
theorem hTR_m117_160_48_48_19_19 : triRankFastB 117 160 48 48 19 = 2811429 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_m117_160_48_48_19_19_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_m117_160_48_48_19_19_1]
  exact hTR_m117_160_48_48_19_19_2
private theorem hPK_m117_160_48_48_19_19_0 : pluckerChunk 160 48 48 19 208 19 24 cML_m117_160_48_48_19_19 rIL_m117_160_48_48_19_19 600 40 216 0 0 = (734601, 16915302) := by decide +kernel
private theorem hPK_m117_160_48_48_19_19_1 : pluckerChunk 160 48 48 19 208 19 24 cML_m117_160_48_48_19_19 rIL_m117_160_48_48_19_19 600 40 176 734601 16915302 = (3045596, 103027447) := by decide +kernel
private theorem hPK_m117_160_48_48_19_19_2 : pluckerChunk 160 48 48 19 208 19 24 cML_m117_160_48_48_19_19 rIL_m117_160_48_48_19_19 600 40 136 3045596 103027447 = (4487396, 211459047) := by decide +kernel
private theorem hPK_m117_160_48_48_19_19_3 : pluckerChunk 160 48 48 19 208 19 24 cML_m117_160_48_48_19_19 rIL_m117_160_48_48_19_19 600 40 96 4487396 211459047 = (4977341, 266344612) := by decide +kernel
private theorem hPK_m117_160_48_48_19_19_4 : pluckerChunk 160 48 48 19 208 19 24 cML_m117_160_48_48_19_19 rIL_m117_160_48_48_19_19 600 40 56 4977341 266344612 = (4983521, 267245996) := by decide +kernel
private theorem hPK_m117_160_48_48_19_19_5 : pluckerChunk 160 48 48 19 208 19 24 cML_m117_160_48_48_19_19 rIL_m117_160_48_48_19_19 600 40 16 4983521 267245996 = (4983521, 267245996) := by decide +kernel
private theorem hPK_m117_160_48_48_19_19_6 : pluckerChunk 160 48 48 19 208 19 24 cML_m117_160_48_48_19_19 rIL_m117_160_48_48_19_19 600 16 0 4983521 267245996 = (4983521, 267245996) := by decide +kernel
theorem hPK_m117_160_48_48_19_19 : pluckerUGFast 160 48 48 19 208 19 = (4983521, 267245996) := by
  apply pluckerUGFast_of_chunk hMF_m117_160_48_48_19_19 hsB_m117_160_48_48_19_19 hML_m117_160_48_48_19_19 hRL_m117_160_48_48_19_19
  rw [show 48 + 208 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_160_48_48_19_19_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_160_48_48_19_19_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_160_48_48_19_19_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_160_48_48_19_19_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_160_48_48_19_19_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_160_48_48_19_19_5]
  exact hPK_m117_160_48_48_19_19_6

private def cML_m100_137_41_41_16_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_m100_137_41_41_16_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_m100_137_41_41_16_15 : cFastB 41 41 16 178 41 41 = 442 := by decide +kernel
private theorem hsB_m100_137_41_41_16_15 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem hML_m100_137_41_41_16_15 : buildCMid 41 41 16 178 (nmin (137 + 1) 41) 0 = cML_m100_137_41_41_16_15 := by decide +kernel
private theorem hRL_m100_137_41_41_16_15 : buildRInf 15 442 200 1 = rIL_m100_137_41_41_16_15 := by decide +kernel
theorem hTS_m100_137_41_41_16_15 : triStatsFast 137 41 41 16 = (51935, 4072146, 1348797) := by decide +kernel
private theorem hTR_m100_137_41_41_16_15_0 : triRankChunk 100 41 41 16 80 58 0 = 484337 := by decide +kernel
private theorem hTR_m100_137_41_41_16_15_1 : triRankChunk 100 41 41 16 58 0 484337 = 1517291 := by decide +kernel
theorem hTR_m100_137_41_41_16_15 : triRankFastB 100 137 41 41 16 = 1517291 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_m100_137_41_41_16_15_0]
  exact hTR_m100_137_41_41_16_15_1
private theorem hPK_m100_137_41_41_16_15_0 : pluckerChunk 137 41 41 16 178 15 21 cML_m100_137_41_41_16_15 rIL_m100_137_41_41_16_15 442 40 179 0 0 = (617844, 11792706) := by decide +kernel
private theorem hPK_m100_137_41_41_16_15_1 : pluckerChunk 137 41 41 16 178 15 21 cML_m100_137_41_41_16_15 rIL_m100_137_41_41_16_15 442 40 139 617844 11792706 = (2003335, 63984250) := by decide +kernel
private theorem hPK_m100_137_41_41_16_15_2 : pluckerChunk 137 41 41 16 178 15 21 cML_m100_137_41_41_16_15 rIL_m100_137_41_41_16_15 442 40 99 2003335 63984250 = (2683855, 115777309) := by decide +kernel
private theorem hPK_m100_137_41_41_16_15_3 : pluckerChunk 137 41 41 16 178 15 21 cML_m100_137_41_41_16_15 rIL_m100_137_41_41_16_15 442 40 59 2683855 115777309 = (2767501, 124837089) := by decide +kernel
private theorem hPK_m100_137_41_41_16_15_4 : pluckerChunk 137 41 41 16 178 15 21 cML_m100_137_41_41_16_15 rIL_m100_137_41_41_16_15 442 40 19 2767501 124837089 = (2767501, 124837089) := by decide +kernel
private theorem hPK_m100_137_41_41_16_15_5 : pluckerChunk 137 41 41 16 178 15 21 cML_m100_137_41_41_16_15 rIL_m100_137_41_41_16_15 442 19 0 2767501 124837089 = (2767501, 124837089) := by decide +kernel
theorem hPK_m100_137_41_41_16_15 : pluckerUGFast 137 41 41 16 178 15 = (2767501, 124837089) := by
  apply pluckerUGFast_of_chunk hMF_m100_137_41_41_16_15 hsB_m100_137_41_41_16_15 hML_m100_137_41_41_16_15 hRL_m100_137_41_41_16_15
  rw [show 41 + 178 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_15_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_15_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_15_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_15_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_m100_137_41_41_16_15_4]
  exact hPK_m100_137_41_41_16_15_5

private def cML_m95_130_38_38_15_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_m95_130_38_38_15_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361]
private theorem hMF_m95_130_38_38_15_14 : cFastB 38 38 15 168 38 38 = 384 := by decide +kernel
private theorem hsB_m95_130_38_38_15_14 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_m95_130_38_38_15_14 : buildCMid 38 38 15 168 (nmin (130 + 1) 38) 0 = cML_m95_130_38_38_15_14 := by decide +kernel
private theorem hRL_m95_130_38_38_15_14 : buildRInf 14 384 200 1 = rIL_m95_130_38_38_15_14 := by decide +kernel
theorem hTS_m95_130_38_38_15_14 : triStatsFast 130 38 38 15 = (43008, 3190816, 1036992) := by decide +kernel
private theorem hTR_m95_130_38_38_15_14_0 : triRankChunk 95 38 38 15 80 51 0 = 444156 := by decide +kernel
private theorem hTR_m95_130_38_38_15_14_1 : triRankChunk 95 38 38 15 51 0 444156 = 1200860 := by decide +kernel
theorem hTR_m95_130_38_38_15_14 : triRankFastB 95 130 38 38 15 = 1200860 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_m95_130_38_38_15_14_0]
  exact hTR_m95_130_38_38_15_14_1
private theorem hPK_m95_130_38_38_15_14_0 : pluckerChunk 130 38 38 15 168 14 19 cML_m95_130_38_38_15_14 rIL_m95_130_38_38_15_14 384 40 166 0 0 = (577082, 10491630) := by decide +kernel
private theorem hPK_m95_130_38_38_15_14_1 : pluckerChunk 130 38 38 15 168 14 19 cML_m95_130_38_38_15_14 rIL_m95_130_38_38_15_14 384 40 126 577082 10491630 = (1673063, 53283073) := by decide +kernel
private theorem hPK_m95_130_38_38_15_14_2 : pluckerChunk 130 38 38 15 168 14 19 cML_m95_130_38_38_15_14 rIL_m95_130_38_38_15_14 384 40 86 1673063 53283073 = (2154759, 90365987) := by decide +kernel
private theorem hPK_m95_130_38_38_15_14_3 : pluckerChunk 130 38 38 15 168 14 19 cML_m95_130_38_38_15_14 rIL_m95_130_38_38_15_14 384 40 46 2154759 90365987 = (2185589, 93703127) := by decide +kernel
private theorem hPK_m95_130_38_38_15_14_4 : pluckerChunk 130 38 38 15 168 14 19 cML_m95_130_38_38_15_14 rIL_m95_130_38_38_15_14 384 40 6 2185589 93703127 = (2185589, 93703127) := by decide +kernel
private theorem hPK_m95_130_38_38_15_14_5 : pluckerChunk 130 38 38 15 168 14 19 cML_m95_130_38_38_15_14 rIL_m95_130_38_38_15_14 384 6 0 2185589 93703127 = (2185589, 93703127) := by decide +kernel
theorem hPK_m95_130_38_38_15_14 : pluckerUGFast 130 38 38 15 168 14 = (2185589, 93703127) := by
  apply pluckerUGFast_of_chunk hMF_m95_130_38_38_15_14 hsB_m95_130_38_38_15_14 hML_m95_130_38_38_15_14 hRL_m95_130_38_38_15_14
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_14_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_14_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_14_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_14_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m95_130_38_38_15_14_4]
  exact hPK_m95_130_38_38_15_14_5

private def cML_m82_112_34_34_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_m82_112_34_34_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316]
private theorem hMF_m82_112_34_34_15_15 : cFastB 34 34 15 146 34 34 = 320 := by decide +kernel
private theorem hsB_m82_112_34_34_15_15 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_m82_112_34_34_15_15 : buildCMid 34 34 15 146 (nmin (112 + 1) 34) 0 = cML_m82_112_34_34_15_15 := by decide +kernel
private theorem hRL_m82_112_34_34_15_15 : buildRInf 15 320 200 1 = rIL_m82_112_34_34_15_15 := by decide +kernel
theorem hTS_m82_112_34_34_15_15 : triStatsFast 112 34 34 15 = (30720, 1972720, 669920) := by decide +kernel
private theorem hTR_m82_112_34_34_15_15_0 : triRankChunk 82 34 34 15 80 33 0 = 434981 := by decide +kernel
private theorem hTR_m82_112_34_34_15_15_1 : triRankChunk 82 34 34 15 33 0 434981 = 738150 := by decide +kernel
theorem hTR_m82_112_34_34_15_15 : triRankFastB 82 112 34 34 15 = 738150 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_m82_112_34_34_15_15_0]
  exact hTR_m82_112_34_34_15_15_1
private theorem hPK_m82_112_34_34_15_15_0 : pluckerChunk 112 34 34 15 146 15 17 cML_m82_112_34_34_15_15 rIL_m82_112_34_34_15_15 320 40 140 0 0 = (447612, 8832185) := by decide +kernel
private theorem hPK_m82_112_34_34_15_15_1 : pluckerChunk 112 34 34 15 146 15 17 cML_m82_112_34_34_15_15 rIL_m82_112_34_34_15_15 320 40 100 447612 8832185 = (1098372, 36703505) := by decide +kernel
private theorem hPK_m82_112_34_34_15_15_2 : pluckerChunk 112 34 34 15 146 15 17 cML_m82_112_34_34_15_15 rIL_m82_112_34_34_15_15 320 40 60 1098372 36703505 = (1254474, 48700820) := by decide +kernel
private theorem hPK_m82_112_34_34_15_15_3 : pluckerChunk 112 34 34 15 146 15 17 cML_m82_112_34_34_15_15 rIL_m82_112_34_34_15_15 320 40 20 1254474 48700820 = (1254474, 48700820) := by decide +kernel
private theorem hPK_m82_112_34_34_15_15_4 : pluckerChunk 112 34 34 15 146 15 17 cML_m82_112_34_34_15_15 rIL_m82_112_34_34_15_15 320 20 0 1254474 48700820 = (1254474, 48700820) := by decide +kernel
theorem hPK_m82_112_34_34_15_15 : pluckerUGFast 112 34 34 15 146 15 = (1254474, 48700820) := by
  apply pluckerUGFast_of_chunk hMF_m82_112_34_34_15_15 hsB_m82_112_34_34_15_15 hML_m82_112_34_34_15_15 hRL_m82_112_34_34_15_15
  rw [show 34 + 146 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_15_0]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_15_1]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_15_2]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m82_112_34_34_15_15_3]
  exact hPK_m82_112_34_34_15_15_4

private def cML_m72_99_29_29_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_m72_99_29_29_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem hMF_m72_99_29_29_12_12 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem hsB_m72_99_29_29_12_12 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_m72_99_29_29_12_12 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_m72_99_29_29_12_12 := by decide +kernel
private theorem hRL_m72_99_29_29_12_12 : buildRInf 12 234 200 1 = rIL_m72_99_29_29_12_12 := by decide +kernel
theorem hTS_m72_99_29_29_12_12 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem hTR_m72_99_29_29_12_12_0 : triRankChunk 72 29 29 12 80 20 0 = 337536 := by decide +kernel
private theorem hTR_m72_99_29_29_12_12_1 : triRankChunk 72 29 29 12 20 0 337536 = 421680 := by decide +kernel
theorem hTR_m72_99_29_29_12_12 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_m72_99_29_29_12_12_0]
  exact hTR_m72_99_29_29_12_12_1
private theorem hPK_m72_99_29_29_12_12_0 : pluckerChunk 99 29 29 12 128 12 15 cML_m72_99_29_29_12_12 rIL_m72_99_29_29_12_12 234 40 117 0 0 = (340969, 6155089) := by decide +kernel
private theorem hPK_m72_99_29_29_12_12_1 : pluckerChunk 99 29 29 12 128 12 15 cML_m72_99_29_29_12_12 rIL_m72_99_29_29_12_12 234 40 77 340969 6155089 = (704889, 21977749) := by decide +kernel
private theorem hPK_m72_99_29_29_12_12_2 : pluckerChunk 99 29 29 12 128 12 15 cML_m72_99_29_29_12_12 rIL_m72_99_29_29_12_12 234 40 37 704889 21977749 = (748740, 25248510) := by decide +kernel
private theorem hPK_m72_99_29_29_12_12_3 : pluckerChunk 99 29 29 12 128 12 15 cML_m72_99_29_29_12_12 rIL_m72_99_29_29_12_12 234 37 0 748740 25248510 = (748740, 25248510) := by decide +kernel
theorem hPK_m72_99_29_29_12_12 : pluckerUGFast 99 29 29 12 128 12 = (748740, 25248510) := by
  apply pluckerUGFast_of_chunk hMF_m72_99_29_29_12_12 hsB_m72_99_29_29_12_12 hML_m72_99_29_29_12_12 hRL_m72_99_29_29_12_12
  rw [show 29 + 128 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_99_29_29_12_12_0]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_99_29_29_12_12_1]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_99_29_29_12_12_2]
  exact hPK_m72_99_29_29_12_12_3

private def cML_m69_94_28_28_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_m69_94_28_28_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem hMF_m69_94_28_28_13_13 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem hsB_m69_94_28_28_13_13 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem hML_m69_94_28_28_13_13 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_m69_94_28_28_13_13 := by decide +kernel
private theorem hRL_m69_94_28_28_13_13 : buildRInf 13 224 200 1 = rIL_m69_94_28_28_13_13 := by decide +kernel
theorem hTS_m69_94_28_28_13_13 : triStatsFast 94 28 28 13 = (18144, 975576, 326697) := by decide +kernel
private theorem hTR_m69_94_28_28_13_13_0 : triRankChunk 69 28 28 13 80 15 0 = 330326 := by decide +kernel
private theorem hTR_m69_94_28_28_13_13_1 : triRankChunk 69 28 28 13 15 0 330326 = 370051 := by decide +kernel
theorem hTR_m69_94_28_28_13_13 : triRankFastB 69 94 28 28 13 = 370051 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_m69_94_28_28_13_13_0]
  exact hTR_m69_94_28_28_13_13_1
private theorem hPK_m69_94_28_28_13_13_0 : pluckerChunk 94 28 28 13 122 13 14 cML_m69_94_28_28_13_13 rIL_m69_94_28_28_13_13 224 40 110 0 0 = (304649, 5885681) := by decide +kernel
private theorem hPK_m69_94_28_28_13_13_1 : pluckerChunk 94 28 28 13 122 13 14 cML_m69_94_28_28_13_13 rIL_m69_94_28_28_13_13 224 40 70 304649 5885681 = (596369, 18913961) := by decide +kernel
private theorem hPK_m69_94_28_28_13_13_2 : pluckerChunk 94 28 28 13 122 13 14 cML_m69_94_28_28_13_13 rIL_m69_94_28_28_13_13 224 40 30 596369 18913961 = (615930, 20376650) := by decide +kernel
private theorem hPK_m69_94_28_28_13_13_3 : pluckerChunk 94 28 28 13 122 13 14 cML_m69_94_28_28_13_13 rIL_m69_94_28_28_13_13 224 30 0 615930 20376650 = (615930, 20376650) := by decide +kernel
theorem hPK_m69_94_28_28_13_13 : pluckerUGFast 94 28 28 13 122 13 = (615930, 20376650) := by
  apply pluckerUGFast_of_chunk hMF_m69_94_28_28_13_13 hsB_m69_94_28_28_13_13 hML_m69_94_28_28_13_13 hRL_m69_94_28_28_13_13
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_13_13_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_13_13_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_13_13_2]
  exact hPK_m69_94_28_28_13_13_3

private def cML_m59_81_23_23_11_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_m59_81_23_23_11_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem hMF_m59_81_23_23_11_11 : cFastB 23 23 11 104 23 23 = 156 := by decide +kernel
private theorem hsB_m59_81_23_23_11_11 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_m59_81_23_23_11_11 : buildCMid 23 23 11 104 (nmin (81 + 1) 23) 0 = cML_m59_81_23_23_11_11 := by decide +kernel
private theorem hRL_m59_81_23_23_11_11 : buildRInf 11 156 200 1 = rIL_m59_81_23_23_11_11 := by decide +kernel
theorem hTS_m59_81_23_23_11_11 : triStatsFast 81 23 23 11 = (10998, 506636, 162760) := by decide +kernel
private theorem hTR_m59_81_23_23_11_11_0 : triRankChunk 59 23 23 11 80 2 0 = 191569 := by decide +kernel
private theorem hTR_m59_81_23_23_11_11_1 : triRankChunk 59 23 23 11 2 0 191569 = 191802 := by decide +kernel
theorem hTR_m59_81_23_23_11_11 : triRankFastB 59 81 23 23 11 = 191802 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_m59_81_23_23_11_11_0]
  exact hTR_m59_81_23_23_11_11_1
private theorem hPK_m59_81_23_23_11_11_0 : pluckerChunk 81 23 23 11 104 11 12 cML_m59_81_23_23_11_11 rIL_m59_81_23_23_11_11 156 40 87 0 0 = (201285, 3810211) := by decide +kernel
private theorem hPK_m59_81_23_23_11_11_1 : pluckerChunk 81 23 23 11 104 11 12 cML_m59_81_23_23_11_11 rIL_m59_81_23_23_11_11 156 40 47 201285 3810211 = (324430, 9294845) := by decide +kernel
private theorem hPK_m59_81_23_23_11_11_2 : pluckerChunk 81 23 23 11 104 11 12 cML_m59_81_23_23_11_11 rIL_m59_81_23_23_11_11 156 40 7 324430 9294845 = (324729, 9317363) := by decide +kernel
private theorem hPK_m59_81_23_23_11_11_3 : pluckerChunk 81 23 23 11 104 11 12 cML_m59_81_23_23_11_11 rIL_m59_81_23_23_11_11 156 7 0 324729 9317363 = (324729, 9317363) := by decide +kernel
theorem hPK_m59_81_23_23_11_11 : pluckerUGFast 81 23 23 11 104 11 = (324729, 9317363) := by
  apply pluckerUGFast_of_chunk hMF_m59_81_23_23_11_11 hsB_m59_81_23_23_11_11 hML_m59_81_23_23_11_11 hRL_m59_81_23_23_11_11
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m59_81_23_23_11_11_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m59_81_23_23_11_11_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m59_81_23_23_11_11_2]
  exact hPK_m59_81_23_23_11_11_3

end Koala7039
