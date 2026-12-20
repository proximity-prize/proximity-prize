import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats390_126_126_59 : triStatsFast 390 126 126 59 = (1338240, 301713620, 109187000) := by decide +kernel

private theorem shapeRank287_390_126_126_59_0 : triRankChunk 287 126 126 59 70 321 0 = 1086790 := by decide +kernel
private theorem shapeRank287_390_126_126_59_1 : triRankChunk 287 126 126 59 70 251 1086790 = 8708522 := by decide +kernel
private theorem shapeRank287_390_126_126_59_2 : triRankChunk 287 126 126 59 70 181 8708522 = 30088384 := by decide +kernel
private theorem shapeRank287_390_126_126_59_3 : triRankChunk 287 126 126 59 70 111 30088384 = 70386410 := by decide +kernel
private theorem shapeRank287_390_126_126_59_4 : triRankChunk 287 126 126 59 70 41 70386410 = 107995733 := by decide +kernel
private theorem shapeRank287_390_126_126_59_5 : triRankChunk 287 126 126 59 41 0 107995733 = 111167370 := by decide +kernel
theorem shapeRank287_390_126_126_59 : triRankFastB 287 390 126 126 59 = 111167370 := by
  apply triRankFastB_of_chunk
  rw [show 390 + 1 = 70 + 321 by decide, triRankChunk_add, Nat.zero_add, shapeRank287_390_126_126_59_0]
  rw [show 321 = 70 + 251 by decide, triRankChunk_add, Nat.zero_add, shapeRank287_390_126_126_59_1]
  rw [show 251 = 70 + 181 by decide, triRankChunk_add, Nat.zero_add, shapeRank287_390_126_126_59_2]
  rw [show 181 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, shapeRank287_390_126_126_59_3]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, shapeRank287_390_126_126_59_4]
  exact shapeRank287_390_126_126_59_5

private def cML_shapeUG390_126_126_59_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2369, 2427, 2484, 2540, 2595, 2649, 2702, 2754, 2805, 2855, 2904, 2952, 2999, 3045, 3090, 3134, 3177, 3219, 3260, 3300, 3339, 3377, 3414, 3450, 3485, 3519, 3552, 3584, 3615, 3645, 3674, 3702, 3729, 3755, 3780, 3804, 3827, 3849, 3870, 3890, 3909, 3927, 3944, 3960, 3975, 3989, 4002, 4014, 4025, 4035, 4044, 4052, 4059, 4065, 4070, 4074, 4077, 4079]
private def rIL_shapeUG390_126_126_59_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584, 3646, 3708, 3771, 3834, 3898, 3962, 4027]
private theorem cMF_shapeUG390_126_126_59_11 : cFastB 126 126 59 516 126 126 = 4080 := by decide +kernel
private theorem root_shapeUG390_126_126_59_11 : Nat.sqrt 4080 = 63 := by decide +kernel
private theorem cm_shapeUG390_126_126_59_11 : buildCMid 126 126 59 516 (nmin (390 + 1) 126) 0 = cML_shapeUG390_126_126_59_11 := by decide +kernel
private theorem rl_shapeUG390_126_126_59_11 : buildRInf 11 4080 200 1 = rIL_shapeUG390_126_126_59_11 := by decide +kernel
private theorem shapeUG390_126_126_59_11_0 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 616 0 0 = (636048, 8791068) := by decide +kernel
private theorem shapeUG390_126_126_59_11_1 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 590 636048 8791068 = (4539636, 72637935) := by decide +kernel
private theorem shapeUG390_126_126_59_11_2 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 564 4539636 72637935 = (14402089, 262181629) := by decide +kernel
private theorem shapeUG390_126_126_59_11_3 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 538 14402089 262181629 = (32495837, 663850069) := by decide +kernel
private theorem shapeUG390_126_126_59_11_4 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 512 32495837 663850069 = (60528036, 1375617549) := by decide +kernel
private theorem shapeUG390_126_126_59_11_5 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 486 60528036 1375617549 = (91560411, 2487734688) := by decide +kernel
private theorem shapeUG390_126_126_59_11_6 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 460 91560411 2487734688 = (120595009, 4065240724) := by decide +kernel
private theorem shapeUG390_126_126_59_11_7 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 434 120595009 4065240724 = (147198890, 6112451197) := by decide +kernel
private theorem shapeUG390_126_126_59_11_8 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 408 147198890 6112451197 = (171119726, 8554618446) := by decide +kernel
private theorem shapeUG390_126_126_59_11_9 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 382 171119726 8554618446 = (192284220, 11264086662) := by decide +kernel
private theorem shapeUG390_126_126_59_11_10 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 356 192284220 11264086662 = (210690634, 14097748246) := by decide +kernel
private theorem shapeUG390_126_126_59_11_11 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 330 210690634 14097748246 = (226338968, 16912183038) := by decide +kernel
private theorem shapeUG390_126_126_59_11_12 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 304 226338968 16912183038 = (239229222, 19563970878) := by decide +kernel
private theorem shapeUG390_126_126_59_11_13 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 278 239229222 19563970878 = (249361396, 21909691606) := by decide +kernel
private theorem shapeUG390_126_126_59_11_14 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 252 249361396 21909691606 = (256736405, 23806172901) := by decide +kernel
private theorem shapeUG390_126_126_59_11_15 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 226 256736405 23806172901 = (261451089, 25138503117) := by decide +kernel
private theorem shapeUG390_126_126_59_11_16 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 200 261451089 25138503117 = (263901173, 25893684349) := by decide +kernel
private theorem shapeUG390_126_126_59_11_17 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 174 263901173 25893684349 = (264728181, 26170760706) := by decide +kernel
private theorem shapeUG390_126_126_59_11_18 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 148 264728181 26170760706 = (264798069, 26196087322) := by decide +kernel
private theorem shapeUG390_126_126_59_11_19 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 122 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem shapeUG390_126_126_59_11_20 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 96 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem shapeUG390_126_126_59_11_21 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 70 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem shapeUG390_126_126_59_11_22 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 44 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem shapeUG390_126_126_59_11_23 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 26 18 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem shapeUG390_126_126_59_11_24 : pluckerChunk 390 126 126 59 516 11 63 cML_shapeUG390_126_126_59_11 rIL_shapeUG390_126_126_59_11 4080 18 0 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
theorem shapeUG390_126_126_59_11 : pluckerUGFast 390 126 126 59 516 11 = (264798069, 26196087322) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG390_126_126_59_11 root_shapeUG390_126_126_59_11 cm_shapeUG390_126_126_59_11 rl_shapeUG390_126_126_59_11
  rw [show 126 + 516 = 26 + 616 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_0]
  rw [show 616 = 26 + 590 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_1]
  rw [show 590 = 26 + 564 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_2]
  rw [show 564 = 26 + 538 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_3]
  rw [show 538 = 26 + 512 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_4]
  rw [show 512 = 26 + 486 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_5]
  rw [show 486 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_6]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_7]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_8]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_9]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_10]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_11]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_12]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_13]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_14]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_15]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_16]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_17]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_18]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_19]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_20]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_21]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_22]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, shapeUG390_126_126_59_11_23]
  exact shapeUG390_126_126_59_11_24

end Koala7000.MiddleBanks
