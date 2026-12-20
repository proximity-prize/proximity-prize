import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats415_136_136_64 : triStatsFast 415 136 136 64 = (1651260, 396890780, 145424500) := by decide +kernel

private theorem shapeRank306_415_136_136_64_0 : triRankChunk 306 136 136 64 70 346 0 = 1284075 := by decide +kernel
private theorem shapeRank306_415_136_136_64_1 : triRankChunk 306 136 136 64 70 276 1284075 = 9786450 := by decide +kernel
private theorem shapeRank306_415_136_136_64_2 : triRankChunk 306 136 136 64 70 206 9786450 = 33333141 := by decide +kernel
private theorem shapeRank306_415_136_136_64_3 : triRankChunk 306 136 136 64 70 136 33333141 = 78366805 := by decide +kernel
private theorem shapeRank306_415_136_136_64_4 : triRankChunk 306 136 136 64 70 66 78366805 = 133347185 := by decide +kernel
private theorem shapeRank306_415_136_136_64_5 : triRankChunk 306 136 136 64 66 0 133347185 = 146239285 := by decide +kernel
theorem shapeRank306_415_136_136_64 : triRankFastB 306 415 136 136 64 = 146239285 := by
  apply triRankFastB_of_chunk
  rw [show 415 + 1 = 70 + 346 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_415_136_136_64_0]
  rw [show 346 = 70 + 276 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_415_136_136_64_1]
  rw [show 276 = 70 + 206 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_415_136_136_64_2]
  rw [show 206 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_415_136_136_64_3]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_415_136_136_64_4]
  exact shapeRank306_415_136_136_64_5

private def cML_shapeUG415_136_136_64_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2729, 2792, 2854, 2915, 2975, 3034, 3092, 3149, 3205, 3260, 3314, 3367, 3419, 3470, 3520, 3569, 3617, 3664, 3710, 3755, 3799, 3842, 3884, 3925, 3965, 4004, 4042, 4079, 4115, 4150, 4184, 4217, 4249, 4280, 4310, 4339, 4367, 4394, 4420, 4445, 4469, 4492, 4514, 4535, 4555, 4574, 4592, 4609, 4625, 4640, 4654, 4667, 4679, 4690, 4700, 4709, 4717, 4724, 4730, 4735, 4739, 4742, 4744]
private def rIL_shapeUG415_136_136_64_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522, 2575, 2628, 2682, 2736, 2791, 2846, 2902, 2958, 3015, 3072, 3130, 3188, 3247, 3306, 3366, 3426, 3487, 3548, 3610, 3672, 3735, 3798, 3862, 3926, 3991, 4056, 4122, 4188, 4255, 4322, 4390, 4458, 4527, 4596, 4666, 4736]
private theorem cMF_shapeUG415_136_136_64_12 : cFastB 136 136 64 551 136 136 = 4745 := by decide +kernel
private theorem root_shapeUG415_136_136_64_12 : Nat.sqrt 4745 = 68 := by decide +kernel
private theorem cm_shapeUG415_136_136_64_12 : buildCMid 136 136 64 551 (nmin (415 + 1) 136) 0 = cML_shapeUG415_136_136_64_12 := by decide +kernel
private theorem rl_shapeUG415_136_136_64_12 : buildRInf 12 4745 200 1 = rIL_shapeUG415_136_136_64_12 := by decide +kernel
private theorem shapeUG415_136_136_64_12_0 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 661 0 0 = (677544, 10041828) := by decide +kernel
private theorem shapeUG415_136_136_64_12_1 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 635 677544 10041828 = (4845708, 82371507) := by decide +kernel
private theorem shapeUG415_136_136_64_12_2 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 609 4845708 82371507 = (15406729, 295805102) := by decide +kernel
private theorem shapeUG415_136_136_64_12_3 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 583 15406729 295805102 = (34843949, 746354586) := by decide +kernel
private theorem shapeUG415_136_136_64_12_4 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 557 34843949 746354586 = (65221816, 1543156966) := by decide +kernel
private theorem shapeUG415_136_136_64_12_5 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 531 65221816 1543156966 = (103828361, 2797137021) := by decide +kernel
private theorem shapeUG415_136_136_64_12_6 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 505 103828361 2797137021 = (140796775, 4593068105) := by decide +kernel
private theorem shapeUG415_136_136_64_12_7 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 479 140796775 4593068105 = (175164873, 6975689439) := by decide +kernel
private theorem shapeUG415_136_136_64_12_8 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 453 175164873 6975689439 = (206553808, 9902228498) := by decide +kernel
private theorem shapeUG415_136_136_64_12_9 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 427 206553808 9902228498 = (234768256, 13256133427) := by decide +kernel
private theorem shapeUG415_136_136_64_12_10 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 401 234768256 13256133427 = (259775147, 16877532000) := by decide +kernel
private theorem shapeUG415_136_136_64_12_11 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 375 259775147 16877532000 = (281574418, 20599639025) := by decide +kernel
private theorem shapeUG415_136_136_64_12_12 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 349 281574418 20599639025 = (300166069, 24255658262) := by decide +kernel
private theorem shapeUG415_136_136_64_12_13 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 323 300166069 24255658262 = (315550100, 27678793471) := by decide +kernel
private theorem shapeUG415_136_136_64_12_14 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 297 315550100 27678793471 = (327726511, 30702248412) := by decide +kernel
private theorem shapeUG415_136_136_64_12_15 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 271 327726511 30702248412 = (336697087, 33159740463) := by decide +kernel
private theorem shapeUG415_136_136_64_12_16 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 245 336697087 33159740463 = (342580588, 34921465754) := by decide +kernel
private theorem shapeUG415_136_136_64_12_17 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 219 342580588 34921465754 = (345809437, 35971254552) := by decide +kernel
private theorem shapeUG415_136_136_64_12_18 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 193 345809437 35971254552 = (347060310, 36411531720) := by decide +kernel
private theorem shapeUG415_136_136_64_12_19 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 167 347060310 36411531720 = (347238371, 36479166533) := by decide +kernel
private theorem shapeUG415_136_136_64_12_20 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 141 347238371 36479166533 = (347238371, 36479166533) := by decide +kernel
private theorem shapeUG415_136_136_64_12_21 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 115 347238371 36479166533 = (347238371, 36479166533) := by decide +kernel
private theorem shapeUG415_136_136_64_12_22 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 89 347238371 36479166533 = (347238371, 36479166533) := by decide +kernel
private theorem shapeUG415_136_136_64_12_23 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 63 347238371 36479166533 = (347238371, 36479166533) := by decide +kernel
private theorem shapeUG415_136_136_64_12_24 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 37 347238371 36479166533 = (347238371, 36479166533) := by decide +kernel
private theorem shapeUG415_136_136_64_12_25 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 26 11 347238371 36479166533 = (347238371, 36479166533) := by decide +kernel
private theorem shapeUG415_136_136_64_12_26 : pluckerChunk 415 136 136 64 551 12 68 cML_shapeUG415_136_136_64_12 rIL_shapeUG415_136_136_64_12 4745 11 0 347238371 36479166533 = (347238371, 36479166533) := by decide +kernel
theorem shapeUG415_136_136_64_12 : pluckerUGFast 415 136 136 64 551 12 = (347238371, 36479166533) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG415_136_136_64_12 root_shapeUG415_136_136_64_12 cm_shapeUG415_136_136_64_12 rl_shapeUG415_136_136_64_12
  rw [show 136 + 551 = 26 + 661 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_0]
  rw [show 661 = 26 + 635 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_1]
  rw [show 635 = 26 + 609 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_2]
  rw [show 609 = 26 + 583 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_3]
  rw [show 583 = 26 + 557 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_4]
  rw [show 557 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_5]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_6]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_7]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_8]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_9]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_10]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_11]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_12]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_13]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_14]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_15]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_16]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_17]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_18]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_19]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_20]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_21]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_22]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_23]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_24]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, shapeUG415_136_136_64_12_25]
  exact shapeUG415_136_136_64_12_26

end Koala7000.MiddleBanks
