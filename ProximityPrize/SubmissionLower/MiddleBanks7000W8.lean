import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=106, D=144, w=45, t=44, u=21, g=0, A=127394
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 340, 360, 379, 397, 414, 430, 445, 459, 472, 484, 495, 505, 514, 522, 529, 535, 540, 544, 547]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 44 21 189 44 45 = 549 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 549 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 44 21 189 (nmin (144 + 1) 44) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 549 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 45 44 21 = (67275, 5574150, 1951190) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 45 44 21 80 65 0 = 598360 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 45 44 21 65 0 598360 = 2089490 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 45 44 21 = 2089490 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 45 44 21 189 0 23 cML_o0 rIL_o0 549 40 194 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 45 44 21 189 0 23 cML_o0 rIL_o0 549 40 154 752451 3028800 = (3102468, 35218134) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 45 44 21 189 0 23 cML_o0 rIL_o0 549 40 114 3102468 35218134 = (4732758, 110714858) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 45 44 21 189 0 23 cML_o0 rIL_o0 549 40 74 4732758 110714858 = (5486614, 174045048) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 45 44 21 189 0 23 cML_o0 rIL_o0 549 40 34 5486614 174045048 = (5574029, 184129238) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 45 44 21 189 0 23 cML_o0 rIL_o0 549 34 0 5574029 184129238 = (5574029, 184129238) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 45 44 21 189 0 = (5574029, 184129238) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 2051 2390 1 ⟨106, 144, 45, 44, 21, 0, 127394⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=115, D=156, w=50, t=50, u=23, g=1, A=17449
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 23 206 50 50 = 672 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 23 206 (nmin (156 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 672 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 156 50 50 23 = (88704, 7989688, 2858048) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 115 50 50 23 80 77 0 = 686244 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 115 50 50 23 77 0 686244 = 2978601 := by decide +kernel
private theorem hTR_o1 : triRankFastB 115 156 50 50 23 = 2978601 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 216 0 0 = (817901, 4106730) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 176 817901 4106730 = (3864241, 44502220) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 136 3864241 44502220 = (6194872, 146147979) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 96 6194872 146147979 = (7452666, 249299229) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 56 7452666 249299229 = (7742486, 282941758) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 16 7742486 282941758 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 16 0 7742736 282979374 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 156 50 50 23 206 1 = (7742736, 282979374) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 2051 2390 1 ⟨115, 156, 50, 50, 23, 1, 17449⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=125, D=170, w=55, t=55, u=25, g=2, A=9060
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 25 225 55 55 = 806 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 25 225 (nmin (170 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 806 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 170 55 55 25 = (115661, 11366615, 4096885) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 125 55 55 25 80 91 0 = 748110 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 125 55 55 25 80 11 748110 = 4163669 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 125 55 55 25 11 0 4163669 = 4197274 := by decide +kernel
private theorem hTR_o2 : triRankFastB 125 170 55 55 25 = 4197274 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 170 55 55 25 225 2 28 cML_o2 rIL_o2 806 40 240 0 0 = (895251, 5386638) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 170 55 55 25 225 2 28 cML_o2 rIL_o2 806 40 200 895251 5386638 = (4736685, 55604980) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 170 55 55 25 225 2 28 cML_o2 rIL_o2 806 40 160 4736685 55604980 = (7998325, 189206762) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 170 55 55 25 225 2 28 cML_o2 rIL_o2 806 40 120 7998325 189206762 = (9979485, 346916222) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 170 55 55 25 225 2 28 cML_o2 rIL_o2 806 40 80 9979485 346916222 = (10705116, 431191937) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 170 55 55 25 225 2 28 cML_o2 rIL_o2 806 40 40 10705116 431191937 = (10740301, 436384648) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 170 55 55 25 225 2 28 cML_o2 rIL_o2 806 40 0 10740301 436384648 = (10740301, 436384648) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 170 55 55 25 225 2 = (10740301, 436384648) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 2051 2390 1 ⟨125, 170, 55, 55, 25, 2, 9060⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=135, D=183, w=60, t=60, u=28, g=3, A=6641
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 60 60 28 243 60 60 = 957 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 60 28 243 (nmin (183 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 957 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 183 60 60 28 = (147378, 15618878, 5705634) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 135 60 60 28 80 104 0 = 844918 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 135 60 60 28 80 24 844918 = 5478615 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 135 60 60 28 24 0 5478615 = 5784765 := by decide +kernel
private theorem hTR_o3 : triRankFastB 135 183 60 60 28 = 5784765 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 40 263 0 0 = (966651, 6779757) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 40 223 966651 6779757 = (5620120, 67429425) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 40 183 5620120 67429425 = (10009132, 235265448) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 40 143 10009132 235265448 = (12892232, 456338068) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 40 103 12892232 456338068 = (14251072, 611959700) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 40 63 14251072 611959700 = (14450071, 641300595) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 40 23 14450071 641300595 = (14450071, 641300595) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 183 60 60 28 243 3 30 cML_o3 rIL_o3 957 23 0 14450071 641300595 = (14450071, 641300595) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 183 60 60 28 243 3 = (14450071, 641300595) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 60 + 243 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 2051 2390 1 ⟨135, 183, 60, 60, 28, 3, 6641⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=153, D=207, w=70, t=70, u=34, g=4, A=2145
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 34 277 70 70 = 1295 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 34 277 (nmin (207 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1295 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 207 70 70 34 = (224035, 26968375, 10134880) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 70 70 34 80 128 0 = 1053714 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 70 70 34 80 48 1053714 = 7702176 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 70 70 34 48 0 7702176 = 9929450 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 207 70 70 34 = 9929450 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 307 0 0 = (1103501, 8837505) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 267 1103501 8837505 = (7278331, 86166518) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 227 7278331 86166518 = (14577905, 316037950) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 187 14577905 316037950 = (19938462, 680620827) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 147 19938462 680620827 = (23227322, 1032709067) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 107 23227322 1032709067 = (24514941, 1218247419) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 67 24514941 1218247419 = (24620956, 1236998041) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 40 27 24620956 1236998041 = (24620956, 1236998041) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 207 70 70 34 277 4 35 cML_o4 rIL_o4 1295 27 0 24620956 1236998041 = (24620956, 1236998041) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 207 70 70 34 277 4 = (24620956, 1236998041) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 277 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 2051 2390 1 ⟨153, 207, 70, 70, 34, 4, 2145⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=172, D=234, w=73, t=73, u=36, g=5, A=1403
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 776, 811, 845, 878, 910, 941, 971, 1000, 1028, 1055, 1081, 1106, 1130, 1153, 1175, 1196, 1216, 1235, 1253, 1270, 1286, 1301, 1315, 1328, 1340, 1351, 1361, 1370, 1378, 1385, 1391, 1396, 1400, 1403, 1405]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 73 73 36 307 73 73 = 1406 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1406 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 36 307 (nmin (234 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1406 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 234 73 73 36 = (279091, 37582380, 13206558) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 172 73 73 36 80 155 0 = 888692 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 172 73 73 36 80 75 888692 = 7505606 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 172 73 73 36 75 0 7505606 = 13990078 := by decide +kernel
private theorem hTR_o5 : triRankFastB 172 234 73 73 36 = 13990078 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 340 0 0 = (1258201, 11329120) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 300 1258201 11329120 = (8566033, 108209169) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 260 8566033 108209169 = (17960197, 399802879) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 220 17960197 399802879 = (25277619, 891646520) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 180 25277619 891646520 = (30346419, 1432317780) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 140 30346419 1432317780 = (33166499, 1842111154) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 100 33166499 1842111154 = (33979679, 1989549727) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 60 33979679 1989549727 = (33996920, 1993261297) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 40 20 33996920 1993261297 = (33996920, 1993261297) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 234 73 73 36 307 5 37 cML_o5 rIL_o5 1406 20 0 33996920 1993261297 = (33996920, 1993261297) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 234 73 73 36 307 5 = (33996920, 1993261297) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 307 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 2051 2390 1 ⟨172, 234, 73, 73, 36, 5, 1403⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=194, D=262, w=87, t=87, u=42, g=6, A=953
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962]
private theorem hMF_o6 : cFastB 87 87 42 349 87 87 = 1978 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 87 87 42 349 (nmin (262 + 1) 87) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1978 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 262 87 87 42 = (434171, 65993003, 24443737) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 194 87 87 42 80 183 0 = 1275533 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 194 87 87 42 80 103 1275533 = 9908440 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 194 87 87 42 80 23 9908440 = 24096841 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 194 87 87 42 23 0 24096841 = 24505091 := by decide +kernel
private theorem hTR_o6 : triRankFastB 194 262 87 87 42 = 24505091 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 396 0 0 = (1418851, 14189474) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 356 1418851 14189474 = (9928191, 133207164) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 316 9928191 133207164 = (25171586, 502768921) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 276 25171586 502768921 = (38158627, 1211086463) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 236 38158627 1211086463 = (48034107, 2133329723) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 196 48034107 2133329723 = (54744787, 3024345783) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 156 54744787 3024345783 = (58307527, 3634206625) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 116 58307527 3634206625 = (59265197, 3832898827) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 76 59265197 3832898827 = (59282452, 3837094053) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 40 36 59282452 3837094053 = (59282452, 3837094053) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 262 87 87 42 349 6 44 cML_o6 rIL_o6 1978 36 0 59282452 3837094053 = (59282452, 3837094053) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 262 87 87 42 349 6 = (59282452, 3837094053) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 87 + 349 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 2051 2390 1 ⟨194, 262, 87, 87, 42, 6, 953⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=199, D=269, w=91, t=91, u=42, g=7, A=1158
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1289, 1330, 1370, 1409, 1447, 1484, 1520, 1555, 1589, 1622, 1654, 1685, 1715, 1744, 1772, 1799, 1825, 1850, 1874, 1897, 1919, 1940, 1960, 1979, 1997, 2014, 2030, 2045, 2059, 2072, 2084, 2095, 2105, 2114, 2122, 2129, 2135, 2140, 2144, 2147, 2149]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125]
private theorem hMF_o7 : cFastB 91 91 42 360 91 91 = 2150 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2150 = 46 := by decide +kernel
private theorem hML_o7 : buildCMid 91 91 42 360 (nmin (269 + 1) 91) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2150 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 269 91 91 42 = (482675, 75511225, 28345772) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 199 91 91 42 80 190 0 = 1383444 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 199 91 91 42 80 110 1383444 = 10542364 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 199 91 91 42 80 30 10542364 = 26936305 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 199 91 91 42 30 0 26936305 = 27815465 := by decide +kernel
private theorem hTR_o7 : triRankFastB 199 269 91 91 42 = 27815465 := by
  apply triRankFastB_of_chunk
  rw [show 269 + 1 = 80 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 190 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 411 0 0 = (1454551, 16000059) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 371 1454551 16000059 = (10198791, 147004689) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 331 10198791 147004689 = (26940704, 549884215) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 291 26940704 549884215 = (41644110, 1326829671) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 251 41644110 1326829671 = (52996145, 2363318945) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 211 52996145 2363318945 = (60908185, 3398090885) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 171 60908185 3398090885 = (65386291, 4157106329) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 131 65386291 4157106329 = (66848821, 4459133373) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 91 66848821 4459133373 = (66922961, 4477026210) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 51 66922961 4477026210 = (66922961, 4477026210) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 40 11 66922961 4477026210 = (66922961, 4477026210) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 269 91 91 42 360 7 46 cML_o7 rIL_o7 2150 11 0 66922961 4477026210 = (66922961, 4477026210) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 269 91 91 42 360 7 = (66922961, 4477026210) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 91 + 360 = 40 + 411 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 411 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 2051 2390 1 ⟨199, 269, 91, 91, 42, 7, 1158⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=175, D=238, w=76, t=76, u=35, g=8, A=27885
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492]
private theorem hMF_o8 : cFastB 76 76 35 314 76 76 = 1512 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 76 76 35 314 (nmin (238 + 1) 76) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1512 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 238 76 76 35 = (303912, 41747202, 14920038) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 175 76 76 35 80 159 0 = 968265 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 175 76 76 35 80 79 968265 = 7996373 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 175 76 76 35 79 0 7996373 = 15442091 := by decide +kernel
private theorem hTR_o8 : triRankFastB 175 238 76 76 35 = 15442091 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 350 0 0 = (1264151, 15174962) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 310 1264151 15174962 = (8702933, 135078087) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 270 8702933 135078087 = (18791097, 476273464) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 230 18791097 476273464 = (26622311, 1028019139) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 190 26622311 1028019139 = (32034951, 1623213379) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 150 32034951 1623213379 = (35029016, 2068498091) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 110 35029016 2068498091 = (35869846, 2224053886) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 70 35869846 2224053886 = (35885645, 2227524365) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 40 30 35885645 2227524365 = (35885645, 2227524365) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 238 76 76 35 314 8 38 cML_o8 rIL_o8 1512 30 0 35885645 2227524365 = (35885645, 2227524365) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 238 76 76 35 314 8 = (35885645, 2227524365) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 2051 2390 1 ⟨175, 238, 76, 76, 35, 8, 27885⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=159, D=215, w=72, t=71, u=29, g=1, A=599
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293]
private theorem hMF_o9 : cFastB 72 71 29 287 71 72 = 1319 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1319 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 71 29 287 (nmin (215 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1319 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 215 72 71 29 = (237456, 29642266, 10867592) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 72 71 29 80 136 0 = 1027083 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 72 71 29 80 56 1027083 = 7736328 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 72 71 29 56 0 7736328 = 10969586 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 215 72 71 29 = 10969586 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 319 0 0 = (1168951, 5852481) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 279 1168951 5852481 = (7754599, 67746779) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 239 7754599 67746779 = (15898752, 274523943) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 199 15898752 274523943 = (22203764, 647894614) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 159 22203764 647894614 = (26402984, 1061187234) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 119 26402984 1061187234 = (28505415, 1348238666) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 79 28505415 1348238666 = (28935425, 1421886532) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 40 39 28935425 1421886532 = (28935724, 1421949032) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 215 72 71 29 287 1 36 cML_o9 rIL_o9 1319 39 0 28935724 1421949032 = (28935724, 1421949032) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 215 72 71 29 287 1 = (28935724, 1421949032) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 287 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 2051 2390 1 ⟨159, 215, 72, 71, 29, 1, 599⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=48, D=65, w=20, t=20, u=9, g=1, A=78
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 9 85 20 20 = 120 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 9 85 (nmin (65 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 120 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 65 20 20 9 = (6720, 250790, 85780) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 48 20 20 9 66 0 0 = 96121 := by decide +kernel
private theorem hTR_h0 : triRankFastB 48 65 20 20 9 = 96121 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 40 65 0 0 = (154280, 1274818) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 40 25 154280 1274818 = (233916, 3841159) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 25 0 233916 3841159 = (233971, 3844564) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 65 20 20 9 85 1 = (233971, 3844564) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 85 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 2051 2390 2 ⟨48, 65, 20, 20, 9, 1, 78⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=115, D=156, w=50, t=50, u=22, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664]
private theorem hMF_h1 : cFastB 50 50 22 206 50 50 = 667 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 50 50 22 206 (nmin (156 + 1) 50) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 667 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 156 50 50 22 = (88044, 7929963, 2826378) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 115 50 50 22 80 77 0 = 681139 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 115 50 50 22 77 0 681139 = 2956721 := by decide +kernel
private theorem hTR_h1 : triRankFastB 115 156 50 50 22 = 2956721 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 156 50 50 22 206 15 25 cML_h1 rIL_h1 667 40 216 0 0 = (734601, 13976898) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 156 50 50 22 206 15 25 cML_h1 rIL_h1 667 40 176 734601 13976898 = (3285902, 94260593) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 156 50 50 22 206 15 25 cML_h1 rIL_h1 667 40 136 3285902 94260593 = (4936282, 207137093) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 156 50 50 22 206 15 25 cML_h1 rIL_h1 667 40 96 4936282 207137093 = (5527602, 269474755) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 156 50 50 22 206 15 25 cML_h1 rIL_h1 667 40 56 5527602 269474755 = (5541693, 271424616) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 156 50 50 22 206 15 25 cML_h1 rIL_h1 667 40 16 5541693 271424616 = (5541693, 271424616) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 156 50 50 22 206 15 25 cML_h1 rIL_h1 667 16 0 5541693 271424616 = (5541693, 271424616) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 156 50 50 22 206 15 = (5541693, 271424616) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 2051 2390 2 ⟨115, 156, 50, 50, 22, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
