import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win12.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=60813
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem hMF_o0 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 572 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 46 46 21 80 65 0 = 629327 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 46 46 21 65 0 629327 = 2158447 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 196 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 156 752451 3028800 = (3187690, 35340502) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 116 3187690 35340502 = (4900789, 112700228) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 76 4900789 112700228 = (5700985, 179031578) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 36 5700985 179031578 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 36 0 5799005 190250111 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 46 46 21 190 0 = (5799005, 190250111) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win12.lo win12.hi 1 (win12.ones 0) = true := by
  change rowCheck 2841 2880 1 ⟨106, 144, 46, 46, 21, 0, 60813⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win12.o1: S=119, D=162, w=51, t=51, u=24, g=1, A=46548
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 51 51 24 213 51 51 = 700 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 24 213 (nmin (162 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 700 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 51 51 24 = (96250, 8982400, 3169800) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 51 51 24 80 83 0 = 669540 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 51 51 24 80 3 669540 = 3336720 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 51 51 24 3 0 3336720 = 3337895 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 51 51 24 = 3337895 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 51 51 24 213 1 26 cML_o1 rIL_o1 700 40 224 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 51 51 24 213 1 26 cML_o1 rIL_o1 700 40 184 853601 4284264 = (4156011, 46869592) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 51 51 24 213 1 26 cML_o1 rIL_o1 700 40 144 4156011 46869592 = (6770475, 158167572) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 51 51 24 213 1 26 cML_o1 rIL_o1 700 40 104 6770475 158167572 = (8268475, 279777572) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 51 51 24 213 1 26 cML_o1 rIL_o1 700 40 64 8268475 279777572 = (8708814, 331073914) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 51 51 24 213 1 26 cML_o1 rIL_o1 700 40 24 8708814 331073914 = (8714400, 331902816) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 51 51 24 213 1 26 cML_o1 rIL_o1 700 24 0 8714400 331902816 = (8714400, 331902816) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 51 51 24 213 1 = (8714400, 331902816) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win12.lo win12.hi 1 (win12.ones 1) = true := by
  change rowCheck 2841 2880 1 ⟨119, 162, 51, 51, 24, 1, 46548⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win12.o2: S=131, D=178, w=56, t=56, u=27, g=2, A=128369
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 27 234 56 56 = 840 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 27 234 (nmin (178 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 840 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 178 56 56 27 = (126840, 13005650, 4594366) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 131 56 56 27 80 99 0 = 731491 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 131 56 56 27 80 19 731491 = 4695420 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 131 56 56 27 19 0 4695420 = 4851695 := by decide +kernel
private theorem hTR_o2 : triRankFastB 131 178 56 56 27 = 4851695 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 40 250 0 0 = (942851, 5670950) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 40 210 942851 5670950 = (5133448, 59073240) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 40 170 5133448 59073240 = (8824845, 206305931) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 40 130 8824845 206305931 = (11184605, 391792651) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 40 90 11184605 391792651 = (12212246, 511007615) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 40 50 12212246 511007615 = (12318801, 526767651) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 40 10 12318801 526767651 = (12318801, 526767651) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 178 56 56 27 234 2 28 cML_o2 rIL_o2 840 10 0 12318801 526767651 = (12318801, 526767651) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 178 56 56 27 234 2 = (12318801, 526767651) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win12.lo win12.hi 1 (win12.ones 2) = true := by
  change rowCheck 2841 2880 1 ⟨131, 178, 56, 56, 27, 2, 128369⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win12.o3: S=143, D=195, w=62, t=62, u=29, g=3, A=11398
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 29 257 62 62 = 1020 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 29 257 (nmin (195 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1020 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 195 62 62 29 = (168300, 18930605, 6741385) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 143 62 62 29 80 116 0 = 795399 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 143 62 62 29 80 36 795399 = 5997857 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 143 62 62 29 36 0 5997857 = 6976209 := by decide +kernel
private theorem hTR_o3 : triRankFastB 143 195 62 62 29 = 6976209 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 279 0 0 = (1038051, 7277625) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 239 1038051 7277625 = (6258126, 73148146) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 199 6258126 73148146 = (11466430, 262799240) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 159 11466430 262799240 = (15082190, 532737160) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 119 15082190 532737160 = (17066191, 757408655) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 79 17066191 757408655 = (17586301, 834604356) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 39 17586301 834604356 = (17590641, 835395094) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 39 0 17590641 835395094 = (17590641, 835395094) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 195 62 62 29 257 3 = (17590641, 835395094) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win12.lo win12.hi 1 (win12.ones 3) = true := by
  change rowCheck 2841 2880 1 ⟨143, 195, 62, 62, 29, 3, 11398⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win12.o4: S=164, D=222, w=71, t=70, u=35, g=4, A=2771
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 737, 771, 804, 836, 867, 897, 926, 954, 981, 1007, 1032, 1056, 1079, 1101, 1122, 1142, 1161, 1179, 1196, 1212, 1227, 1241, 1254, 1266, 1277, 1287, 1296, 1304, 1311, 1317, 1322, 1326, 1329]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 70 35 293 70 71 = 1331 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1331 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 70 35 293 (nmin (222 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1331 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 71 70 35 = (249598, 31985248, 11473490) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 164 71 70 35 80 143 0 = 947722 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 164 71 70 35 80 63 947722 = 7581806 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 164 71 70 35 63 0 7581806 = 11963120 := by decide +kernel
private theorem hTR_o4 : triRankFastB 164 222 71 70 35 = 11963120 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 324 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 284 1192751 9549090 = (7984761, 93845919) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 244 7984761 93845919 = (16303556, 349866261) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 204 16303556 349866261 = (22645772, 775347011) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 164 22645772 775347011 = (26858952, 1223648791) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 124 26858952 1223648791 = (28953297, 1526261743) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 84 28953297 1526261743 = (29364907, 1599918687) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 44 29364907 1599918687 = (29365030, 1599945435) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 4 29365030 1599945435 = (29365030, 1599945435) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 4 0 29365030 1599945435 = (29365030, 1599945435) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 71 70 35 293 4 = (29365030, 1599945435) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win12.lo win12.hi 1 (win12.ones 4) = true := by
  change rowCheck 2841 2880 1 ⟨164, 222, 71, 70, 35, 4, 2771⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win12.o5: S=163, D=221, w=72, t=72, u=35, g=5, A=27652
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 773, 807, 840, 872, 903, 933, 962, 990, 1017, 1043, 1068, 1092, 1115, 1137, 1158, 1178, 1197, 1215, 1232, 1248, 1263, 1277, 1290, 1302, 1313, 1323, 1332, 1340, 1347, 1353, 1358, 1362, 1365, 1367]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 72 72 35 293 72 72 = 1368 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1368 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 35 293 (nmin (221 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1368 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 221 72 72 35 = (254448, 32540502, 11855616) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 163 72 72 35 80 142 0 = 990464 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 163 72 72 35 80 62 990464 = 7803727 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 163 72 72 35 62 0 7803727 = 12054054 := by decide +kernel
private theorem hTR_o5 : triRankFastB 163 221 72 72 35 = 12054054 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 325 0 0 = (1180851, 10635063) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 285 1180851 10635063 = (7945535, 100965675) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 245 7945535 100965675 = (16357270, 368290823) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 205 16357270 368290823 = (22730183, 803116256) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 165 22730183 803116256 = (26914823, 1253093896) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 125 26914823 1253093896 = (28926554, 1545833904) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 85 28926554 1545833904 = (29278644, 1609111265) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 45 29278644 1609111265 = (29278644, 1609111265) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 40 5 29278644 1609111265 = (29278644, 1609111265) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 221 72 72 35 293 5 36 cML_o5 rIL_o5 1368 5 0 29278644 1609111265 = (29278644, 1609111265) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 221 72 72 35 293 5 = (29278644, 1609111265) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 293 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win12.lo win12.hi 1 (win12.ones 5) = true := by
  change rowCheck 2841 2880 1 ⟨163, 221, 72, 72, 35, 5, 27652⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win12.o6: S=207, D=279, w=94, t=94, u=44, g=6, A=1473
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289]
private theorem hMF_o6 : cFastB 94 94 44 373 94 94 = 2295 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o6 : buildCMid 94 94 44 373 (nmin (279 + 1) 94) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2295 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 279 94 94 44 = (534735, 86719635, 32475435) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 207 94 94 44 80 200 0 = 1450665 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 207 94 94 44 80 120 1450665 = 10982318 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 207 94 94 44 80 40 10982318 = 30158324 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 207 94 94 44 40 0 30158324 = 32198894 := by decide +kernel
private theorem hTR_o6 : triRankFastB 207 279 94 94 44 = 32198894 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 427 0 0 = (1520001, 15198237) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 387 1520001 15198237 = (10694891, 143403577) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 347 10694891 143403577 = (29207421, 548055360) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 307 29207421 548055360 = (46133669, 1361352398) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 267 46133669 1361352398 = (59556863, 2510758215) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 227 59556863 2510758215 = (69308803, 3731532015) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 187 69308803 3731532015 = (75388893, 4730033065) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 147 75388893 4730033065 = (77989733, 5255099130) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 107 77989733 5255099130 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 67 78363995 5343795368 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 27 78363995 5343795368 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 27 0 78363995 5343795368 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 279 94 94 44 373 6 = (78363995, 5343795368) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 94 + 373 = 40 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 427 = 40 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 387 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win12.lo win12.hi 1 (win12.ones 6) = true := by
  change rowCheck 2841 2880 1 ⟨207, 279, 94, 94, 44, 6, 1473⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win12.o7: S=214, D=289, w=95, t=95, u=44, g=7, A=1670
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337, 2339]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 95 95 44 384 95 95 = 2340 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2340 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 44 384 (nmin (289 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2340 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 289 95 95 44 = (567450, 95012580, 34834860) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 214 95 95 44 80 210 0 = 1353024 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 214 95 95 44 80 130 1353024 = 10641889 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 214 95 95 44 80 50 10641889 = 31467719 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 214 95 95 44 50 0 31467719 = 35379134 := by decide +kernel
private theorem hTR_o7 : triRankFastB 214 289 95 95 44 = 35379134 := by
  apply triRankFastB_of_chunk
  rw [show 289 + 1 = 80 + 210 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 210 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 439 0 0 = (1573551, 17305839) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 399 1573551 17305839 = (11100791, 159902469) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 359 11100791 159902469 = (30624374, 604364057) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 319 30624374 604364057 = (48669453, 1491980399) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 279 48669453 1491980399 = (63135574, 2749070454) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 239 63135574 2749070454 = (73858334, 4105738134) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 199 73858334 4105738134 = (80837094, 5262546614) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 159 80837094 5262546614 = (84166215, 5941096386) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 119 84166215 5941096386 = (84847265, 6104455742) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 79 84847265 6104455742 = (84848579, 6104823123) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 39 84848579 6104823123 = (84848579, 6104823123) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 39 0 84848579 6104823123 = (84848579, 6104823123) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 289 95 95 44 384 7 = (84848579, 6104823123) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 384 = 40 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 439 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win12.lo win12.hi 1 (win12.ones 7) = true := by
  change rowCheck 2841 2880 1 ⟨214, 289, 95, 95, 44, 7, 1670⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win12.o8: S=196, D=266, w=85, t=85, u=38, g=8, A=22928
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1169, 1206, 1242, 1277, 1311, 1344, 1376, 1407, 1437, 1466, 1494, 1521, 1547, 1572, 1596, 1619, 1641, 1662, 1682, 1701, 1719, 1736, 1752, 1767, 1781, 1794, 1806, 1817, 1827, 1836, 1844, 1851, 1857, 1862, 1866, 1869, 1871]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828]
private theorem hMF_o8 : cFastB 85 85 38 351 85 85 = 1872 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1872 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 85 85 38 351 (nmin (266 + 1) 85) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1872 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 266 85 85 38 = (420264, 64527528, 23031788) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 196 85 85 38 80 187 0 = 1080491 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 196 85 85 38 80 107 1080491 = 8970711 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 196 85 85 38 80 27 8970711 = 23324556 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 196 85 85 38 27 0 23324556 = 23969487 := by decide +kernel
private theorem hTR_o8 : triRankFastB 196 266 85 85 38 = 23969487 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 80 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 187 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 396 0 0 = (1430751, 17169654) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 356 1430751 17169654 = (10017708, 154443065) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 316 10017708 154443065 = (24621010, 564457408) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 276 24621010 564457408 = (36801838, 1307777284) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 236 36801838 1307777284 = (46007518, 2231966884) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 196 46007518 2231966884 = (52217998, 3100380484) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 156 52217998 3100380484 = (55446554, 3676045992) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 116 55446554 3676045992 = (56235824, 3845354116) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 76 56235824 3845354116 = (56242954, 3847144366) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 40 36 56242954 3847144366 = (56242954, 3847144366) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 266 85 85 38 351 8 43 cML_o8 rIL_o8 1872 36 0 56242954 3847144366 = (56242954, 3847144366) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 266 85 85 38 351 8 = (56242954, 3847144366) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 85 + 351 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win12.lo win12.hi 1 (win12.ones 8) = true := by
  change rowCheck 2841 2880 1 ⟨196, 266, 85, 85, 38, 8, 22928⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win12.o9: S=148, D=201, w=65, t=65, u=29, g=1, A=789
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086]
private theorem hMF_o9 : cFastB 65 65 29 266 65 65 = 1110 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 29 266 (nmin (201 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1110 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 201 65 65 29 = (188145, 21861080, 7871215) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 148 65 65 29 80 122 0 = 870351 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 148 65 65 29 80 42 870351 = 6581500 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 148 65 65 29 42 0 6581500 = 8090630 := by decide +kernel
private theorem hTR_o9 : triRankFastB 148 201 65 65 29 = 8090630 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 291 0 0 = (1085651, 5438235) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 251 1085651 5438235 = (6806096, 62340664) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 211 6806096 62340664 = (12984013, 245877255) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 171 12984013 245877255 = (17495114, 545054721) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 131 17495114 545054721 = (20230314, 833047221) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 91 20230314 833047221 = (21258124, 979015665) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 51 21258124 979015665 = (21325754, 990801168) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 11 21325754 990801168 = (21325754, 990801168) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 11 0 21325754 990801168 = (21325754, 990801168) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 201 65 65 29 266 1 = (21325754, 990801168) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 266 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win12.lo win12.hi 1 (win12.ones 9) = true := by
  change rowCheck 2841 2880 1 ⟨148, 201, 65, 65, 29, 1, 789⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win12.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win12.lo win12.hi 2 (win12.h0) = true := by
  change rowCheck 2841 2880 2 ⟨39, 53, 16, 16, 7, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win12.h1: S=102, D=139, w=45, t=45, u=21, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 340, 360, 379, 397, 414, 430, 445, 459, 472, 484, 495, 505, 514, 522, 529, 535, 540, 544, 547, 549]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 45 45 21 184 45 45 = 550 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 550 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 21 184 (nmin (139 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 550 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 139 45 45 21 = (64625, 5193100, 1873795) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 45 45 21 80 60 0 = 622810 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 45 45 21 60 0 622810 = 1911464 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 139 45 45 21 = 1911464 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 189 0 0 = (651301, 10442549) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 149 651301 10442549 = (2508010, 67738759) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 109 2508010 67738759 = (3527970, 137749739) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 69 3527970 137749739 = (3734707, 158925477) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 29 3734707 158925477 = (3734707, 158925477) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 29 0 3734707 158925477 = (3734707, 158925477) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 139 45 45 21 184 12 = (3734707, 158925477) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 184 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win12.lo win12.hi 2 (win12.h1) = true := by
  change rowCheck 2841 2880 2 ⟨102, 139, 45, 45, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win12_ok : windowCheck win12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
