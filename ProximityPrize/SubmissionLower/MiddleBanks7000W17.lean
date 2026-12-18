import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win17.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=68687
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
private theorem row_o0_ok : rowCheck win17.lo win17.hi 1 (win17.ones 0) = true := by
  change rowCheck 3111 3210 1 ⟨106, 144, 46, 46, 21, 0, 68687⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win17.o1: S=120, D=163, w=52, t=52, u=24, g=1, A=48799
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 215 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 215 (nmin (163 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 52 52 24 = (100050, 9410500, 3354650) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 52 52 24 80 84 0 = 701216 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 52 52 24 80 4 701216 = 3498636 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 52 52 24 4 0 3498636 = 3500991 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 52 52 24 = 3500991 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 227 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 187 859551 4313853 = (4275144, 47332208) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 147 4275144 47332208 = (7028533, 161712989) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 107 7028533 161712989 = (8627033, 289811489) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 67 8627033 289811489 = (9122039, 347104350) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 27 9122039 347104350 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 27 0 9131208 348455880 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 52 52 24 215 1 = (9131208, 348455880) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win17.lo win17.hi 1 (win17.ones 1) = true := by
  change rowCheck 3111 3210 1 ⟨120, 163, 52, 52, 24, 1, 48799⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win17.o2: S=135, D=182, w=59, t=59, u=28, g=2, A=26197
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 241 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 241 (nmin (182 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 182 59 59 28 = (142448, 14991840, 5429206) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 59 59 28 80 103 0 = 839643 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 59 59 28 80 23 839643 = 5371623 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 59 59 28 23 0 5371623 = 5644173 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 182 59 59 28 = 5644173 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 40 260 0 0 = (966651, 5813106) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 40 220 966651 5813106 = (5547245, 60977415) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 40 180 5547245 60977415 = (9833091, 219259877) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 40 140 9833091 219259877 = (12660811, 432181797) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 40 100 12660811 432181797 = (14009855, 584847137) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 40 60 14009855 584847137 = (14216456, 615026217) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 40 20 14216456 615026217 = (14216456, 615026217) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 182 59 59 28 241 2 30 cML_o2 rIL_o2 928 20 0 14216456 615026217 = (14216456, 615026217) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 182 59 59 28 241 2 = (14216456, 615026217) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 241 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win17.lo win17.hi 1 (win17.ones 2) = true := by
  change rowCheck 3111 3210 1 ⟨135, 182, 59, 59, 28, 2, 26197⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win17.o3: S=150, D=203, w=65, t=65, u=30, g=3, A=7165
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 30 268 65 65 = 1116 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 30 268 (nmin (203 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1116 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 65 65 30 = (191394, 22431786, 8030860) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 150 65 65 30 80 124 0 = 875242 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 150 65 65 30 80 44 875242 = 6670630 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 150 65 65 30 44 0 6670630 = 8394975 := by decide +kernel
private theorem hTR_o3 : triRankFastB 150 203 65 65 30 = 8394975 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 293 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 253 1085651 7609537 = (6816171, 77040163) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 213 6816171 77040163 = (12929794, 283572432) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 173 12929794 283572432 = (17328553, 597598678) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 133 17328553 597598678 = (19941713, 885871238) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 93 19941713 885871238 = (20855458, 1020003757) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 53 20855458 1020003757 = (20899183, 1027837550) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 13 20899183 1027837550 = (20899183, 1027837550) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 13 0 20899183 1027837550 = (20899183, 1027837550) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 65 65 30 268 3 = (20899183, 1027837550) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win17.lo win17.hi 1 (win17.ones 3) = true := by
  change rowCheck 3111 3210 1 ⟨150, 203, 65, 65, 30, 3, 7165⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win17.o4: S=173, D=235, w=74, t=74, u=34, g=4, A=2711
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem hMF_o4 : cFastB 74 74 34 309 74 74 = 1435 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 74 34 309 (nmin (235 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1435 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 235 74 74 34 = (285565, 38663205, 13652380) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 173 74 74 34 80 156 0 = 922287 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 173 74 74 34 80 76 922287 = 7682440 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 173 74 74 34 76 0 7682440 = 14403980 := by decide +kernel
private theorem hTR_o4 : triRankFastB 173 235 74 74 34 = 14403980 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 343 0 0 = (1270101, 10165797) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 303 1270101 10165797 = (8683231, 100547496) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 263 8683231 100547496 = (18436456, 380883709) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 223 18436456 380883709 = (26122494, 872285456) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 183 26122494 872285456 = (31515314, 1429710536) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 143 31515314 1429710536 = (34612529, 1869882385) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 103 34612529 1869882385 = (35610069, 2047943620) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 63 35610069 2047943620 = (35648322, 2056049068) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 23 35648322 2056049068 = (35648322, 2056049068) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 23 0 35648322 2056049068 = (35648322, 2056049068) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 235 74 74 34 309 4 = (35648322, 2056049068) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 309 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win17.lo win17.hi 1 (win17.ones 4) = true := by
  change rowCheck 3111 3210 1 ⟨173, 235, 74, 74, 34, 4, 2711⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win17.o5: S=187, D=255, w=82, t=82, u=38, g=5, A=2375
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752, 1754]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 82 82 38 337 82 82 = 1755 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1755 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 82 82 38 337 (nmin (255 + 1) 82) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1755 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 255 82 82 38 = (377325, 55584945, 19996990) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 187 82 82 38 80 176 0 = 1034142 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 187 82 82 38 80 96 1034142 = 8634210 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 187 82 82 38 80 16 8634210 = 20236428 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 187 82 82 38 16 0 20236428 = 20379840 := by decide +kernel
private theorem hTR_o5 : triRankFastB 187 255 82 82 38 = 20379840 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 379 0 0 = (1383151, 12450289) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 339 1383151 12450289 = (9656941, 119950524) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 299 9656941 119950524 = (22947434, 456484795) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 259 22947434 456484795 = (33930986, 1089193858) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 219 33930986 1089193858 = (42129606, 1883078698) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 179 42129606 1883078698 = (47520226, 2616813138) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 139 47520226 2616813138 = (50138521, 3072737840) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 99 50138521 3072737840 = (50657371, 3181321950) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 59 50657371 3181321950 = (50657754, 3181417116) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 19 50657754 3181417116 = (50657754, 3181417116) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 19 0 50657754 3181417116 = (50657754, 3181417116) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 255 82 82 38 337 5 = (50657754, 3181417116) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 82 + 337 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win17.lo win17.hi 1 (win17.ones 5) = true := by
  change rowCheck 3111 3210 1 ⟨187, 255, 82, 82, 38, 5, 2375⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win17.o6: S=186, D=253, w=79, t=79, u=36, g=6, A=26730
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 998, 1033, 1067, 1100, 1132, 1163, 1193, 1222, 1250, 1277, 1303, 1328, 1352, 1375, 1397, 1418, 1438, 1457, 1475, 1492, 1508, 1523, 1537, 1550, 1562, 1573, 1583, 1592, 1600, 1607, 1613, 1618, 1622, 1625, 1627]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618]
private theorem hMF_o6 : cFastB 79 79 36 332 79 79 = 1628 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1628 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 79 36 332 (nmin (253 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1628 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 253 79 79 36 = (349206, 50847324, 17821716) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 186 79 79 36 80 174 0 = 943015 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 186 79 79 36 80 94 943015 = 8075471 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 186 79 79 36 80 14 8075471 = 18825763 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 186 79 79 36 14 0 18825763 = 18924463 := by decide +kernel
private theorem hTR_o6 : triRankFastB 186 253 79 79 36 = 18924463 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 371 0 0 = (1365301, 13655423) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 331 1365301 13655423 = (9514975, 127804998) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 291 9514975 127804998 = (21604201, 474223753) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 251 21604201 474223753 = (31400062, 1092353855) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 211 31400062 1092353855 = (38598302, 1830821535) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 171 38598302 1830821535 = (43191742, 2482226815) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 131 43191742 2482226815 = (45234027, 2848921011) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 91 45234027 2848921011 = (45524373, 2910980923) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 51 45524373 2910980923 = (45524373, 2910980923) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 40 11 45524373 2910980923 = (45524373, 2910980923) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 253 79 79 36 332 6 40 cML_o6 rIL_o6 1628 11 0 45524373 2910980923 = (45524373, 2910980923) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 253 79 79 36 332 6 = (45524373, 2910980923) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 332 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win17.lo win17.hi 1 (win17.ones 6) = true := by
  change rowCheck 3111 3210 1 ⟨186, 253, 79, 79, 36, 6, 26730⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win17.o7: S=197, D=268, w=84, t=84, u=38, g=7, A=33598
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1130, 1167, 1203, 1238, 1272, 1305, 1337, 1368, 1398, 1427, 1455, 1482, 1508, 1533, 1557, 1580, 1602, 1623, 1643, 1662, 1680, 1697, 1713, 1728, 1742, 1755, 1767, 1778, 1788, 1797, 1805, 1812, 1818, 1823, 1827, 1830, 1832]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808]
private theorem hMF_o7 : cFastB 84 84 38 352 84 84 = 1833 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1833 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 84 84 38 352 (nmin (268 + 1) 84) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1833 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 268 84 84 38 = (416091, 64209379, 22569339) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 197 84 84 38 80 189 0 = 999171 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 197 84 84 38 80 109 999171 = 8588037 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 197 84 84 38 80 29 8588037 = 23064585 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 197 84 84 38 29 0 23064585 = 23855705 := by decide +kernel
private theorem hTR_o7 : triRankFastB 197 268 84 84 38 = 23855705 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 80 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 189 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 396 0 0 = (1448601, 15934770) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 356 1448601 15934770 = (10153002, 146359392) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 316 10153002 146359392 = (24730325, 542631225) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 276 24730325 542631225 = (36915987, 1273546616) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 236 36915987 1273546616 = (46190047, 2194728576) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 196 46190047 2194728576 = (52531307, 3074777736) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 156 52531307 3074777736 = (55947197, 3680547888) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 116 55947197 3680547888 = (56879937, 3879890609) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 76 56879937 3879890609 = (56897444, 3884251383) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 40 36 56897444 3884251383 = (56897444, 3884251383) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 268 84 84 38 352 7 42 cML_o7 rIL_o7 1833 36 0 56897444 3884251383 = (56897444, 3884251383) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 268 84 84 38 352 7 = (56897444, 3884251383) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 84 + 352 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win17.lo win17.hi 1 (win17.ones 7) = true := by
  change rowCheck 3111 3210 1 ⟨197, 268, 84, 84, 38, 7, 33598⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win17.o8: S=206, D=279, w=91, t=91, u=40, g=8, A=56436
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1312, 1352, 1391, 1429, 1466, 1502, 1537, 1571, 1604, 1636, 1667, 1697, 1726, 1754, 1781, 1807, 1832, 1856, 1879, 1901, 1922, 1942, 1961, 1979, 1996, 2012, 2027, 2041, 2054, 2066, 2077, 2087, 2096, 2104, 2111, 2117, 2122, 2126, 2129, 2131]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101]
private theorem hMF_o8 : cFastB 91 91 40 370 91 91 = 2132 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2132 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 91 91 40 370 (nmin (279 + 1) 91) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2132 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 279 91 91 40 = (499954, 80728180, 29276214) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 206 91 91 40 80 200 0 = 1230531 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 206 91 91 40 80 120 1230531 = 9892863 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 206 91 91 40 80 40 9892863 = 27908858 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 206 91 91 40 40 0 27908858 = 29937948 := by decide +kernel
private theorem hTR_o8 : triRankFastB 206 279 91 91 40 = 29937948 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 421 0 0 = (1508101, 18095761) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 381 1508101 18095761 = (10604691, 163413381) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 341 10604691 163413381 = (27935855, 604829554) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 301 27935855 604829554 = (43180080, 1444914386) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 261 43180080 1444914386 = (55084320, 2562143866) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 221 55084320 2562143866 = (63577360, 3695338146) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 181 63577360 3695338146 = (68659610, 4571681050) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 141 68659610 4571681050 = (70578210, 4974474158) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 101 70578210 4974474158 = (70749794, 5016451642) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 61 70749794 5016451642 = (70749794, 5016451642) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 40 21 70749794 5016451642 = (70749794, 5016451642) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 279 91 91 40 370 8 46 cML_o8 rIL_o8 2132 21 0 70749794 5016451642 = (70749794, 5016451642) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 279 91 91 40 370 8 = (70749794, 5016451642) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 91 + 370 = 40 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 421 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win17.lo win17.hi 1 (win17.ones 8) = true := by
  change rowCheck 3111 3210 1 ⟨206, 279, 91, 91, 40, 8, 56436⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win17.o9: S=155, D=211, w=68, t=68, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187]
private theorem hMF_o9 : cFastB 68 68 32 279 68 68 = 1221 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 68 68 32 279 (nmin (211 + 1) 68) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1221 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 211 68 68 32 = (217338, 26498956, 9551850) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 155 68 68 32 80 132 0 = 894617 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 155 68 68 32 80 52 894617 = 7080711 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 155 68 68 32 52 0 7080711 = 9759173 := by decide +kernel
private theorem hTR_o9 : triRankFastB 155 211 68 68 32 = 9759173 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 307 0 0 = (1145151, 5734125) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 267 1145151 5734125 = (7460901, 66190570) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 227 7460901 66190570 = (14796884, 266507013) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 187 14796884 266507013 = (20352109, 615462549) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 147 20352109 615462549 = (23954609, 982930969) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 107 23954609 982930969 = (25626729, 1216486656) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 67 25626729 1216486656 = (25882392, 1260729657) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 40 27 25882392 1260729657 = (25882392, 1260729657) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 211 68 68 32 279 1 34 cML_o9 rIL_o9 1221 27 0 25882392 1260729657 = (25882392, 1260729657) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 211 68 68 32 279 1 = (25882392, 1260729657) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 68 + 279 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win17.lo win17.hi 1 (win17.ones 9) = true := by
  change rowCheck 3111 3210 1 ⟨155, 211, 68, 68, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win17.h0: S=37, D=50, w=15, t=15, u=7, g=1, A=69
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 65 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 65 (nmin (50 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 50 15 15 7 = (3132, 89616, 29940) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 37 15 15 7 51 0 0 = 34955 := by decide +kernel
private theorem hTR_h0 : triRankFastB 37 50 15 15 7 = 34955 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 40 0 0 = (70104, 691882) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 0 70104 691882 = (82199, 1077897) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 50 15 15 7 65 1 = (82199, 1077897) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win17.lo win17.hi 2 (win17.h0) = true := by
  change rowCheck 3111 3210 2 ⟨37, 50, 15, 15, 7, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win17.h1: S=103, D=140, w=44, t=44, u=20, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522, 524]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 44 44 20 184 44 44 = 525 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 525 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 20 184 (nmin (140 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 525 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 140 44 44 20 = (62475, 5037200, 1769390) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 103 44 44 20 80 61 0 = 589438 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 103 44 44 20 61 0 589438 = 1882164 := by decide +kernel
private theorem hTR_h1 : triRankFastB 103 140 44 44 20 = 1882164 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 140 44 44 20 184 12 22 cML_h1 rIL_h1 525 40 188 0 0 = (657251, 10537588) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 140 44 44 20 184 12 22 cML_h1 rIL_h1 525 40 148 657251 10537588 = (2452065, 67271343) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 140 44 44 20 184 12 22 cML_h1 rIL_h1 525 40 108 2452065 67271343 = (3435525, 135813823) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 140 44 44 20 184 12 22 cML_h1 rIL_h1 525 40 68 3435525 135813823 = (3638511, 156824148) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 140 44 44 20 184 12 22 cML_h1 rIL_h1 525 40 28 3638511 156824148 = (3638511, 156824148) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 140 44 44 20 184 12 22 cML_h1 rIL_h1 525 28 0 3638511 156824148 = (3638511, 156824148) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 140 44 44 20 184 12 = (3638511, 156824148) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 184 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win17.lo win17.hi 2 (win17.h1) = true := by
  change rowCheck 3111 3210 2 ⟨103, 140, 44, 44, 20, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win17_ok : windowCheck win17 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
