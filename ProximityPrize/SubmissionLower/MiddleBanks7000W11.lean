import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win11.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=59873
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
private theorem row_o0_ok : rowCheck win11.lo win11.hi 1 (win11.ones 0) = true := by
  change rowCheck 2761 2840 1 ⟨106, 144, 46, 46, 21, 0, 59873⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win11.o1: S=119, D=162, w=51, t=51, u=23, g=1, A=98879
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 213 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 213 (nmin (162 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 51 51 23 = (95700, 8930840, 3142580) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 51 51 23 80 83 0 = 665666 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 51 51 23 80 3 665666 = 3317836 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 51 51 23 3 0 3317836 = 3319011 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 51 51 23 = 3319011 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 224 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 184 853601 4284264 = (4139355, 46840838) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 144 4139355 46840838 = (6736118, 157660258) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 104 6736118 157660258 = (8222798, 278512098) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 64 8222798 278512098 = (8658217, 329282331) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 24 8658217 329282331 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 24 0 8663572 330077822 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 51 51 23 213 1 = (8663572, 330077822) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win11.lo win11.hi 1 (win11.ones 1) = true := by
  change rowCheck 2761 2840 1 ⟨119, 162, 51, 51, 23, 1, 98879⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win11.o2: S=132, D=179, w=56, t=56, u=26, g=2, A=63178
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 26 235 56 56 = 837 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 26 235 (nmin (179 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 837 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 56 56 26 = (127224, 13108815, 4600494) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 56 56 26 80 100 0 = 728769 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 56 56 26 80 20 728769 = 4740201 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 56 56 26 20 0 4740201 = 4921536 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 56 56 26 = 4921536 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 40 251 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 40 211 948801 5706489 = (5158058, 59481426) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 40 171 5158058 59481426 = (8867463, 207744934) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 40 131 8867463 207744934 = (11249963, 395270754) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 40 91 11249963 395270754 = (12303438, 517687040) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 40 51 12303438 517687040 = (12419318, 534862259) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 40 11 12419318 534862259 = (12419318, 534862259) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 56 56 26 235 2 28 cML_o2 rIL_o2 837 11 0 12419318 534862259 = (12419318, 534862259) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 56 56 26 235 2 = (12419318, 534862259) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 235 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win11.lo win11.hi 1 (win11.ones 2) = true := by
  change rowCheck 2761 2840 1 ⟨132, 179, 56, 56, 26, 2, 63178⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win11.o3: S=142, D=193, w=62, t=62, u=29, g=3, A=11793
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 29 255 62 62 = 1020 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 29 255 (nmin (193 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1020 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 193 62 62 29 = (166260, 18533825, 6657555) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 142 62 62 29 80 114 0 = 826443 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 142 62 62 29 80 34 826443 = 6026905 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 142 62 62 29 34 0 6026905 = 6861875 := by decide +kernel
private theorem hTR_o3 : triRankFastB 142 193 62 62 29 = 6861875 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 40 277 0 0 = (1026151, 7194647) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 40 237 1026151 7194647 = (6178756, 72219168) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 40 197 6178756 72219168 = (11305460, 258822870) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 40 157 11305460 258822870 = (14839620, 522528310) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 40 117 14839620 522528310 = (16742335, 737746009) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 40 77 16742335 737746009 = (17207985, 806662012) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 40 37 17207985 806662012 = (17210123, 807052166) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 193 62 62 29 255 3 31 cML_o3 rIL_o3 1020 37 0 17210123 807052166 = (17210123, 807052166) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 193 62 62 29 255 3 = (17210123, 807052166) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win11.lo win11.hi 1 (win11.ones 3) = true := by
  change rowCheck 2761 2840 1 ⟨142, 193, 62, 62, 29, 3, 11793⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win11.o4: S=159, D=216, w=70, t=70, u=34, g=4, A=3227
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 34 286 70 70 = 1295 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 34 286 (nmin (216 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1295 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 216 70 70 34 = (235690, 29439235, 10676680) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 159 70 70 34 80 137 0 = 943033 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 159 70 70 34 80 57 943033 = 7455665 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 159 70 70 34 57 0 7455665 = 10874185 := by decide +kernel
private theorem hTR_o4 : triRankFastB 159 216 70 70 34 = 10874185 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 316 0 0 = (1157051, 9264456) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 276 1157051 9264456 = (7668931, 90752819) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 236 7668931 90752819 = (15434705, 335580685) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 196 15434705 335580685 = (21261462, 732571149) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 156 21261462 732571149 = (25016522, 1135712249) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 116 25016522 1135712249 = (26725348, 1383575616) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 76 26725348 1383575616 = (26969497, 1427159983) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 40 36 26969497 1427159983 = (26969497, 1427159983) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 216 70 70 34 286 4 35 cML_o4 rIL_o4 1295 36 0 26969497 1427159983 = (26969497, 1427159983) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 216 70 70 34 286 4 = (26969497, 1427159983) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 286 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win11.lo win11.hi 1 (win11.ones 4) = true := by
  change rowCheck 2761 2840 1 ⟨159, 216, 70, 70, 34, 4, 3227⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win11.o5: S=162, D=220, w=71, t=71, u=32, g=5, A=71054
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287]
private theorem hMF_o5 : cFastB 71 71 32 291 71 71 = 1320 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 32 291 (nmin (220 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1320 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 220 71 71 32 = (244860, 31133080, 11204688) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 162 71 71 32 80 141 0 = 939829 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 162 71 71 32 80 61 939829 = 7508764 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 162 71 71 32 61 0 7508764 = 11523929 := by decide +kernel
private theorem hTR_o5 : triRankFastB 162 220 71 71 32 = 11523929 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 322 0 0 = (1174901, 10581674) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 282 1174901 10581674 = (7829423, 100359818) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 242 7829423 100359818 = (15866033, 363692118) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 202 15866033 363692118 = (21918507, 784740874) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 162 21918507 784740874 = (25859187, 1213727154) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 122 25859187 1213727154 = (27706296, 1484818062) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 82 27706296 1484818062 = (27998307, 1537579251) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 42 27998307 1537579251 = (27998307, 1537579251) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 40 2 27998307 1537579251 = (27998307, 1537579251) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 220 71 71 32 291 5 36 cML_o5 rIL_o5 1320 2 0 27998307 1537579251 = (27998307, 1537579251) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 220 71 71 32 291 5 = (27998307, 1537579251) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win11.lo win11.hi 1 (win11.ones 5) = true := by
  change rowCheck 2761 2840 1 ⟨162, 220, 71, 71, 32, 5, 71054⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win11.o6: S=184, D=250, w=80, t=80, u=37, g=6, A=3066
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669, 1671]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 80 37 330 80 80 = 1672 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1672 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 37 330 (nmin (250 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1672 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 250 80 80 37 = (352792, 50919506, 18239335) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 184 80 80 37 80 171 0 = 1025168 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 184 80 80 37 80 91 1025168 = 8477343 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 184 80 80 37 80 11 8477343 = 18809566 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 184 80 80 37 11 0 18809566 = 18860045 := by decide +kernel
private theorem hTR_o6 : triRankFastB 184 250 80 80 37 = 18860045 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 370 0 0 = (1347451, 13477406) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 330 1347451 13477406 = (9384236, 126008136) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 290 9384236 126008136 = (21614831, 467905613) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 250 21614831 467905613 = (31518455, 1081278736) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 210 31518455 1081278736 = (38756815, 1814923856) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 170 38756815 1814923856 = (43319975, 2456162576) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 130 43319975 2456162576 = (45281446, 2805561566) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 90 45281446 2805561566 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 50 45532910 2858918382 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 10 45532910 2858918382 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 10 0 45532910 2858918382 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 250 80 80 37 330 6 = (45532910, 2858918382) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 330 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win11.lo win11.hi 1 (win11.ones 6) = true := by
  change rowCheck 2761 2840 1 ⟨184, 250, 80, 80, 37, 6, 3066⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win11.o7: S=207, D=284, w=96, t=96, u=44, g=7, A=2514
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1439, 1482, 1524, 1565, 1605, 1644, 1682, 1719, 1755, 1790, 1824, 1857, 1889, 1920, 1950, 1979, 2007, 2034, 2060, 2085, 2109, 2132, 2154, 2175, 2195, 2214, 2232, 2249, 2265, 2280, 2294, 2307, 2319, 2330, 2340, 2349, 2357, 2364, 2370, 2375, 2379, 2382, 2384]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366]
private theorem hMF_o7 : cFastB 96 96 44 380 96 96 = 2385 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2385 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 96 96 44 380 (nmin (284 + 1) 96) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2385 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 284 96 96 44 = (565245, 93350490, 35009130) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 207 96 96 44 80 205 0 = 1306491 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 207 96 96 44 80 125 1306491 = 10496670 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 207 96 96 44 80 45 10496670 = 30377265 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 207 96 96 44 45 0 30377265 = 33198675 := by decide +kernel
private theorem hTR_o7 : triRankFastB 207 284 96 96 44 = 33198675 := by
  apply triRankFastB_of_chunk
  rw [show 284 + 1 = 80 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 205 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 436 0 0 = (1543801, 16979394) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 396 1543801 16979394 = (10875291, 156678024) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 356 10875291 156678024 = (30185504, 591541625) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 316 30185504 591541625 = (48135586, 1459240649) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 276 48135586 1459240649 = (62458864, 2687898915) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 236 62458864 2687898915 = (72967284, 4005335195) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 196 72967284 4005335195 = (79659709, 5106414010) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 156 79659709 5106414010 = (82683754, 5718583101) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 116 82683754 5718583101 = (83209414, 5843758403) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 76 83209414 5843758403 = (83209433, 5843763757) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 40 36 83209433 5843763757 = (83209433, 5843763757) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 284 96 96 44 380 7 48 cML_o7 rIL_o7 2385 36 0 83209433 5843763757 = (83209433, 5843763757) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 284 96 96 44 380 7 = (83209433, 5843763757) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 96 + 380 = 40 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 436 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win11.lo win11.hi 1 (win11.ones 7) = true := by
  change rowCheck 2761 2840 1 ⟨207, 284, 96, 96, 44, 7, 2514⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win11.o8: S=212, D=287, w=87, t=87, u=39, g=8, A=12181
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1219, 1257, 1294, 1330, 1365, 1399, 1432, 1464, 1495, 1525, 1554, 1582, 1609, 1635, 1660, 1684, 1707, 1729, 1750, 1770, 1789, 1807, 1824, 1840, 1855, 1869, 1882, 1894, 1905, 1915, 1924, 1932, 1939, 1945, 1950, 1954, 1957, 1959]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917]
private theorem hMF_o8 : cFastB 87 87 39 374 87 87 = 1960 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1960 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 87 87 39 374 (nmin (287 + 1) 87) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1960 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 287 87 87 39 = (479220, 78864520, 26931320) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 212 87 87 39 80 208 0 = 969603 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 212 87 87 39 80 128 969603 = 8612231 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 212 87 87 39 80 48 8612231 = 26486865 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 212 87 87 39 48 0 26486865 = 29931155 := by decide +kernel
private theorem hTR_o8 : triRankFastB 212 287 87 87 39 = 29931155 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 80 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 208 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 421 0 0 = (1555701, 18665673) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 381 1555701 18665673 = (10965491, 168933293) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 341 10965491 168933293 = (27794121, 624573852) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 301 27794121 624573852 = (42281387, 1479701321) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 261 42281387 1479701321 = (53664947, 2598698241) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 221 53664947 2598698241 = (61912507, 3736187961) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 181 61912507 3736187961 = (67024067, 4641290481) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 141 67024067 4641290481 = (69129861, 5093498752) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 101 69129861 5093498752 = (69376325, 5154947092) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 61 69376325 5154947092 = (69376325, 5154947092) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 40 21 69376325 5154947092 = (69376325, 5154947092) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 287 87 87 39 374 8 44 cML_o8 rIL_o8 1960 21 0 69376325 5154947092 = (69376325, 5154947092) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 287 87 87 39 374 8 = (69376325, 5154947092) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 87 + 374 = 40 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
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
private theorem row_o8_ok : rowCheck win11.lo win11.hi 1 (win11.ones 8) = true := by
  change rowCheck 2761 2840 1 ⟨212, 287, 87, 87, 39, 8, 12181⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win11.o9: S=162, D=223, w=71, t=71, u=29, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 884, 912, 939, 965, 990, 1014, 1037, 1059, 1080, 1100, 1119, 1137, 1154, 1170, 1185, 1199, 1212, 1224, 1235, 1245, 1254, 1262, 1269, 1275, 1280, 1284, 1287, 1289]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257]
private theorem hMF_o9 : cFastB 71 71 29 294 71 71 = 1290 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1290 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 71 71 29 294 (nmin (223 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1290 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 223 71 71 29 = (243165, 31281425, 11015640) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 71 71 29 80 144 0 = 818277 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 71 71 29 80 64 818277 = 6965918 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 71 71 29 64 0 6965918 = 11266929 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 223 71 71 29 = 11266929 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 325 0 0 = (1216551, 6089193) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 285 1216551 6089193 = (8063271, 70725139) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 245 8063271 70725139 = (16436079, 287865383) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 205 16436079 287865383 = (22988865, 682807797) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 165 22988865 682807797 = (27480945, 1130229737) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 125 27480945 1130229737 = (29912526, 1465957276) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 85 29912526 1465957276 = (30556116, 1577728009) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 45 30556116 1577728009 = (30563576, 1579280225) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 5 30563576 1579280225 = (30563576, 1579280225) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 5 0 30563576 1579280225 = (30563576, 1579280225) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 223 71 71 29 294 1 = (30563576, 1579280225) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win11.lo win11.hi 1 (win11.ones 9) = true := by
  change rowCheck 2761 2840 1 ⟨162, 223, 71, 71, 29, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win11.h0: S=41, D=56, w=17, t=16, u=8, g=1, A=71
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 16 8 73 16 17 = 89 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 89 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 16 8 73 (nmin (56 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 89 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 56 17 16 8 = (4325, 138640, 46720) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 41 17 16 8 57 0 0 = 52629 := by decide +kernel
private theorem hTR_h0 : triRankFastB 41 56 17 16 8 = 52629 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 56 17 16 8 73 1 9 cML_h0 rIL_h0 89 40 50 0 0 = (99187, 924822) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 56 17 16 8 73 1 9 cML_h0 rIL_h0 89 40 10 99187 924822 = (128123, 1854964) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 56 17 16 8 73 1 9 cML_h0 rIL_h0 89 10 0 128123 1854964 = (128123, 1854964) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 56 17 16 8 73 1 = (128123, 1854964) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win11.lo win11.hi 2 (win11.h0) = true := by
  change rowCheck 2761 2840 2 ⟨41, 56, 17, 16, 8, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win11.h1: S=102, D=139, w=45, t=45, u=21, g=12, A=142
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
private theorem row_h1_ok : rowCheck win11.lo win11.hi 2 (win11.h1) = true := by
  change rowCheck 2761 2840 2 ⟨102, 139, 45, 45, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win11_ok : windowCheck win11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
