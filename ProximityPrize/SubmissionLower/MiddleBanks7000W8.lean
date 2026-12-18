import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=54293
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
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 2401 2600 1 ⟨106, 144, 46, 46, 21, 0, 54293⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=118, D=160, w=51, t=51, u=23, g=1, A=33217
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 211 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 211 (nmin (160 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 160 51 51 23 = (94308, 8706032, 3095676) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 51 51 23 80 81 0 = 691589 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 51 51 23 80 1 691589 = 3253763 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 51 51 23 1 0 3253763 = 3253881 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 160 51 51 23 = 3253881 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 222 0 0 = (841701, 4225086) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 182 841701 4225086 = (4074899, 46092708) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 142 4074899 46092708 = (6615982, 154449654) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 102 6615982 154449654 = (8046982, 270618854) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 62 8046982 270618854 = (8439722, 316241001) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 22 8439722 316241001 = (8442654, 316676750) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 22 0 8442654 316676750 = (8442654, 316676750) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 160 51 51 23 211 1 = (8442654, 316676750) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 2401 2600 1 ⟨118, 160, 51, 51, 23, 1, 33217⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=130, D=176, w=56, t=56, u=25, g=2, A=16798
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 25 232 56 56 = 832 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 25 232 (nmin (176 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 832 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 176 56 56 25 = (123968, 12585872, 4467151) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 56 56 25 80 97 0 = 752602 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 56 56 25 80 17 752602 = 4605818 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 56 56 25 17 0 4605818 = 4720160 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 176 56 56 25 = 4720160 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 40 248 0 0 = (930951, 5599872) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 40 208 930951 5599872 = (5030978, 58201002) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 40 168 5030978 58201002 = (8614582, 201750575) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 40 128 8614582 201750575 = (10879142, 380069215) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 40 88 10879142 380069215 = (11828413, 490163052) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 40 48 11828413 490163052 = (11912406, 502572097) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 40 8 11912406 502572097 = (11912406, 502572097) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 176 56 56 25 232 2 28 cML_o2 rIL_o2 832 8 0 11912406 502572097 = (11912406, 502572097) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 176 56 56 25 232 2 = (11912406, 502572097) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 232 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 2401 2600 1 ⟨130, 176, 56, 56, 25, 2, 16798⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=149, D=203, w=63, t=63, u=29, g=3, A=2569
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 266 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 266 (nmin (203 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 63 63 29 = (181125, 21144025, 7370600) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 63 63 29 80 124 0 = 768926 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 63 63 29 80 44 768926 = 6170851 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 63 63 29 44 0 6170851 = 7864116 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 203 63 63 29 = 7864116 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 289 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 249 1085651 7609537 = (6654911, 76924009) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 209 6654911 76924009 = (12370221, 280285631) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 169 12370221 280285631 = (16453861, 581232971) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 129 16453861 581232971 = (18857501, 851871511) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 89 18857501 851871511 = (19667326, 972441725) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 49 19667326 972441725 = (19698670, 978120759) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 9 19698670 978120759 = (19698670, 978120759) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 9 0 19698670 978120759 = (19698670, 978120759) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 63 63 29 266 3 = (19698670, 978120759) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 266 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 2401 2600 1 ⟨149, 203, 63, 63, 29, 3, 2569⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=173, D=239, w=80, t=78, u=39, g=4, A=1905
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 939, 977, 1014, 1050, 1085, 1119, 1152, 1184, 1215, 1245, 1274, 1302, 1329, 1355, 1380, 1404, 1427, 1449, 1470, 1490, 1509, 1527, 1544, 1560, 1575, 1589, 1602, 1614, 1625, 1635, 1644, 1652, 1659, 1665, 1670, 1674]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651]
private theorem hMF_o4 : cFastB 80 78 39 319 78 80 = 1677 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1677 = 40 := by decide +kernel
private theorem hML_o4 : buildCMid 80 78 39 319 (nmin (239 + 1) 78) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1677 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 239 80 78 39 = (335518, 46559942, 17350921) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 173 80 78 39 80 160 0 = 1026359 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 173 80 78 39 80 80 1026359 = 8500518 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 173 80 78 39 80 0 8500518 = 16362870 := by decide +kernel
private theorem hTR_o4 : triRankFastB 173 239 80 78 39 = 16362870 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 359 0 0 = (1293901, 10355553) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 319 1293901 10355553 = (8980930, 102649322) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 279 8980930 102649322 = (20725423, 394565598) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 239 20725423 394565598 = (30229303, 939141806) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 199 30229303 939141806 = (37067843, 1598982346) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 159 37067843 1598982346 = (41223222, 2161755448) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 119 41223222 2161755448 = (42839682, 2440622170) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 79 42839682 2440622170 = (42987312, 2471044133) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 39 42987312 2471044133 = (42987312, 2471044133) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 39 0 42987312 2471044133 = (42987312, 2471044133) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 239 80 78 39 319 4 = (42987312, 2471044133) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 80 + 319 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 2401 2600 1 ⟨173, 239, 80, 78, 39, 4, 1905⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=184, D=250, w=83, t=81, u=34, g=5, A=1659
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1015, 1050, 1085, 1120, 1155, 1189, 1222, 1254, 1285, 1315, 1344, 1372, 1399, 1425, 1450, 1474, 1497, 1519, 1540, 1560, 1579, 1597, 1614, 1630, 1645, 1659, 1672, 1684, 1695, 1705, 1714, 1722, 1729, 1735, 1740, 1744]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 83 81 34 333 81 83 = 1747 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1747 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 83 81 34 333 (nmin (250 + 1) 81) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1747 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 250 83 81 34 = (366119, 53080045, 19366966) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 184 83 81 34 80 171 0 = 1126922 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 184 83 81 34 80 91 1126922 = 8947229 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 184 83 81 34 80 11 8947229 = 19409081 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 184 83 81 34 11 0 19409081 = 19459560 := by decide +kernel
private theorem hTR_o5 : triRankFastB 184 250 83 81 34 = 19459560 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 376 0 0 = (1353401, 12183344) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 336 1353401 12183344 = (9405506, 117164525) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 296 9405506 117164525 = (22238022, 443765781) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 256 22238022 443765781 = (32810613, 1050289094) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 216 32810613 1050289094 = (40613913, 1803497774) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 176 40613913 1803497774 = (45622013, 2483372054) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 136 45622013 2483372054 = (47897237, 2878400106) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 96 47897237 2878400106 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 56 48258503 2953685986 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 16 48258503 2953685986 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 16 0 48258503 2953685986 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 250 83 81 34 333 5 = (48258503, 2953685986) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 83 + 333 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 2401 2600 1 ⟨184, 250, 83, 81, 34, 5, 1659⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=167, D=227, w=73, t=73, u=33, g=6, A=23096
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381]
private theorem hMF_o6 : cFastB 73 73 33 300 73 73 = 1394 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 73 73 33 300 (nmin (227 + 1) 73) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1394 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 227 73 73 33 = (266951, 35006128, 12565703) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 167 73 73 33 80 148 0 = 950720 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 167 73 73 33 80 68 950720 = 7712020 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 167 73 73 33 68 0 7712020 = 12940859 := by decide +kernel
private theorem hTR_o6 : triRankFastB 167 227 73 73 33 = 12940859 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 333 0 0 = (1210601, 12112609) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 293 1210601 12112609 = (8190588, 112094174) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 253 8190588 112094174 = (17006414, 402471444) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 213 17006414 402471444 = (23736923, 870833456) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 173 23736923 870833456 = (28237443, 1361287636) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 133 28237443 1361287636 = (30514707, 1696655285) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 93 30514707 1696655285 = (30988367, 1782979732) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 53 30988367 1782979732 = (30988873, 1783091052) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 40 13 30988873 1783091052 = (30988873, 1783091052) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 227 73 73 33 300 6 37 cML_o6 rIL_o6 1394 13 0 30988873 1783091052 = (30988873, 1783091052) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 227 73 73 33 300 6 = (30988873, 1783091052) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 2401 2600 1 ⟨167, 227, 73, 73, 33, 6, 23096⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=192, D=260, w=81, t=81, u=33, g=7, A=8359
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 935, 969, 1003, 1037, 1071, 1105, 1138, 1170, 1201, 1231, 1260, 1288, 1315, 1341, 1366, 1390, 1413, 1435, 1456, 1476, 1495, 1513, 1530, 1546, 1561, 1575, 1588, 1600, 1611, 1621, 1630, 1638, 1645, 1651, 1656, 1660, 1663, 1665]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638]
private theorem hMF_o7 : cFastB 81 81 33 341 81 81 = 1666 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1666 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 81 81 33 341 (nmin (260 + 1) 81) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1666 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 260 81 81 33 = (367353, 54948012, 19002396) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 192 81 81 33 80 181 0 = 963909 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 192 81 81 33 80 101 963909 = 8169826 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 192 81 81 33 80 21 8169826 = 20374683 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 192 81 81 33 21 0 20374683 = 20688150 := by decide +kernel
private theorem hTR_o7 : triRankFastB 192 260 81 81 33 = 20688150 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 382 0 0 = (1401001, 15412458) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 342 1401001 15412458 = (9747636, 141173698) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 302 9747636 141173698 = (22463830, 516023015) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 262 22463830 516023015 = (32849291, 1178634290) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 222 32849291 1178634290 = (40577291, 1977193310) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 182 40577291 1977193310 = (45639691, 2699603530) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 142 45639691 2699603530 = (48063721, 3138092375) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 102 48063721 3138092375 = (48505281, 3233519028) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 62 48505281 3233519028 = (48505309, 3233526231) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 22 48505309 3233526231 = (48505309, 3233526231) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 22 0 48505309 3233526231 = (48505309, 3233526231) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 260 81 81 33 341 7 = (48505309, 3233526231) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 81 + 341 = 40 + 382 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 382 = 40 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 342 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 2401 2600 1 ⟨192, 260, 81, 81, 33, 7, 8359⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=187, D=254, w=81, t=81, u=35, g=8, A=51282
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1097, 1131, 1164, 1196, 1227, 1257, 1286, 1314, 1341, 1367, 1392, 1416, 1439, 1461, 1482, 1502, 1521, 1539, 1556, 1572, 1587, 1601, 1614, 1626, 1637, 1647, 1656, 1664, 1671, 1677, 1682, 1686, 1689, 1691]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656]
private theorem hMF_o8 : cFastB 81 81 35 335 81 81 = 1692 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1692 = 41 := by decide +kernel
private theorem hML_o8 : buildCMid 81 81 35 335 (nmin (254 + 1) 81) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1692 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 254 81 81 35 = (362934, 53195070, 18889584) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 187 81 81 35 80 175 0 = 1016486 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 187 81 81 35 80 95 1016486 = 8450772 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 187 81 81 35 80 15 8450772 = 19620340 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 187 81 81 35 15 0 19620340 = 19740360 := by decide +kernel
private theorem hTR_o8 : triRankFastB 187 254 81 81 35 = 19740360 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 376 0 0 = (1359351, 16314786) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 336 1359351 16314786 = (9462041, 146153065) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 296 9462041 146153065 = (21894253, 526070771) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 256 21894253 526070771 = (31923980, 1182064422) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 216 31923980 1182064422 = (39252420, 1951136022) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 176 39252420 1951136022 = (43873660, 2617500422) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 136 43873660 2617500422 = (45853671, 2977846645) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 96 45853671 2977846645 = (46100579, 3031262645) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 56 46100579 3031262645 = (46100579, 3031262645) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 40 16 46100579 3031262645 = (46100579, 3031262645) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 254 81 81 35 335 8 41 cML_o8 rIL_o8 1692 16 0 46100579 3031262645 = (46100579, 3031262645) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 254 81 81 35 335 8 = (46100579, 3031262645) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 81 + 335 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 2401 2600 1 ⟨187, 254, 81, 81, 35, 8, 51282⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=141, D=192, w=62, t=62, u=28, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989]
private theorem hMF_o9 : cFastB 62 62 28 254 62 62 = 1015 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 62 62 28 254 (nmin (192 + 1) 62) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1015 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 192 62 62 28 = (164430, 18246655, 6567050) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 141 62 62 28 80 113 0 = 822226 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 141 62 62 28 80 33 822226 = 5952360 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 141 62 62 28 33 0 5952360 = 6715930 := by decide +kernel
private theorem hTR_o9 : triRankFastB 141 192 62 62 28 = 6715930 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 40 276 0 0 = (1032101, 5171934) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 40 236 1032101 5171934 = (6213061, 58850040) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 40 196 6213061 58850040 = (11453075, 227057414) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 40 156 11453075 227057414 = (15134175, 483210914) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 40 116 15134175 483210914 = (17191559, 705841618) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 40 76 17191559 705841618 = (17772799, 789329373) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 40 36 17772799 789329373 = (17781135, 790802378) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 192 62 62 28 254 1 31 cML_o9 rIL_o9 1015 36 0 17781135 790802378 = (17781135, 790802378) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 192 62 62 28 254 1 = (17781135, 790802378) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 62 + 254 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 2401 2600 1 ⟨141, 192, 62, 62, 28, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 56 0 0 = (119148, 1069640) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 16 119148 1069640 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 16 0 164126 2528889 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 8 78 1 = (164126, 2528889) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 2401 2600 2 ⟨44, 60, 18, 18, 8, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=119, D=162, w=51, t=51, u=24, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem hMF_h1 : cFastB 51 51 24 213 51 51 = 700 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 51 51 24 213 (nmin (162 + 1) 51) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 700 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 162 51 51 24 = (96250, 8982400, 3169800) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 119 51 51 24 80 83 0 = 669540 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 119 51 51 24 80 3 669540 = 3336720 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 119 51 51 24 3 0 3336720 = 3337895 := by decide +kernel
private theorem hTR_h1 : triRankFastB 119 162 51 51 24 = 3337895 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 224 0 0 = (770301, 14654232) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 184 770301 14654232 = (3585854, 101558258) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 144 3585854 101558258 = (5502734, 230857658) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 104 5502734 230857658 = (6301399, 314921857) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 64 6301399 314921857 = (6348302, 321381491) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 24 6348302 321381491 = (6348302, 321381491) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 24 0 6348302 321381491 = (6348302, 321381491) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 162 51 51 24 213 15 = (6348302, 321381491) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 2401 2600 2 ⟨119, 162, 51, 51, 24, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
