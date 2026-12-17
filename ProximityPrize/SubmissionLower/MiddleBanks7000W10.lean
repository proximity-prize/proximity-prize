import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=88747
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 318, 338, 357, 375, 392, 408, 423, 437, 450, 462, 473, 483, 492, 500, 507, 513, 518, 522, 525, 527]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506]
private theorem hMF_o0 : cFastB 44 44 21 187 44 44 = 528 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 528 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 44 44 21 187 (nmin (143 + 1) 44) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 528 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 44 44 21 = (64416, 5291044, 1830906) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 44 44 21 80 64 0 = 570692 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 44 44 21 64 0 570692 = 1979972 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 44 44 21 = 1979972 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 191 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 151 746501 3005161 = (2994330, 34758810) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 111 2994330 34758810 = (4528480, 107369584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 71 4528480 107369584 = (5220120, 166090352) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 31 5220120 166090352 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 31 0 5291044 174314180 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 44 44 21 187 0 = (5291044, 174314180) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 44 + 187 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win10.lo win10.hi 1 (win10.ones 0) = true := by
  change rowCheck 3301 3476 1 ⟨105, 143, 44, 44, 21, 0, 88747⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=118, D=161, w=51, t=51, u=23, g=1, A=54414
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 212 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 212 (nmin (161 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 161 51 51 23 = (95004, 8818088, 3119128) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 51 51 23 80 82 0 = 665666 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 51 51 23 80 2 665666 = 3253466 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 51 51 23 2 0 3253466 = 3253935 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 161 51 51 23 = 3253935 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 161 51 51 23 212 1 26 cML_o1 rIL_o1 696 40 223 0 0 = (847651, 4254675) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 161 51 51 23 212 1 26 cML_o1 rIL_o1 696 40 183 847651 4254675 = (4107127, 46466773) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 161 51 51 23 212 1 26 cML_o1 rIL_o1 696 40 143 4107127 46466773 = (6676050, 156054956) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 161 51 51 23 212 1 26 cML_o1 rIL_o1 696 40 103 6676050 156054956 = (8134890, 274565476) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 161 51 51 23 212 1 26 cML_o1 rIL_o1 696 40 63 8134890 274565476 = (8548740, 322731798) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 161 51 51 23 212 1 26 cML_o1 rIL_o1 696 40 23 8548740 322731798 = (8552765, 323329784) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 161 51 51 23 212 1 26 cML_o1 rIL_o1 696 23 0 8552765 323329784 = (8552765, 323329784) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 161 51 51 23 212 1 = (8552765, 323329784) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 212 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 3301 3476 1 ⟨118, 161, 51, 51, 23, 1, 54414⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=132, D=179, w=57, t=57, u=26, g=2, A=74027
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 26 236 57 57 = 864 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 26 236 (nmin (179 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 864 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 57 57 26 = (130896, 13517424, 4809798) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 57 57 26 80 100 0 = 761925 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 57 57 26 80 20 761925 = 4866624 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 57 57 26 20 0 4866624 = 5047959 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 57 57 26 = 5047959 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 40 253 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 40 213 948801 5706489 = (5242514, 59557509) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 40 173 5242514 59557509 = (9089164, 209555094) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 40 133 9089164 209555094 = (11569524, 402069534) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 40 93 11569524 402069534 = (12677659, 529688929) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 40 53 12677659 529688929 = (12806187, 548627267) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 40 13 12806187 548627267 = (12806187, 548627267) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 57 57 26 236 2 29 cML_o2 rIL_o2 864 13 0 12806187 548627267 = (12806187, 548627267) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 57 57 26 236 2 = (12806187, 548627267) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 3301 3476 1 ⟨132, 179, 57, 57, 26, 2, 74027⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=145, D=197, w=63, t=63, u=29, g=3, A=36428
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o3 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 283 0 0 = (1049951, 7360603) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 243 1049951 7360603 = (6413741, 74137075) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 203 6413741 74137075 = (11877051, 268320557) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 163 11877051 268320557 = (15708691, 550299737) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 123 15708691 550299737 = (17860411, 791900917) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 83 17860411 791900917 = (18476061, 882939547) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 43 18476061 882939547 = (18485854, 884712180) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 3 18485854 884712180 = (18485854, 884712180) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 3 0 18485854 884712180 = (18485854, 884712180) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 197 63 63 29 260 3 = (18485854, 884712180) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 3301 3476 1 ⟨145, 197, 63, 63, 29, 3, 36428⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=159, D=216, w=68, t=68, u=31, g=4, A=181463
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 31 284 68 68 = 1216 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 31 284 (nmin (216 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1216 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 216 68 68 31 = (222528, 27691056, 9766800) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 159 68 68 31 80 137 0 = 857219 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 159 68 68 31 80 57 857219 = 6978674 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 159 68 68 31 57 0 6978674 = 10320427 := by decide +kernel
private theorem hTR_o4 : triRankFastB 159 216 68 68 31 = 10320427 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 312 0 0 = (1157051, 9264456) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 272 1157051 9264456 = (7525851, 90655317) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 232 7525851 90655317 = (14776666, 332155068) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 192 14776666 332155068 = (20178071, 713374385) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 152 20178071 713374385 = (23633911, 1092836665) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 112 23633911 1092836665 = (25169917, 1319259443) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 72 25169917 1319259443 = (25366522, 1354763364) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 40 32 25366522 1354763364 = (25366522, 1354763364) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 216 68 68 31 284 4 34 cML_o4 rIL_o4 1216 32 0 25366522 1354763364 = (25366522, 1354763364) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 216 68 68 31 284 4 = (25366522, 1354763364) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 284 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 3301 3476 1 ⟨159, 216, 68, 68, 31, 4, 181463⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=172, D=233, w=75, t=75, u=35, g=5, A=18493
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 75 75 35 308 75 75 = 1476 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 75 75 35 308 (nmin (233 + 1) 75) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1476 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 233 75 75 35 = (290034, 39044136, 14059140) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 172 75 75 35 80 154 0 = 1002541 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 172 75 75 35 80 74 1002541 = 8069758 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 172 75 75 35 74 0 8069758 = 14542608 := by decide +kernel
private theorem hTR_o5 : triRankFastB 172 233 75 75 35 = 14542608 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 343 0 0 = (1252251, 11275731) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 303 1252251 11275731 = (8588891, 107699776) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 263 8588891 107699776 = (18417767, 399379548) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 223 18417767 399379548 = (26108784, 899787207) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 183 26108784 899787207 = (31440704, 1456863567) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 143 31440704 1456863567 = (34412250, 1882178391) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 103 34412250 1882178391 = (35282140, 2038117620) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 63 35282140 2038117620 = (35302944, 2042555053) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 40 23 35302944 2042555053 = (35302944, 2042555053) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 233 75 75 35 308 5 38 cML_o5 rIL_o5 1476 23 0 35302944 2042555053 = (35302944, 2042555053) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 233 75 75 35 308 5 = (35302944, 2042555053) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 75 + 308 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 3301 3476 1 ⟨172, 233, 75, 75, 35, 5, 18493⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=188, D=256, w=82, t=82, u=37, g=6, A=7878
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1082, 1118, 1153, 1187, 1220, 1252, 1283, 1313, 1342, 1370, 1397, 1423, 1448, 1472, 1495, 1517, 1538, 1558, 1577, 1595, 1612, 1628, 1643, 1657, 1670, 1682, 1693, 1703, 1712, 1720, 1727, 1733, 1738, 1742, 1745, 1747]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 82 82 37 338 82 82 = 1748 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1748 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 82 82 37 338 (nmin (256 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1748 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 256 82 82 37 = (377568, 55809707, 19972990) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 188 82 82 37 80 177 0 = 1029739 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 188 82 82 37 80 97 1029739 = 8599665 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 188 82 82 37 80 17 8599665 = 20385878 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 188 82 82 37 17 0 20385878 = 20556422 := by decide +kernel
private theorem hTR_o6 : triRankFastB 188 256 82 82 37 = 20556422 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 380 0 0 = (1383151, 13833440) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 340 1383151 13833440 = (9654758, 129606870) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 300 9654758 129606870 = (22853364, 484180966) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 260 22853364 484180966 = (33701935, 1134291189) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 220 33701935 1134291189 = (41770775, 1935254069) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 180 41770775 1935254069 = (47042815, 2665743349) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 140 47042815 2665743349 = (49556030, 3109515756) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 100 49556030 3109515756 = (50020080, 3207715075) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 60 50020080 3207715075 = (50020137, 3207729467) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 20 50020137 3207729467 = (50020137, 3207729467) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 20 0 50020137 3207729467 = (50020137, 3207729467) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 256 82 82 37 338 6 = (50020137, 3207729467) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 82 + 338 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 3301 3476 1 ⟨188, 256, 82, 82, 37, 6, 7878⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=205, D=279, w=88, t=88, u=40, g=7, A=6252
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1229, 1268, 1306, 1343, 1379, 1414, 1448, 1481, 1513, 1544, 1574, 1603, 1631, 1658, 1684, 1709, 1733, 1756, 1778, 1799, 1819, 1838, 1856, 1873, 1889, 1904, 1918, 1931, 1943, 1954, 1964, 1973, 1981, 1988, 1994, 1999, 2003, 2006, 2008]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 40 367 88 88 = 2009 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2009 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 40 367 (nmin (279 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2009 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 279 88 88 40 = (474124, 76229496, 26951596) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 205 88 88 40 80 200 0 = 1054351 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 205 88 88 40 80 120 1054351 = 9035411 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 205 88 88 40 80 40 9035411 = 26215809 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 205 88 88 40 40 0 26215809 = 28233419 := by decide +kernel
private theorem hTR_o7 : triRankFastB 205 279 88 88 40 = 28233419 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 415 0 0 = (1514051, 16652949) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 375 1514051 16652949 = (10649791, 153453579) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 335 10649791 153453579 = (27309609, 574471237) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 295 27309609 574471237 = (41726042, 1380252076) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 255 41726042 1380252076 = (52979142, 2447800696) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 215 52979142 2447800696 = (61017842, 3528422916) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 175 61017842 3528422916 = (65842398, 4365016891) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 135 65842398 4365016891 = (67671888, 4750605388) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 95 67671888 4750605388 = (67834645, 4790504167) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 55 67834645 4790504167 = (67834645, 4790504167) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 40 15 67834645 4790504167 = (67834645, 4790504167) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 279 88 88 40 367 7 44 cML_o7 rIL_o7 2009 15 0 67834645 4790504167 = (67834645, 4790504167) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 279 88 88 40 367 7 = (67834645, 4790504167) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 367 = 40 + 415 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 415 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 3301 3476 1 ⟨205, 279, 88, 88, 40, 7, 6252⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=206, D=280, w=90, t=90, u=41, g=8, A=380385
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054]
private theorem hMF_o8 : cFastB 90 90 41 370 90 90 = 2100 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 41 370 (nmin (280 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2100 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 280 90 90 41 = (495600, 80162075, 28803474) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 206 90 90 41 80 201 0 = 1145931 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 206 90 90 41 80 121 1145931 = 9523793 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 206 90 90 41 80 41 9523793 = 27435323 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 206 90 90 41 41 0 27435323 = 29607339 := by decide +kernel
private theorem hTR_o8 : triRankFastB 206 280 90 90 41 = 29607339 := by
  apply triRankFastB_of_chunk
  rw [show 280 + 1 = 80 + 201 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 201 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 420 0 0 = (1514051, 18167000) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 380 1514051 18167000 = (10649791, 164103370) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 340 10649791 164103370 = (27885401, 607386141) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 300 27885401 607386141 = (42957966, 1449913358) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 260 42957966 1449913358 = (54730566, 2565771758) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 220 54730566 2565771758 = (63143166, 3696078158) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 180 63143166 3696078158 = (68196022, 4572082678) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 140 68196022 4572082678 = (70118872, 4977495831) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 100 70118872 4977495831 = (70294621, 5020631653) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 60 70294621 5020631653 = (70294621, 5020631653) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 40 20 70294621 5020631653 = (70294621, 5020631653) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 280 90 90 41 370 8 45 cML_o8 rIL_o8 2100 20 0 70294621 5020631653 = (70294621, 5020631653) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 280 90 90 41 370 8 = (70294621, 5020631653) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 370 = 40 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 420 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 3301 3476 1 ⟨206, 280, 90, 90, 41, 8, 380385⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=749
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 293 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 293 (nmin (220 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 73 73 32 = (255717, 32631060, 11991804) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 73 73 32 80 141 0 = 1018623 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 73 73 32 80 61 1018623 = 7913691 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 73 73 32 61 0 7913691 = 11976708 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 73 73 32 = 11976708 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 326 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 286 1198701 6000426 = (8091267, 69658252) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 246 8091267 69658252 = (16959427, 285076918) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 206 16959427 285076918 = (23926727, 686043538) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 166 23926727 686043538 = (28683607, 1146290758) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 126 28683607 1146290758 = (31229057, 1490214008) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 86 31229057 1490214008 = (31888077, 1602640438) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 46 31888077 1602640438 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 6 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 6 0 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 73 73 32 293 1 = (31895082, 1604078626) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 293 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 3301 3476 1 ⟨162, 220, 73, 73, 32, 1, 749⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=35, D=48, w=14, t=14, u=6, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_h0 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 3301 3476 2 ⟨35, 48, 14, 14, 6, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=98, D=133, w=43, t=43, u=19, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497, 499]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem hMF_h1 : cFastB 43 43 19 176 43 43 = 500 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 500 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 43 43 19 176 (nmin (133 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 500 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 133 43 43 19 = (56250, 4324000, 1551500) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 98 43 43 19 80 54 0 = 600095 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 98 43 43 19 54 0 600095 = 1608595 := by decide +kernel
private theorem hTR_h1 : triRankFastB 98 133 43 43 19 = 1608595 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 133 43 43 19 176 12 22 cML_h1 rIL_h1 500 40 179 0 0 = (615601, 9872315) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 133 43 43 19 176 12 22 cML_h1 rIL_h1 500 40 139 615601 9872315 = (2185046, 60552841) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 133 43 43 19 176 12 22 cML_h1 rIL_h1 500 40 99 2185046 60552841 = (2970886, 115766360) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 133 43 43 19 176 12 22 cML_h1 rIL_h1 500 40 59 2970886 115766360 = (3076411, 126599514) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 133 43 43 19 176 12 22 cML_h1 rIL_h1 500 40 19 3076411 126599514 = (3076411, 126599514) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 133 43 43 19 176 12 22 cML_h1 rIL_h1 500 19 0 3076411 126599514 = (3076411, 126599514) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 133 43 43 19 176 12 = (3076411, 126599514) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 43 + 176 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 3301 3476 2 ⟨98, 133, 43, 43, 19, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
