import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=34195
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600]
private theorem hMF_o0 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 621 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o0 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 207 0 0 = (794101, 3194273) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 167 794101 3194273 = (3572099, 37879709) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 127 3572099 37879709 = (5637963, 126850629) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 87 5637963 126850629 = (6712143, 214181529) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 47 6712143 214181529 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 7 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 7 0 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 151 48 48 22 199 0 = (6922323, 238245968) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1276 1400 1 ⟨111, 151, 48, 48, 22, 0, 34195⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=117, D=159, w=51, t=51, u=24, g=1, A=25455
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 51 51 24 210 51 51 = 700 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 24 210 (nmin (159 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 700 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 159 51 51 24 = (94150, 8644300, 3098850) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 117 51 51 24 80 80 0 = 695611 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 117 51 51 24 80 0 695611 = 3207641 := by decide +kernel
private theorem hTR_o1 : triRankFastB 117 159 51 51 24 = 3207641 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 221 0 0 = (835751, 4195497) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 181 835751 4195497 = (4058961, 45747025) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 141 4058961 45747025 = (6589425, 153338397) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 101 6589425 153338397 = (8003426, 267892501) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 61 8003426 267892501 = (8379976, 311507182) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 21 8379976 311507182 = (8382150, 311830091) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 21 0 8382150 311830091 = (8382150, 311830091) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 159 51 51 24 210 1 = (8382150, 311830091) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 210 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1276 1400 1 ⟨117, 159, 51, 51, 24, 1, 25455⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=123, D=167, w=54, t=54, u=25, g=2, A=18805
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 54 54 25 221 54 54 = 780 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 25 221 (nmin (167 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 780 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 167 54 54 25 = (109980, 10616905, 3829475) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 123 54 54 25 80 88 0 = 743099 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 123 54 54 25 80 8 743099 = 3922819 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 123 54 54 25 8 0 3922819 = 3936949 := by decide +kernel
private theorem hTR_o2 : triRankFastB 123 167 54 54 25 = 3936949 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 167 54 54 25 221 2 27 cML_o2 rIL_o2 780 40 235 0 0 = (877401, 5280021) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 167 54 54 25 221 2 27 cML_o2 rIL_o2 780 40 195 877401 5280021 = (4549619, 54260390) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 167 54 54 25 221 2 27 cML_o2 rIL_o2 780 40 155 4549619 54260390 = (7595701, 181968256) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 167 54 54 25 221 2 27 cML_o2 rIL_o2 780 40 115 7595701 181968256 = (9400461, 327365576) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 167 54 54 25 221 2 27 cML_o2 rIL_o2 780 40 75 9400461 327365576 = (10004634, 397830299) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 167 54 54 25 221 2 27 cML_o2 rIL_o2 780 40 35 10004634 397830299 = (10023010, 400552901) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 167 54 54 25 221 2 27 cML_o2 rIL_o2 780 35 0 10023010 400552901 = (10023010, 400552901) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 167 54 54 25 221 2 = (10023010, 400552901) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 221 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1276 1400 1 ⟨123, 167, 54, 54, 25, 2, 18805⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=129, D=175, w=56, t=56, u=26, g=3, A=23271
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_o3 : cFastB 56 56 26 231 56 56 = 837 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 56 56 26 231 (nmin (175 + 1) 56) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 837 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 175 56 56 26 = (123876, 12514545, 4476330) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 129 56 56 26 80 96 0 = 757182 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 129 56 56 26 80 16 757182 = 4566747 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 129 56 56 26 16 0 4566747 = 4662831 := by decide +kernel
private theorem hTR_o3 : triRankFastB 129 175 56 56 26 = 4662831 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 40 247 0 0 = (919051, 6447845) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 40 207 919051 6447845 = (4969344, 63346938) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 40 167 4969344 63346938 = (8466366, 211045526) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 40 127 8466366 211045526 = (10632866, 386541106) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 40 87 10632866 386541106 = (11483632, 486875974) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 40 47 11483632 486875974 = (11540406, 495365616) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 40 7 11540406 495365616 = (11540406, 495365616) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 175 56 56 26 231 3 28 cML_o3 rIL_o3 837 7 0 11540406 495365616 = (11540406, 495365616) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 175 56 56 26 231 3 = (11540406, 495365616) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1276 1400 1 ⟨129, 175, 56, 56, 26, 3, 23271⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=144, D=196, w=63, t=63, u=29, g=4, A=1082
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026]
private theorem hMF_o4 : cFastB 63 63 29 259 63 63 = 1050 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 63 29 259 (nmin (196 + 1) 63) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1050 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 196 63 63 29 = (173775, 19674025, 7063965) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 144 63 63 29 80 117 0 = 830691 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 144 63 63 29 80 37 830691 = 6197943 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 144 63 63 29 37 0 6197943 = 7257575 := by decide +kernel
private theorem hTR_o4 : triRankFastB 144 196 63 63 29 = 7257575 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 282 0 0 = (1038051, 8315676) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 242 1038051 8315676 = (6328449, 80164959) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 202 6328449 80164959 = (11660951, 280743938) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 162 11660951 280743938 = (15351231, 560995798) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 122 15351231 560995798 = (17361762, 791264675) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 82 17361762 791264675 = (17874572, 868037987) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 42 17874572 868037987 = (17878078, 868682797) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 40 2 17878078 868682797 = (17878078, 868682797) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 196 63 63 29 259 4 32 cML_o4 rIL_o4 1050 2 0 17878078 868682797 = (17878078, 868682797) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 196 63 63 29 259 4 = (17878078, 868682797) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1276 1400 1 ⟨144, 196, 63, 63, 29, 4, 1082⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=149, D=203, w=64, t=64, u=30, g=5, A=1335
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077]
private theorem hMF_o5 : cFastB 64 64 30 267 64 64 = 1085 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 64 64 30 267 (nmin (203 + 1) 64) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1085 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 203 64 64 30 = (186620, 21829115, 7720550) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 149 64 64 30 80 124 0 = 806915 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 149 64 64 30 80 44 806915 = 6375069 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 149 64 64 30 44 0 6375069 = 8079919 := by decide +kernel
private theorem hTR_o5 : triRankFastB 149 203 64 64 30 = 8079919 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 291 0 0 = (1073751, 9674061) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 251 1073751 9674061 = (6654364, 90531842) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 211 6654364 90531842 = (12403253, 312829451) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 171 12403253 312829451 = (16452793, 625190311) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 131 16452793 625190311 = (18766334, 893482510) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 91 18766334 893482510 = (19464539, 999562188) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 51 19464539 999562188 = (19479813, 1002387322) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 40 11 19479813 1002387322 = (19479813, 1002387322) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 203 64 64 30 267 5 32 cML_o5 rIL_o5 1085 11 0 19479813 1002387322 = (19479813, 1002387322) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 203 64 64 30 267 5 = (19479813, 1002387322) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 64 + 267 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1276 1400 1 ⟨149, 203, 64, 64, 30, 5, 1335⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=154, D=209, w=67, t=67, u=32, g=6, A=1288
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162]
private theorem hMF_o6 : cFastB 67 67 32 276 67 67 = 1188 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 67 67 32 276 (nmin (209 + 1) 67) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1188 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 209 67 67 32 = (209682, 25305984, 9087166) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 154 67 67 32 80 130 0 = 890369 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 154 67 67 32 80 50 890369 = 6977657 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 154 67 67 32 50 0 6977657 = 9402641 := by decide +kernel
private theorem hTR_o6 : triRankFastB 154 209 67 67 32 = 9402641 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 303 0 0 = (1103501, 11044507) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 263 1103501 11044507 = (7087605, 101002650) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 223 7087605 101002650 = (13643780, 348659156) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 183 13643780 348659156 = (18352700, 706362956) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 143 18352700 706362956 = (21160820, 1029257156) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 103 21160820 1029257156 = (22149315, 1179209268) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 63 22149315 1179209268 = (22198025, 1188193272) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 40 23 22198025 1188193272 = (22198025, 1188193272) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 209 67 67 32 276 6 34 cML_o6 rIL_o6 1188 23 0 22198025 1188193272 = (22198025, 1188193272) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 209 67 67 32 276 6 = (22198025, 1188193272) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1276 1400 1 ⟨154, 209, 67, 67, 32, 6, 1288⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=165, D=226, w=67, t=67, u=33, g=7, A=7150
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 662, 694, 725, 755, 784, 812, 839, 865, 890, 914, 937, 959, 980, 1000, 1019, 1037, 1054, 1070, 1085, 1099, 1112, 1124, 1135, 1145, 1154, 1162, 1169, 1175, 1180, 1184, 1187, 1189]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176]
private theorem hMF_o7 : cFastB 67 67 33 293 67 67 = 1190 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1190 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 67 67 33 293 (nmin (226 + 1) 67) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1190 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 226 67 67 33 = (230265, 29758925, 10010875) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 165 67 67 33 80 147 0 = 703899 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 165 67 67 33 80 67 703899 = 6362296 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 165 67 67 33 67 0 6362296 = 11074696 := by decide +kernel
private theorem hTR_o7 : triRankFastB 165 226 67 67 33 = 11074696 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 320 0 0 = (1198701, 13192632) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 280 1198701 13192632 = (7765436, 118806864) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 240 7765436 118806864 = (15056337, 407789053) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 200 15056337 407789053 = (20486377, 832475273) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 160 20486377 832475273 = (24012417, 1246980693) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 120 24012417 1246980693 = (25645247, 1500890389) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 80 25645247 1500890389 = (25876223, 1544556382) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 40 25876223 1544556382 = (25876223, 1544556382) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 226 67 67 33 293 7 34 cML_o7 rIL_o7 1190 40 0 25876223 1544556382 = (25876223, 1544556382) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 226 67 67 33 293 7 = (25876223, 1544556382) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 67 + 293 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1276 1400 1 ⟨165, 226, 67, 67, 33, 7, 7150⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=160, D=217, w=73, t=73, u=31, g=8, A=5784
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 880, 911, 941, 970, 998, 1025, 1051, 1076, 1100, 1123, 1145, 1166, 1186, 1205, 1223, 1240, 1256, 1271, 1285, 1298, 1310, 1321, 1331, 1340, 1348, 1355, 1361, 1366, 1370, 1373, 1375]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374]
private theorem hMF_o8 : cFastB 73 73 31 290 73 73 = 1376 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1376 = 37 := by decide +kernel
private theorem hML_o8 : buildCMid 73 73 31 290 (nmin (217 + 1) 73) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1376 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 217 73 73 31 = (249744, 31490448, 11667216) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 160 73 73 31 80 138 0 = 1049132 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 160 73 73 31 80 58 1049132 = 7965601 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 160 73 73 31 58 0 7965601 = 11547573 := by decide +kernel
private theorem hTR_o8 : triRankFastB 160 217 73 73 31 = 11547573 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 323 0 0 = (1139201, 13678943) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 283 1139201 13678943 = (7622393, 120434830) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 243 7622393 120434830 = (15573917, 410744577) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 203 15573917 410744577 = (21424015, 843488452) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 163 21424015 843488452 = (25072535, 1256585532) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 123 25072535 1256585532 = (26566549, 1481913926) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 83 26566549 1481913926 = (26708959, 1508175474) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 43 26708959 1508175474 = (26708959, 1508175474) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 40 3 26708959 1508175474 = (26708959, 1508175474) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 217 73 73 31 290 8 37 cML_o8 rIL_o8 1376 3 0 26708959 1508175474 = (26708959, 1508175474) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 217 73 73 31 290 8 = (26708959, 1508175474) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 73 + 290 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1276 1400 1 ⟨160, 217, 73, 73, 31, 8, 5784⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.o9: S=128, D=174, w=56, t=56, u=26, g=1, A=786
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o9 : cFastB 56 56 26 230 56 56 = 837 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o9 : buildCMid 56 56 26 230 (nmin (174 + 1) 56) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 837 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 174 56 56 26 = (123039, 12368070, 4445289) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 128 56 56 26 80 95 0 = 757182 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 128 56 56 26 80 15 757182 = 4498394 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 128 56 56 26 15 0 4498394 = 4578294 := by decide +kernel
private theorem hTR_o9 : triRankFastB 128 174 56 56 26 = 4578294 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 246 0 0 = (925001, 4639332) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 206 925001 4639332 = (5023545, 51776265) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 166 5023545 51776265 = (8648144, 187680851) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 126 8648144 187680851 = (10950884, 362637971) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 86 10950884 362637971 = (11930089, 473518022) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 46 11930089 473518022 = (12022937, 486979304) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 6 12022937 486979304 = (12022937, 486979304) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 6 0 12022937 486979304 = (12022937, 486979304) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 174 56 56 26 230 1 = (12022937, 486979304) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1276 1400 1 ⟨128, 174, 56, 56, 26, 1, 786⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win2.h0: S=63, D=86, w=27, t=27, u=12, g=1, A=92
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 27 27 12 113 27 27 = 208 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 27 27 12 113 (nmin (86 + 1) 27) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 208 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 86 27 27 12 = (15288, 756912, 264030) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 63 27 27 12 80 7 0 = 276838 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 63 27 27 12 7 0 276838 = 281752 := by decide +kernel
private theorem hTR_h0 : triRankFastB 63 86 27 27 12 = 281752 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 86 27 27 12 113 1 14 cML_h0 rIL_h0 208 40 100 0 0 = (317913, 1998192) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 86 27 27 12 113 1 14 cML_h0 rIL_h0 208 40 60 317913 1998192 = (663741, 11919195) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 86 27 27 12 113 1 14 cML_h0 rIL_h0 208 40 20 663741 11919195 = (716846, 15102948) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 86 27 27 12 113 1 14 cML_h0 rIL_h0 208 20 0 716846 15102948 = (716846, 15102948) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 86 27 27 12 113 1 = (716846, 15102948) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 27 + 113 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1276 1400 2 ⟨63, 86, 27, 27, 12, 1, 92⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=144, D=195, w=64, t=64, u=30, g=22, A=182
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005, 1047]
private theorem hMF_h1 : cFastB 64 64 30 259 64 64 = 1085 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_h1 : buildCMid 64 64 30 259 (nmin (195 + 1) 64) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 22 1085 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 195 64 64 30 = (177940, 20097455, 7352270) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 144 64 64 30 80 116 0 = 904252 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 144 64 64 30 80 36 904252 = 6466300 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 144 64 64 30 36 0 6466300 = 7455680 := by decide +kernel
private theorem hTR_h1 : triRankFastB 144 195 64 64 30 = 7455680 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 283 0 0 = (925001, 24064353) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 243 925001 24064353 = (5584434, 177119059) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 203 5584434 177119059 = (9884693, 452386206) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 163 9884693 452386206 = (12448953, 717530066) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 123 12448953 717530066 = (13310413, 838756047) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 83 13310413 838756047 = (13328739, 841979052) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 43 13328739 841979052 = (13328739, 841979052) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 40 3 13328739 841979052 = (13328739, 841979052) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 195 64 64 30 259 22 32 cML_h1 rIL_h1 1085 3 0 13328739 841979052 = (13328739, 841979052) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 195 64 64 30 259 22 = (13328739, 841979052) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 64 + 259 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  exact hPK_h1_8
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1276 1400 2 ⟨144, 195, 64, 64, 30, 22, 182⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
