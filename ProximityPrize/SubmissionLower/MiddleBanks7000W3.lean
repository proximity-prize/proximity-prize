import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=36261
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1401 1480 1 ⟨111, 151, 48, 48, 22, 0, 36261⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=118, D=160, w=51, t=51, u=24, g=1, A=26840
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 51 51 24 211 51 51 = 700 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 24 211 (nmin (160 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 700 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 160 51 51 24 = (94850, 8756300, 3122500) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 51 51 24 80 81 0 = 695611 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 51 51 24 80 1 695611 = 3272273 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 51 51 24 1 0 3272273 = 3272391 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 160 51 51 24 = 3272391 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 222 0 0 = (841701, 4225086) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 182 841701 4225086 = (4091311, 46121214) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 142 4091311 46121214 = (6649775, 154948122) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 102 6649775 154948122 = (8091775, 271854122) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 62 8091775 271854122 = (8489115, 317967947) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 22 8489115 317967947 = (8492200, 318425916) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 22 0 8492200 318425916 = (8492200, 318425916) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 160 51 51 24 211 1 = (8492200, 318425916) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1401 1480 1 ⟨118, 160, 51, 51, 24, 1, 26840⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=125, D=170, w=54, t=54, u=24, g=2, A=14241
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 54 24 224 54 54 = 775 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 24 224 (nmin (170 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 775 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 170 54 54 24 = (111600, 10941450, 3875700) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 125 54 54 24 80 91 0 = 710740 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 125 54 54 24 80 11 710740 = 4029611 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 125 54 54 24 11 0 4029611 = 4063216 := by decide +kernel
private theorem hTR_o2 : triRankFastB 125 170 54 54 24 = 4063216 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 170 54 54 24 224 2 27 cML_o2 rIL_o2 775 40 238 0 0 = (895251, 5386638) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 170 54 54 24 224 2 27 cML_o2 rIL_o2 775 40 198 895251 5386638 = (4633123, 55484955) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 170 54 54 24 224 2 27 cML_o2 rIL_o2 775 40 158 4633123 55484955 = (7749012, 186647659) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 170 54 54 24 224 2 27 cML_o2 rIL_o2 775 40 118 7749012 186647659 = (9631472, 338794999) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 170 54 54 24 224 2 27 cML_o2 rIL_o2 775 40 78 9631472 338794999 = (10308003, 418130457) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 170 54 54 24 224 2 27 cML_o2 rIL_o2 775 40 38 10308003 418130457 = (10337238, 422476831) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 170 54 54 24 224 2 27 cML_o2 rIL_o2 775 38 0 10337238 422476831 = (10337238, 422476831) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 170 54 54 24 224 2 = (10337238, 422476831) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1401 1480 1 ⟨125, 170, 54, 54, 24, 2, 14241⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=130, D=177, w=56, t=56, u=26, g=3, A=66131
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_o3 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 837 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_o3 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 40 249 0 0 = (930951, 6530823) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 40 209 930951 6530823 = (5041182, 64275750) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 40 169 5041182 64275750 = (8605164, 214890374) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 40 129 8605164 214890374 = (10838624, 395963034) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 40 89 10838624 395963034 = (11750819, 503786139) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 40 49 11750819 503786139 = (11822683, 514557831) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 40 9 11822683 514557831 = (11822683, 514557831) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 177 56 56 26 233 3 28 cML_o3 rIL_o3 837 9 0 11822683 514557831 = (11822683, 514557831) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 177 56 56 26 233 3 = (11822683, 514557831) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1401 1480 1 ⟨130, 177, 56, 56, 26, 3, 66131⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=147, D=200, w=63, t=63, u=30, g=4, A=1172
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026]
private theorem hMF_o4 : cFastB 63 63 30 263 63 63 = 1054 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 63 30 263 (nmin (200 + 1) 63) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1054 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 200 63 63 30 = (178653, 20586201, 7280877) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 147 63 63 30 80 121 0 = 802667 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 147 63 63 30 80 41 802667 = 6236380 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 147 63 63 30 41 0 6236380 = 7647128 := by decide +kernel
private theorem hTR_o4 : triRankFastB 147 200 63 63 30 = 7647128 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 286 0 0 = (1061851, 8505432) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 246 1061851 8505432 = (6501774, 82213304) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 206 6501774 82213304 = (12026543, 289714867) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 166 12026543 289714867 = (15902823, 584049647) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 126 15902823 584049647 = (18092719, 835188235) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 86 18092719 835188235 = (18729169, 930901310) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 46 18729169 930901310 = (18740210, 932927077) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 40 6 18740210 932927077 = (18740210, 932927077) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 200 63 63 30 263 4 32 cML_o4 rIL_o4 1054 6 0 18740210 932927077 = (18740210, 932927077) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 200 63 63 30 263 4 = (18740210, 932927077) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1401 1480 1 ⟨147, 200, 63, 63, 30, 4, 1172⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=151, D=205, w=66, t=66, u=30, g=5, A=1278
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 66 66 30 271 66 66 = 1147 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 66 30 271 (nmin (205 + 1) 66) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1147 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 205 66 66 30 = (198431, 23502030, 8444090) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 151 66 66 30 80 126 0 = 879031 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 151 66 66 30 80 46 879031 = 6779901 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 151 66 66 30 46 0 6779901 = 8715577 := by decide +kernel
private theorem hTR_o5 : triRankFastB 151 205 66 66 30 = 8715577 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 297 0 0 = (1085651, 9780839) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 257 1085651 9780839 = (6875704, 91775564) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 217 6875704 91775564 = (13083235, 320946755) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 177 13083235 320946755 = (17510015, 652964555) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 137 17510015 652964555 = (20101595, 948227155) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 97 20101595 948227155 = (20959070, 1077135591) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 57 20959070 1077135591 = (20990642, 1082916468) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 40 17 20990642 1082916468 = (20990642, 1082916468) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 205 66 66 30 271 5 33 cML_o5 rIL_o5 1147 17 0 20990642 1082916468 = (20990642, 1082916468) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 205 66 66 30 271 5 = (20990642, 1082916468) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1401 1480 1 ⟨151, 205, 66, 66, 30, 5, 1278⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=163, D=223, w=66, t=66, u=29, g=6, A=10354
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127]
private theorem hMF_o6 : cFastB 66 66 29 289 66 66 = 1140 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_o6 : buildCMid 66 66 29 289 (nmin (223 + 1) 66) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1140 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 223 66 66 29 = (217740, 27759475, 9261615) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 163 66 66 29 80 144 0 = 689490 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 163 66 66 29 80 64 689490 = 6190931 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 163 66 66 29 64 0 6190931 = 10366671 := by decide +kernel
private theorem hTR_o6 : triRankFastB 163 223 66 66 29 = 10366671 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 315 0 0 = (1186801, 11875253) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 275 1186801 11875253 = (7557874, 109278705) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 235 7557874 109278705 = (14455620, 378500626) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 195 14455620 378500626 = (19572460, 775275626) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 155 19572460 775275626 = (22865300, 1160053826) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 115 22865300 1160053826 = (24348570, 1389454338) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 75 24348570 1389454338 = (24537559, 1424970703) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 40 35 24537559 1424970703 = (24537559, 1424970703) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 223 66 66 29 289 6 33 cML_o6 rIL_o6 1140 35 0 24537559 1424970703 = (24537559, 1424970703) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 223 66 66 29 289 6 = (24537559, 1424970703) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 66 + 289 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1401 1480 1 ⟨163, 223, 66, 66, 29, 6, 10354⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=158, D=214, w=72, t=72, u=30, g=7, A=11106
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 898, 927, 955, 982, 1008, 1033, 1057, 1080, 1102, 1123, 1143, 1162, 1180, 1197, 1213, 1228, 1242, 1255, 1267, 1278, 1288, 1297, 1305, 1312, 1318, 1323, 1327, 1330, 1332]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322]
private theorem hMF_o7 : cFastB 72 72 30 286 72 72 = 1333 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1333 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 30 286 (nmin (214 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1333 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 214 72 72 30 = (238607, 29669914, 10969195) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 158 72 72 30 80 135 0 = 1038262 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 158 72 72 30 80 55 1038262 = 7802586 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 158 72 72 30 55 0 7802586 = 10916429 := by decide +kernel
private theorem hTR_o7 : triRankFastB 158 214 72 72 30 = 10916429 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 318 0 0 = (1127301, 12409164) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 278 1127301 12409164 = (7474554, 111299688) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 238 7474554 111299688 = (15081893, 383541029) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 198 15081893 383541029 = (20657718, 791319506) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 158 20657718 791319506 = (24100778, 1178080426) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 118 24100778 1178080426 = (25467608, 1382767870) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 78 25467608 1382767870 = (25583514, 1403993351) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 40 38 25583514 1403993351 = (25583514, 1403993351) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 214 72 72 30 286 7 36 cML_o7 rIL_o7 1333 38 0 25583514 1403993351 = (25583514, 1403993351) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 214 72 72 30 286 7 = (25583514, 1403993351) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 286 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1401 1480 1 ⟨158, 214, 72, 72, 30, 7, 11106⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=163, D=220, w=74, t=74, u=32, g=8, A=5102
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 923, 954, 984, 1013, 1041, 1068, 1094, 1119, 1143, 1166, 1188, 1209, 1229, 1248, 1266, 1283, 1299, 1314, 1328, 1341, 1353, 1364, 1374, 1383, 1391, 1398, 1404, 1409, 1413, 1416, 1418]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413]
private theorem hMF_o8 : cFastB 74 74 32 294 74 74 = 1419 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1419 = 37 := by decide +kernel
private theorem hML_o8 : buildCMid 74 74 32 294 (nmin (220 + 1) 74) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1419 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 220 74 74 32 = (261096, 33377245, 12389850) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 163 74 74 32 80 141 0 = 1098640 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 163 74 74 32 80 61 1098640 = 8260306 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 163 74 74 32 61 0 8260306 = 12378354 := by decide +kernel
private theorem hTR_o8 : triRankFastB 163 220 74 74 32 = 12378354 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 328 0 0 = (1157051, 13892660) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 288 1157051 13892660 = (7807862, 122568425) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 248 7807862 122568425 = (16203103, 421540156) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 208 16203103 421540156 = (22446385, 876003436) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 168 22446385 876003436 = (26419365, 1321358256) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 128 26419365 1321358256 = (28154376, 1581482233) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 88 28154376 1581482233 = (28366502, 1620477279) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 48 28366502 1620477279 = (28366502, 1620477279) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 40 8 28366502 1620477279 = (28366502, 1620477279) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 220 74 74 32 294 8 37 cML_o8 rIL_o8 1419 8 0 28366502 1620477279 = (28366502, 1620477279) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 220 74 74 32 294 8 = (28366502, 1620477279) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 74 + 294 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1401 1480 1 ⟨163, 220, 74, 74, 32, 8, 5102⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=130, D=177, w=56, t=56, u=27, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838]
private theorem hMF_o9 : cFastB 56 56 27 233 56 56 = 840 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_o9 : buildCMid 56 56 27 233 (nmin (177 + 1) 56) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 840 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 177 56 56 27 = (126000, 12856130, 4563160) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 130 56 56 27 80 98 0 = 731491 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 130 56 56 27 80 18 731491 = 4631510 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 130 56 56 27 18 0 4631510 = 4765175 := by decide +kernel
private theorem hTR_o9 : triRankFastB 130 177 56 56 27 = 4765175 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 40 249 0 0 = (942851, 4728099) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 40 209 942851 4728099 = (5142551, 52906804) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 40 169 5142551 52906804 = (8883267, 193012896) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 40 129 8883267 193012896 = (11297387, 376476176) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 40 89 11297387 376476176 = (12377617, 499091846) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 40 49 12377617 499091846 = (12503289, 517382921) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 40 9 12503289 517382921 = (12503289, 517382921) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 177 56 56 27 233 1 28 cML_o9 rIL_o9 840 9 0 12503289 517382921 = (12503289, 517382921) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 177 56 56 27 233 1 = (12503289, 517382921) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1401 1480 1 ⟨130, 177, 56, 56, 27, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=64, D=87, w=27, t=27, u=13, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 132, 144, 155, 165, 174, 182, 189, 195, 200, 204, 207, 209]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 27 27 13 114 27 27 = 210 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 210 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 27 27 13 114 (nmin (87 + 1) 27) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 210 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 87 27 27 13 = (15645, 782495, 271670) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 64 27 27 13 80 8 0 = 287990 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 64 27 27 13 8 0 287990 = 295040 := by decide +kernel
private theorem hTR_h0 : triRankFastB 64 87 27 27 13 = 295040 := by
  apply triRankFastB_of_chunk
  rw [show 87 + 1 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 87 27 27 13 114 1 14 cML_h0 rIL_h0 210 40 101 0 0 = (324542, 2029388) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 87 27 27 13 114 1 14 cML_h0 rIL_h0 210 40 61 324542 2029388 = (682871, 12302791) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 87 27 27 13 114 1 14 cML_h0 rIL_h0 210 40 21 682871 12302791 = (741634, 15838349) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 87 27 27 13 114 1 14 cML_h0 rIL_h0 210 21 0 741634 15838349 = (741634, 15838349) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 87 27 27 13 114 1 = (741634, 15838349) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 27 + 114 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1401 1480 2 ⟨64, 87, 27, 27, 13, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=133, D=181, w=59, t=59, u=27, g=16, A=152
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem hMF_h1 : cFastB 59 59 27 240 59 59 = 924 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 59 59 27 240 (nmin (181 + 1) 59) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 924 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 181 59 59 27 = (140910, 14758744, 5357828) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 133 59 59 27 80 102 0 = 805099 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 133 59 59 27 80 22 805099 = 5188831 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 133 59 59 27 22 0 5188831 = 5426145 := by decide +kernel
private theorem hTR_h1 : triRankFastB 133 181 59 59 27 = 5426145 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 40 259 0 0 = (877401, 17563635) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 40 219 877401 17563635 = (4887897, 131055885) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 40 179 4887897 131055885 = (8214776, 335151126) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 40 139 8214776 335151126 = (10063256, 520804686) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 40 99 10063256 520804686 = (10522280, 583268342) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 40 59 10522280 583268342 = (10522996, 583392377) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 40 19 10522996 583392377 = (10522996, 583392377) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 181 59 59 27 240 16 30 cML_h1 rIL_h1 924 19 0 10522996 583392377 = (10522996, 583392377) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 181 59 59 27 240 16 = (10522996, 583392377) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 59 + 240 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1401 1480 2 ⟨133, 181, 59, 59, 27, 16, 152⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
