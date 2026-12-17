import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=48398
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
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 1781 1940 1 ⟨111, 151, 48, 48, 22, 0, 48398⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=121, D=164, w=52, t=51, u=24, g=1, A=175521
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 51 24 216 51 52 = 724 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 724 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 51 24 216 (nmin (164 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 724 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 164 52 51 24 = (100662, 9517196, 3373724) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 52 51 24 80 85 0 = 699859 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 52 51 24 80 5 699859 = 3562630 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 52 51 24 5 0 3562630 = 3566760 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 164 52 51 24 = 3566760 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 164 52 51 24 216 1 26 cML_o1 rIL_o1 724 40 228 0 0 = (865501, 4343442) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 164 52 51 24 216 1 26 cML_o1 rIL_o1 724 40 188 865501 4343442 = (4305030, 47703062) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 164 52 51 24 216 1 26 cML_o1 rIL_o1 724 40 148 4305030 47703062 = (7083089, 163283184) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 164 52 51 24 216 1 26 cML_o1 rIL_o1 724 40 108 7083089 163283184 = (8707649, 293636544) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 164 52 51 24 216 1 26 cML_o1 rIL_o1 724 40 68 8707649 293636544 = (9224899, 353625587) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 164 52 51 24 216 1 26 cML_o1 rIL_o1 724 40 28 9224899 353625587 = (9236218, 355294981) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 164 52 51 24 216 1 26 cML_o1 rIL_o1 724 28 0 9236218 355294981 = (9236218, 355294981) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 164 52 51 24 216 1 = (9236218, 355294981) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 1781 1940 1 ⟨121, 164, 52, 51, 24, 1, 175521⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=128, D=174, w=56, t=56, u=25, g=2, A=64324
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 25 230 56 56 = 832 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 25 230 (nmin (174 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 832 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 56 56 25 = (122304, 12293840, 4405609) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 56 56 25 80 95 0 = 752602 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 56 56 25 80 15 752602 = 4471364 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 56 56 25 15 0 4471364 = 4551264 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 56 56 25 = 4551264 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 246 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 206 919051 5528794 = (4959400, 57362380) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 166 4959400 57362380 = (8476444, 198161721) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 126 8476444 198161721 = (10674444, 371092041) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 86 10674444 371092041 = (11562110, 473813444) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 46 11562110 473813444 = (11629424, 483732623) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 6 11629424 483732623 = (11629424, 483732623) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 6 0 11629424 483732623 = (11629424, 483732623) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 56 56 25 230 2 = (11629424, 483732623) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 1781 1940 1 ⟨128, 174, 56, 56, 25, 2, 64324⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=145, D=197, w=63, t=63, u=29, g=3, A=1698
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
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 1781 1940 1 ⟨145, 197, 63, 63, 29, 3, 1698⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=153, D=208, w=67, t=67, u=31, g=4, A=1715
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 31 275 67 67 = 1184 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 31 275 (nmin (208 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1184 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 208 67 67 31 = (207792, 24972928, 8988368) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 67 67 31 80 129 0 = 887115 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 67 67 31 80 49 887115 = 6936880 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 67 67 31 49 0 6936880 = 9228563 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 208 67 67 31 = 9228563 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 302 0 0 = (1109451, 8884944) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 262 1109451 8884944 = (7125403, 86532495) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 222 7125403 86532495 = (13790534, 313587954) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 182 13790534 313587954 = (18642649, 660818041) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 142 18642649 660818041 = (21600369, 987974081) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 102 21600369 987974081 = (22727745, 1154300330) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 62 22727745 1154300330 = (22807359, 1168636418) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 40 22 22807359 1168636418 = (22807359, 1168636418) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 208 67 67 31 275 4 34 cML_o4 rIL_o4 1184 22 0 22807359 1168636418 = (22807359, 1168636418) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 208 67 67 31 275 4 = (22807359, 1168636418) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 275 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 1781 1940 1 ⟨153, 208, 67, 67, 31, 4, 1715⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=160, D=217, w=70, t=70, u=33, g=5, A=1969
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287]
private theorem hMF_o5 : cFastB 70 70 33 287 70 70 = 1292 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 70 70 33 287 (nmin (217 + 1) 70) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1292 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 217 70 70 33 = (236436, 29651077, 10699001) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 160 70 70 33 80 138 0 = 940595 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 160 70 70 33 80 58 940595 = 7447035 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 160 70 70 33 58 0 7447035 = 11010645 := by decide +kernel
private theorem hTR_o5 : triRankFastB 160 217 70 70 33 = 11010645 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 317 0 0 = (1157051, 10421507) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 277 1157051 10421507 = (7661190, 98664667) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 237 7661190 98664667 = (15361552, 355975502) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 197 15361552 355975502 = (21105098, 760961704) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 157 21105098 760961704 = (24781538, 1164444344) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 117 24781538 1164444344 = (26418568, 1405751084) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 77 26418568 1405751084 = (26632547, 1444436253) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 40 37 26632547 1444436253 = (26632547, 1444436253) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 217 70 70 33 287 5 35 cML_o5 rIL_o5 1292 37 0 26632547 1444436253 = (26632547, 1444436253) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 217 70 70 33 287 5 = (26632547, 1444436253) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 70 + 287 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 1781 1940 1 ⟨160, 217, 70, 70, 33, 5, 1969⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=167, D=227, w=73, t=73, u=33, g=6, A=2218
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
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 1781 1940 1 ⟨167, 227, 73, 73, 33, 6, 2218⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=174, D=237, w=75, t=75, u=35, g=7, A=2594
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437]
private theorem hMF_o7 : cFastB 75 75 35 312 75 75 = 1476 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 75 75 35 312 (nmin (237 + 1) 75) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1476 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 237 75 75 35 = (295938, 40434528, 14352780) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 174 75 75 35 80 158 0 = 928971 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 174 75 75 35 80 78 928971 = 7782371 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 174 75 75 35 78 0 7782371 = 14944415 := by decide +kernel
private theorem hTR_o7 : triRankFastB 174 237 75 75 35 = 14944415 := by
  apply triRankFastB_of_chunk
  rw [show 237 + 1 = 80 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 158 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 347 0 0 = (1264151, 13910811) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 307 1264151 13910811 = (8677371, 126305948) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 267 8677371 126305948 = (18545616, 451572743) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 227 18545616 451572743 = (26217332, 984461004) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 187 26217332 984461004 = (31528132, 1563097524) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 147 31528132 1563097524 = (34477956, 1998739397) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 107 34477956 1998739397 = (35319806, 2153549946) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 67 35319806 2153549946 = (35336970, 2157296253) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 40 27 35336970 2157296253 = (35336970, 2157296253) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 237 75 75 35 312 7 38 cML_o7 rIL_o7 1476 27 0 35336970 2157296253 = (35336970, 2157296253) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 237 75 75 35 312 7 = (35336970, 2157296253) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 75 + 312 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 1781 1940 1 ⟨174, 237, 75, 75, 35, 7, 2594⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=174, D=235, w=79, t=79, u=35, g=8, A=96000
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1025, 1059, 1092, 1124, 1155, 1185, 1214, 1242, 1269, 1295, 1320, 1344, 1367, 1389, 1410, 1430, 1449, 1467, 1484, 1500, 1515, 1529, 1542, 1554, 1565, 1575, 1584, 1592, 1599, 1605, 1610, 1614, 1617, 1619]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614]
private theorem hMF_o8 : cFastB 79 79 35 314 79 79 = 1620 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1620 = 40 := by decide +kernel
private theorem hML_o8 : buildCMid 79 79 35 314 (nmin (235 + 1) 79) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1620 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 235 79 79 35 = (318330, 43466760, 16169940) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 174 79 79 35 80 156 0 = 1174503 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 174 79 79 35 80 76 1174503 = 8961591 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 174 79 79 35 76 0 8961591 = 16090026 := by decide +kernel
private theorem hTR_o8 : triRankFastB 174 235 79 79 35 = 16090026 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 353 0 0 = (1246301, 14961245) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 313 1246301 14961245 = (8606471, 133043274) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 273 8606471 133043274 = (19264156, 471573259) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 233 19264156 471573259 = (27567541, 1030393360) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 193 27567541 1030393360 = (33281741, 1640381560) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 153 33281741 1640381560 = (36405711, 2094793118) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 113 36405711 2094793118 = (37264111, 2250860734) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 73 37264111 2250860734 = (37279161, 2254124597) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 40 33 37279161 2254124597 = (37279161, 2254124597) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 235 79 79 35 314 8 40 cML_o8 rIL_o8 1620 33 0 37279161 2254124597 = (37279161, 2254124597) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 235 79 79 35 314 8 = (37279161, 2254124597) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 79 + 314 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 1781 1940 1 ⟨174, 235, 79, 79, 35, 8, 96000⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=150, D=204, w=65, t=65, u=31, g=1, A=558
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1120 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 150 65 65 31 80 125 0 = 845818 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 150 65 65 31 80 45 845818 = 6601194 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 150 65 65 31 45 0 6601194 = 8424939 := by decide +kernel
private theorem hTR_o9 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 294 0 0 = (1103501, 5527002) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 254 1103501 5527002 = (6958991, 63475358) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 214 6958991 63475358 = (13335594, 251695613) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 174 13335594 251695613 = (18030528, 562286960) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 134 18030528 562286960 = (20933568, 867671600) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 94 20933568 867671600 = (22095698, 1032893213) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 54 22095698 1032893213 = (22194720, 1050167122) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 14 22194720 1050167122 = (22194720, 1050167122) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 14 0 22194720 1050167122 = (22194720, 1050167122) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 204 65 65 31 269 1 = (22194720, 1050167122) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 1781 1940 1 ⟨150, 204, 65, 65, 31, 1, 558⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=53, D=72, w=22, t=22, u=10, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_h0 : cFastB 22 22 10 94 22 22 = 143 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 22 22 10 94 (nmin (72 + 1) 22) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 143 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 72 22 22 10 = (8866, 366223, 124784) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 53 22 22 10 73 0 0 = 139355 := by decide +kernel
private theorem hTR_h0 : triRankFastB 53 72 22 22 10 = 139355 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 40 76 0 0 = (200585, 1525421) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 40 36 200585 1525421 = (340528, 6013770) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 36 0 340528 6013770 = (343696, 6205818) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 72 22 22 10 94 1 = (343696, 6205818) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 22 + 94 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 1781 1940 2 ⟨53, 72, 22, 22, 10, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=139, D=189, w=61, t=61, u=29, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969]
private theorem hMF_h1 : cFastB 61 61 29 250 61 61 = 990 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_h1 : buildCMid 61 61 29 250 (nmin (189 + 1) 61) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 990 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 189 61 61 29 = (157905, 17248110, 6224845) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 139 61 61 29 80 110 0 = 821700 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 139 61 61 29 80 30 821700 = 5789815 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 139 61 61 29 30 0 5789815 = 6371375 := by decide +kernel
private theorem hTR_h1 : triRankFastB 139 189 61 61 29 = 6371375 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 40 271 0 0 = (913101, 20102871) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 40 231 913101 20102871 = (5288406, 149919472) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 40 191 5288406 149919472 = (9110241, 386756084) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 40 151 9110241 386756084 = (11348081, 613331464) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 40 111 11348081 613331464 = (12045631, 709601346) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 40 71 12045631 709601346 = (12055177, 711252795) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 40 31 12055177 711252795 = (12055177, 711252795) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 189 61 61 29 250 18 31 cML_h1 rIL_h1 990 31 0 12055177 711252795 = (12055177, 711252795) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 189 61 61 29 250 18 = (12055177, 711252795) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 61 + 250 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 1781 1940 2 ⟨139, 189, 61, 61, 29, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
