import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=44126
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
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 1661 1780 1 ⟨111, 151, 48, 48, 22, 0, 44126⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=119, D=162, w=52, t=51, u=24, g=1, A=96587
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 51 24 214 51 52 = 724 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 724 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 51 24 214 (nmin (162 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 724 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 52 51 24 = (99214, 9280448, 3323928) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 52 51 24 80 83 0 = 699859 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 52 51 24 80 3 699859 = 3428697 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 52 51 24 3 0 3428697 = 3429872 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 52 51 24 = 3429872 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 52 51 24 214 1 26 cML_o1 rIL_o1 724 40 226 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 52 51 24 214 1 26 cML_o1 rIL_o1 724 40 186 853601 4284264 = (4238986, 46954650) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 52 51 24 214 1 26 cML_o1 rIL_o1 724 40 146 4238986 46954650 = (6959125, 160037930) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 52 51 24 214 1 26 cML_o1 rIL_o1 724 40 106 6959125 160037930 = (8525765, 285587450) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 52 51 24 214 1 26 cML_o1 rIL_o1 724 40 66 8525765 285587450 = (8996344, 339977973) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 52 51 24 214 1 26 cML_o1 rIL_o1 724 40 26 8996344 339977973 = (9003514, 341034933) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 52 51 24 214 1 26 cML_o1 rIL_o1 724 26 0 9003514 341034933 = (9003514, 341034933) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 52 51 24 214 1 = (9003514, 341034933) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 1661 1780 1 ⟨119, 162, 52, 51, 24, 1, 96587⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=130, D=176, w=56, t=56, u=24, g=2, A=44126
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822, 824]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 24 232 56 56 = 825 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 825 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 24 232 (nmin (176 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 825 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 176 56 56 24 = (122925, 12479500, 4411900) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 56 56 24 80 97 0 = 746344 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 56 56 24 80 17 746344 = 4566702 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 56 56 24 17 0 4566702 = 4681044 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 176 56 56 24 = 4681044 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 40 248 0 0 = (930951, 5599872) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 40 208 930951 5599872 = (5002918, 58162791) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 40 168 5002918 58162791 = (8551177, 200893750) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 40 128 8551177 200893750 = (10791517, 377687510) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 40 88 10791517 377687510 = (11727768, 486436888) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 40 48 11727768 486436888 = (11809304, 498500057) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 40 8 11809304 498500057 = (11809304, 498500057) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 176 56 56 24 232 2 28 cML_o2 rIL_o2 825 8 0 11809304 498500057 = (11809304, 498500057) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 176 56 56 24 232 2 = (11809304, 498500057) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 232 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 1661 1780 1 ⟨130, 176, 56, 56, 24, 2, 44126⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=144, D=195, w=63, t=63, u=29, g=3, A=1394
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 258 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 258 (nmin (195 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 195 63 63 29 = (172725, 19468225, 7020160) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 63 63 29 80 116 0 = 862765 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 63 63 29 80 36 862765 = 6270399 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 63 63 29 36 0 6270399 = 7257455 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 195 63 63 29 = 7257455 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 281 0 0 = (1038051, 7277625) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 241 1038051 7277625 = (6333351, 73208097) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 201 6333351 73208097 = (11712661, 264332199) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 161 11712661 264332199 = (15460301, 539988659) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 121 15460301 539988659 = (17528182, 771928853) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 81 17528182 771928853 = (18084172, 853933455) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 41 18084172 853933455 = (18089982, 854985787) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 40 1 18089982 854985787 = (18089982, 854985787) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 195 63 63 29 258 3 32 cML_o3 rIL_o3 1050 1 0 18089982 854985787 = (18089982, 854985787) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 195 63 63 29 258 3 = (18089982, 854985787) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 258 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 1661 1780 1 ⟨144, 195, 63, 63, 29, 3, 1394⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=150, D=204, w=65, t=65, u=30, g=4, A=1656
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1116 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 65 65 30 = (192510, 22659450, 8078910) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 65 65 30 80 125 0 = 842564 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 65 65 30 80 45 842564 = 6576940 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 65 65 30 45 0 6576940 = 8395095 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 65 65 30 = 8395095 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 294 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 254 1085651 8695188 = (6812301, 84378757) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 214 6812301 84378757 = (12878488, 301617247) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 174 12878488 301617247 = (17215568, 621671807) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 134 17215568 621671807 = (19767048, 909252767) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 94 19767048 909252767 = (20626883, 1037448203) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 54 20626883 1037448203 = (20661248, 1043689687) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 40 14 20661248 1043689687 = (20661248, 1043689687) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 65 65 30 269 4 33 cML_o4 rIL_o4 1116 14 0 20661248 1043689687 = (20661248, 1043689687) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 65 65 30 269 4 = (20661248, 1043689687) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 1661 1780 1 ⟨150, 204, 65, 65, 30, 4, 1656⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=158, D=215, w=68, t=68, u=32, g=5, A=1701
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215]
private theorem hMF_o5 : cFastB 68 68 32 283 68 68 = 1221 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 68 68 32 283 (nmin (215 + 1) 68) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1221 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 215 68 68 32 = (222222, 27541690, 9772114) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 158 68 68 32 80 136 0 = 861009 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 158 68 68 32 80 56 861009 = 6999929 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 158 68 68 32 56 0 6999929 = 10209842 := by decide +kernel
private theorem hTR_o5 : triRankFastB 158 215 68 68 32 = 10209842 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 311 0 0 = (1145151, 10314729) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 271 1145151 10314729 = (7450957, 97455471) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 231 7450957 97455471 = (14593288, 348112362) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 191 14593288 348112362 = (19861103, 731417214) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 151 19861103 731417214 = (23175323, 1102447994) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 111 23175323 1102447994 = (24571618, 1311003615) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 71 24571618 1311003615 = (24717068, 1337516237) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 40 31 24717068 1337516237 = (24717068, 1337516237) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 215 68 68 32 283 5 34 cML_o5 rIL_o5 1221 31 0 24717068 1337516237 = (24717068, 1337516237) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 215 68 68 32 283 5 = (24717068, 1337516237) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 1661 1780 1 ⟨158, 215, 68, 68, 32, 5, 1701⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=164, D=223, w=71, t=71, u=33, g=6, A=1828
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306]
private theorem hMF_o6 : cFastB 71 71 33 294 71 71 = 1326 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 71 71 33 294 (nmin (223 + 1) 71) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1326 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 223 71 71 33 = (249951, 32158373, 11468132) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 164 71 71 33 80 144 0 = 909132 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 164 71 71 33 80 64 909132 = 7422746 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 164 71 71 33 64 0 7422746 = 11915331 := by decide +kernel
private theorem hTR_o6 : triRankFastB 164 223 71 71 33 = 11915331 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 325 0 0 = (1186801, 11875253) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 285 1186801 11875253 = (7928159, 109622072) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 245 7928159 109622072 = (16070670, 389989598) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 205 16070670 389989598 = (22199200, 829375930) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 165 22199200 829375930 = (26206200, 1274257550) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 125 26206200 1274257550 = (28106030, 1557375667) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 85 28106030 1557375667 = (28415673, 1614064118) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 45 28415673 1614064118 = (28415673, 1614064118) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 40 5 28415673 1614064118 = (28415673, 1614064118) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 223 71 71 33 294 6 36 cML_o6 rIL_o6 1326 5 0 28415673 1614064118 = (28415673, 1614064118) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 223 71 71 33 294 6 = (28415673, 1614064118) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 1661 1780 1 ⟨164, 223, 71, 71, 33, 6, 1828⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=171, D=233, w=73, t=73, u=34, g=7, A=2214
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398]
private theorem hMF_o7 : cFastB 73 73 34 306 73 73 = 1400 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 73 73 34 306 (nmin (233 + 1) 73) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1400 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 233 73 73 34 = (276500, 37093700, 13053250) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 171 73 73 34 80 154 0 = 884420 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 171 73 73 34 80 74 884420 = 7473225 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 171 73 73 34 74 0 7473225 = 13741025 := by decide +kernel
private theorem hTR_o7 : triRankFastB 171 233 73 73 34 = 13741025 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 339 0 0 = (1240351, 13649655) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 299 1240351 13649655 = (8421861, 123660339) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 259 8421861 123660339 = (17521740, 437868911) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 219 17521740 437868911 = (24504841, 938321941) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 179 24504841 938321941 = (29248081, 1465418901) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 139 29248081 1465418901 = (31753652, 1840375321) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 99 31753652 1840375321 = (32351422, 1951068996) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 59 32351422 1951068996 = (32354640, 1951780453) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 40 19 32354640 1951780453 = (32354640, 1951780453) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 233 73 73 34 306 7 37 cML_o7 rIL_o7 1400 19 0 32354640 1951780453 = (32354640, 1951780453) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 233 73 73 34 306 7 = (32354640, 1951780453) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 73 + 306 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 1661 1780 1 ⟨171, 233, 73, 73, 34, 7, 2214⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=172, D=233, w=77, t=77, u=36, g=8, A=3139
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532]
private theorem hMF_o8 : cFastB 77 77 36 310 77 77 = 1554 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_o8 : buildCMid 77 77 36 310 (nmin (233 + 1) 77) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1554 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 233 77 77 36 = (303807, 41039068, 15110393) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 172 77 77 36 80 154 0 = 1091144 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 172 77 77 36 80 74 1091144 = 8545379 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 172 77 77 36 74 0 8545379 = 15162250 := by decide +kernel
private theorem hTR_o8 : triRankFastB 172 233 77 77 36 = 15162250 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 347 0 0 = (1234401, 14818767) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 307 1234401 14818767 = (8504178, 131650982) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 267 8504178 131650982 = (18582663, 464303385) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 227 18582663 464303385 = (26361301, 1003020979) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 187 26361301 1003020979 = (31654701, 1578446719) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 147 31654701 1578446719 = (34464795, 1992318871) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 107 34464795 1992318871 = (35159635, 2119591009) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 67 35159635 2119591009 = (35165345, 2120841689) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 40 27 35165345 2120841689 = (35165345, 2120841689) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 233 77 77 36 310 8 39 cML_o8 rIL_o8 1554 27 0 35165345 2120841689 = (35165345, 2120841689) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 233 77 77 36 310 8 = (35165345, 2120841689) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 77 + 310 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 1661 1780 1 ⟨172, 233, 77, 77, 36, 8, 3139⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=136, D=185, w=59, t=59, u=26, g=1, A=785
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897]
private theorem hMF_o9 : cFastB 59 59 26 244 59 59 = 918 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 59 59 26 244 (nmin (185 + 1) 59) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 918 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 185 59 59 26 = (143667, 15336261, 5449104) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 136 59 59 26 80 106 0 = 769962 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 136 59 59 26 80 26 769962 = 5297916 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 136 59 59 26 26 0 5297916 = 5682027 := by decide +kernel
private theorem hTR_o9 : triRankFastB 136 185 59 59 26 = 5682027 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 40 263 0 0 = (990451, 4964811) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 40 223 990451 4964811 = (5669970, 56066592) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 40 183 5669970 56066592 = (10099617, 210477183) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 40 143 10099617 210477183 = (13095857, 429206283) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 40 103 13095857 429206283 = (14625573, 599322158) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 40 63 14625573 599322158 = (14929303, 643374146) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 40 23 14929303 643374146 = (14929324, 643377982) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 185 59 59 26 244 1 30 cML_o9 rIL_o9 918 23 0 14929324 643377982 = (14929324, 643377982) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 185 59 59 26 244 1 = (14929324, 643377982) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 1661 1780 1 ⟨136, 185, 59, 59, 26, 1, 785⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=55, D=75, w=23, t=23, u=11, g=1, A=87
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_h0 : cFastB 23 23 11 98 23 23 = 156 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 23 23 11 98 (nmin (75 + 1) 23) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 156 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 75 23 23 11 = (10062, 433160, 148564) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 55 23 23 11 76 0 0 = 163094 := by decide +kernel
private theorem hTR_h0 : triRankFastB 55 75 23 23 11 = 163094 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 81 0 0 = (224471, 1633498) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 41 224471 1633498 = (399926, 7170121) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 1 399926 7170121 = (407458, 7624771) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 1 0 407458 7624771 = (407458, 7624771) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 75 23 23 11 98 1 = (407458, 7624771) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 1661 1780 2 ⟨55, 75, 23, 23, 11, 1, 87⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=136, D=185, w=59, t=59, u=27, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893]
private theorem hMF_h1 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 924 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_h1 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 40 263 0 0 = (889301, 19579915) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 40 223 889301 19579915 = (4957484, 143572675) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 40 183 4957484 143572675 = (8339204, 359738795) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 40 143 8339204 359738795 = (10242524, 555936915) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 40 103 10242524 555936915 = (10739744, 625049488) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 40 63 10739744 625049488 = (10740945, 625260826) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 40 23 10740945 625260826 = (10740945, 625260826) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 185 59 59 27 244 18 30 cML_h1 rIL_h1 924 23 0 10740945 625260826 = (10740945, 625260826) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 185 59 59 27 244 18 = (10740945, 625260826) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 1661 1780 2 ⟨136, 185, 59, 59, 27, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
