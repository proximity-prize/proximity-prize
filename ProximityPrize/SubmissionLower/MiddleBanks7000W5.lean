import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=40958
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
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 1561 1660 1 ⟨111, 151, 48, 48, 22, 0, 40958⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=119, D=162, w=51, t=51, u=24, g=1, A=35925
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
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 1561 1660 1 ⟨119, 162, 51, 51, 24, 1, 35925⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=127, D=173, w=55, t=54, u=24, g=2, A=53607
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 55 54 24 228 54 55 = 799 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 799 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 54 24 228 (nmin (173 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 799 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 173 55 54 24 = (117081, 11680834, 4132155) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 127 55 54 24 80 94 0 = 713413 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 127 55 54 24 80 14 713413 = 4255872 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 127 55 54 24 14 0 4255872 = 4321532 := by decide +kernel
private theorem hTR_o2 : triRankFastB 127 173 55 54 24 = 4321532 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 40 243 0 0 = (913101, 5493255) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 40 203 913101 5493255 = (4815144, 56823812) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 40 163 4815144 56823812 = (8139457, 193759529) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 40 123 8139457 193759529 = (10194117, 357974009) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 40 83 10194117 357974009 = (10994107, 451400018) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 40 43 10994107 451400018 = (11044927, 458935447) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 40 3 11044927 458935447 = (11044927, 458935447) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 173 55 54 24 228 2 28 cML_o2 rIL_o2 799 3 0 11044927 458935447 = (11044927, 458935447) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 173 55 54 24 228 2 = (11044927, 458935447) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 1561 1660 1 ⟨127, 173, 55, 54, 24, 2, 53607⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=142, D=193, w=62, t=62, u=29, g=3, A=1250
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
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 1561 1660 1 ⟨142, 193, 62, 62, 29, 3, 1250⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=149, D=203, w=64, t=64, u=30, g=4, A=1472
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 30 267 64 64 = 1085 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 30 267 (nmin (203 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1085 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 203 64 64 30 = (186620, 21829115, 7720550) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 149 64 64 30 80 124 0 = 806915 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 149 64 64 30 80 44 806915 = 6375069 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 149 64 64 30 44 0 6375069 = 8079919 := by decide +kernel
private theorem hTR_o4 : triRankFastB 149 203 64 64 30 = 8079919 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 291 0 0 = (1079701, 8647749) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 251 1079701 8647749 = (6699461, 83808394) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 211 6699461 83808394 = (12535959, 297869226) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 171 12535959 297869226 = (16682979, 608386366) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 131 16682979 608386366 = (19093999, 882633106) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 91 19093999 882633106 = (19871814, 999242866) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 51 19871814 999242866 = (19896446, 1003738699) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 40 11 19896446 1003738699 = (19896446, 1003738699) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 203 64 64 30 267 4 32 cML_o4 rIL_o4 1085 11 0 19896446 1003738699 = (19896446, 1003738699) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 203 64 64 30 267 4 = (19896446, 1003738699) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 267 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 1561 1660 1 ⟨149, 203, 64, 64, 30, 4, 1472⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=155, D=211, w=67, t=67, u=32, g=5, A=1523
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180]
private theorem hMF_o5 : cFastB 67 67 32 278 67 67 = 1188 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 67 32 278 (nmin (211 + 1) 67) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1188 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 211 67 67 32 = (212058, 25806132, 9192810) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 155 67 67 32 80 132 0 = 856995 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 155 67 67 32 80 52 856995 = 6883465 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 155 67 67 32 52 0 6883465 = 9547103 := by decide +kernel
private theorem hTR_o5 : triRankFastB 155 211 67 67 32 = 9547103 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 305 0 0 = (1121351, 10101173) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 265 1121351 10101173 = (7217141, 95182047) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 225 7217141 95182047 = (13958222, 337313924) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 185 13958222 337313924 = (18864782, 699482204) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 145 18864782 699482204 = (21870542, 1038850484) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 105 21870542 1038850484 = (23031618, 1212934964) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 65 23031618 1212934964 = (23117132, 1228544314) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 40 25 23117132 1228544314 = (23117132, 1228544314) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 211 67 67 32 278 5 34 cML_o5 rIL_o5 1188 25 0 23117132 1228544314 = (23117132, 1228544314) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 211 67 67 32 278 5 = (23117132, 1228544314) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 1561 1660 1 ⟨155, 211, 67, 67, 32, 5, 1523⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=160, D=217, w=70, t=70, u=33, g=6, A=1690
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269]
private theorem hMF_o6 : cFastB 70 70 33 287 70 70 = 1292 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 70 70 33 287 (nmin (217 + 1) 70) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1292 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 217 70 70 33 = (236436, 29651077, 10699001) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 160 70 70 33 80 138 0 = 940595 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 160 70 70 33 80 58 940595 = 7447035 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 160 70 70 33 58 0 7447035 = 11010645 := by decide +kernel
private theorem hTR_o6 : triRankFastB 160 217 70 70 33 = 11010645 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 317 0 0 = (1151101, 11519219) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 277 1151101 11519219 = (7616090, 105978376) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 237 7616090 105978376 = (15222395, 373767557) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 197 15222395 373767557 = (20853100, 783200499) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 157 20853100 783200499 = (24416620, 1182104019) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 117 24416620 1182104019 = (25946519, 1410825539) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 77 25946519 1410825539 = (26119687, 1442469786) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 40 37 26119687 1442469786 = (26119687, 1442469786) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 217 70 70 33 287 6 35 cML_o6 rIL_o6 1292 37 0 26119687 1442469786 = (26119687, 1442469786) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 217 70 70 33 287 6 = (26119687, 1442469786) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 70 + 287 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 1561 1660 1 ⟨160, 217, 70, 70, 33, 6, 1690⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=167, D=227, w=72, t=72, u=34, g=7, A=1798
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360]
private theorem hMF_o7 : cFastB 72 72 34 299 72 72 = 1365 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 34 299 (nmin (227 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1365 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 227 72 72 34 = (262080, 34307455, 12207230) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 167 72 72 34 80 148 0 = 915951 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 167 72 72 34 80 68 915951 = 7532110 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 167 72 72 34 68 0 7532110 = 12735180 := by decide +kernel
private theorem hTR_o7 : triRankFastB 167 227 72 72 34 = 12735180 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 331 0 0 = (1204651, 13257921) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 291 1204651 13257921 = (8114281, 119751965) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 251 8114281 119751965 = (16641673, 420697935) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 211 16641673 420697935 = (23090679, 889474085) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 171 23090679 889474085 = (27355739, 1367481465) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 131 27355739 1367481465 = (29445798, 1681551026) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 91 29445798 1681551026 = (29827608, 1752112314) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 51 29827608 1752112314 = (29827613, 1752113444) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 40 11 29827613 1752113444 = (29827613, 1752113444) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 227 72 72 34 299 7 36 cML_o7 rIL_o7 1365 11 0 29827613 1752113444 = (29827613, 1752113444) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 227 72 72 34 299 7 = (29827613, 1752113444) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 299 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 1561 1660 1 ⟨167, 227, 72, 72, 34, 7, 1798⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=170, D=231, w=75, t=75, u=34, g=8, A=2171
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452]
private theorem hMF_o8 : cFastB 75 75 34 306 75 75 = 1470 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 75 34 306 (nmin (231 + 1) 75) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1470 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 231 75 75 34 = (285915, 38201135, 13827730) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 170 75 75 34 80 152 0 = 998151 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 170 75 75 34 80 72 998151 = 8035960 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 170 75 75 34 72 0 8035960 = 14090150 := by decide +kernel
private theorem hTR_o8 : triRankFastB 170 231 75 75 34 = 14090150 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 341 0 0 = (1222501, 14676289) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 301 1222501 14676289 = (8355481, 130216630) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 261 8355481 130216630 = (17730358, 454942892) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 221 17730358 454942892 = (24893299, 967536307) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 181 24893299 967536307 = (29704539, 1501613087) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 141 29704539 1501613087 = (32168789, 1869899997) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 101 32168789 1869899997 = (32700469, 1968170971) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 61 32700469 1968170971 = (32701515, 1968403511) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 40 21 32701515 1968403511 = (32701515, 1968403511) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 231 75 75 34 306 8 38 cML_o8 rIL_o8 1470 21 0 32701515 1968403511 = (32701515, 1968403511) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 231 75 75 34 306 8 = (32701515, 1968403511) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 306 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 1561 1660 1 ⟨170, 231, 75, 75, 34, 8, 2171⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=136, D=185, w=59, t=59, u=25, g=1, A=781
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897]
private theorem hMF_o9 : cFastB 59 59 25 244 59 59 = 910 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 59 59 25 244 (nmin (185 + 1) 59) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 910 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 185 59 59 25 = (142415, 15202005, 5379660) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 136 59 59 25 80 106 0 = 763352 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 136 59 59 25 80 26 763352 = 5249208 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 136 59 59 25 26 0 5249208 = 5633319 := by decide +kernel
private theorem hTR_o9 : triRankFastB 136 185 59 59 25 = 5633319 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 40 263 0 0 = (990451, 4964811) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 40 223 990451 4964811 = (5639272, 56047764) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 40 183 5639272 56047764 = (10024011, 209702757) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 40 143 10024011 209702757 = (12987771, 426623297) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 40 103 12987771 426623297 = (14497807, 594847435) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 40 63 14497807 594847435 = (14794657, 637961487) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 40 23 14794657 637961487 = (14794670, 637963868) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 185 59 59 25 244 1 30 cML_o9 rIL_o9 910 23 0 14794670 637963868 = (14794670, 637963868) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 185 59 59 25 244 1 = (14794670, 637963868) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 1561 1660 1 ⟨136, 185, 59, 59, 25, 1, 781⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=58, D=79, w=24, t=24, u=11, g=1, A=87
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem hMF_h0 : cFastB 24 24 11 103 24 24 = 168 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 24 24 11 103 (nmin (79 + 1) 24) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 168 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 79 24 24 11 = (11424, 517426, 175740) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 58 24 24 11 80 0 0 = 195722 := by decide +kernel
private theorem hTR_h0 : triRankFastB 58 79 24 24 11 = 195722 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 79 24 24 11 103 1 12 cML_h0 rIL_h0 168 40 87 0 0 = (251719, 1763672) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 79 24 24 11 103 1 12 cML_h0 rIL_h0 168 40 47 251719 1763672 = (471560, 8605443) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 79 24 24 11 103 1 12 cML_h0 rIL_h0 168 40 7 471560 8605443 = (488027, 9602955) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 79 24 24 11 103 1 12 cML_h0 rIL_h0 168 7 0 488027 9602955 = (488027, 9602955) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 79 24 24 11 103 1 = (488027, 9602955) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 24 + 103 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 1561 1660 2 ⟨58, 79, 24, 24, 11, 1, 87⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=133, D=181, w=58, t=58, u=27, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893]
private theorem hMF_h1 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 896 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 181 58 58 27 = (137088, 14326816, 5132330) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 133 58 58 27 80 102 0 = 770563 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 133 58 58 27 80 22 770563 = 5057507 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 133 58 58 27 22 0 5057507 = 5294821 := by decide +kernel
private theorem hTR_h1 : triRankFastB 133 181 58 58 27 = 5294821 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 40 257 0 0 = (865501, 19056959) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 40 217 865501 19056959 = (4729987, 138361202) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 40 177 4729987 138361202 = (7850187, 340531482) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 40 137 7850187 340531482 = (9536787, 515632961) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 40 97 9536787 515632961 = (9902077, 566364125) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 40 57 9902077 566364125 = (9902080, 566364666) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 40 17 9902080 566364666 = (9902080, 566364666) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 181 58 58 27 239 18 29 cML_h1 rIL_h1 896 17 0 9902080 566364666 = (9902080, 566364666) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 181 58 58 27 239 18 = (9902080, 566364666) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 1561 1660 2 ⟨133, 181, 58, 58, 27, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
