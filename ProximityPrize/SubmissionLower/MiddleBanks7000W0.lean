import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win0.o0: S=113, D=154, w=49, t=49, u=22, g=0, A=27175
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 203 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 203 (nmin (154 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 154 49 49 22 = (84042, 7465570, 2649002) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 113 49 49 22 80 75 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 113 49 49 22 75 0 650884 = 2759665 := by decide +kernel
private theorem hTR_o0 : triRankFastB 113 154 49 49 22 = 2759665 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 212 0 0 = (811951, 3265190) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 172 811951 3265190 = (3745393, 38952240) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 132 3745393 38952240 = (5979868, 132976098) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 92 5979868 132976098 = (7186674, 230061522) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 52 7186674 230061522 = (7464464, 261857759) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 12 7464464 261857759 = (7464677, 261889448) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 12 0 7464677 261889448 = (7464677, 261889448) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 154 49 49 22 203 0 = (7464677, 261889448) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1058 1200 1 ⟨113, 154, 49, 49, 22, 0, 27175⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win0.o1: S=119, D=162, w=51, t=51, u=24, g=1, A=16540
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
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1058 1200 1 ⟨119, 162, 51, 51, 24, 1, 16540⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win0.o2: S=123, D=167, w=54, t=54, u=25, g=2, A=36078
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
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1058 1200 1 ⟨123, 167, 54, 54, 25, 2, 36078⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win0.o3: S=129, D=175, w=56, t=56, u=25, g=3, A=23958
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_o3 : cFastB 56 56 25 231 56 56 = 832 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 56 56 25 231 (nmin (175 + 1) 56) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 832 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 175 56 56 25 = (123136, 12439440, 4436380) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 129 56 56 25 80 96 0 = 752602 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 129 56 56 25 80 16 752602 = 4539212 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 129 56 56 25 16 0 4539212 = 4635296 := by decide +kernel
private theorem hTR_o3 : triRankFastB 129 175 56 56 25 = 4635296 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 40 247 0 0 = (919051, 6447845) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 40 207 919051 6447845 = (4950223, 63312865) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 40 167 4950223 63312865 = (8422641, 210387251) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 40 127 8422641 210387251 = (10572441, 384797931) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 40 87 10572441 384797931 = (11414507, 484216468) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 40 47 11414507 484216468 = (11469901, 492508927) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 40 7 11469901 492508927 = (11469901, 492508927) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 175 56 56 25 231 3 28 cML_o3 rIL_o3 832 7 0 11469901 492508927 = (11469901, 492508927) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 175 56 56 25 231 3 = (11469901, 492508927) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1058 1200 1 ⟨129, 175, 56, 56, 25, 3, 23958⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win0.o4: S=133, D=181, w=58, t=58, u=26, g=4, A=28838
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870]
private theorem hMF_o4 : cFastB 58 58 26 239 58 58 = 891 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o4 : buildCMid 58 58 26 239 (nmin (181 + 1) 58) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 891 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 181 58 58 26 = (136323, 14246496, 5089500) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 133 58 58 26 80 102 0 = 766173 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 133 58 58 26 80 22 766173 = 5028292 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 133 58 58 26 22 0 5028292 = 5265606 := by decide +kernel
private theorem hTR_o4 : triRankFastB 133 181 58 58 26 = 5265606 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 257 0 0 = (948801, 7604091) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 217 948801 7604091 = (5306963, 72039212) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 177 5306963 72039212 = (9201506, 237635579) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 137 9201506 237635579 = (11681446, 439360979) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 97 11681446 439360979 = (12748431, 566122680) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 57 12748431 566122680 = (12853837, 582036315) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 17 12853837 582036315 = (12853837, 582036315) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 17 0 12853837 582036315 = (12853837, 582036315) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 181 58 58 26 239 4 = (12853837, 582036315) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1058 1200 1 ⟨133, 181, 58, 58, 26, 4, 28838⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win0.o5: S=138, D=187, w=60, t=60, u=27, g=5, A=31212
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947]
private theorem hMF_o5 : cFastB 60 60 27 247 60 60 = 952 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 60 60 27 247 (nmin (187 + 1) 60) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 952 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 187 60 60 27 = (150416, 16243262, 5812016) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 138 60 60 27 80 108 0 = 809347 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 138 60 60 27 80 28 809347 = 5582532 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 138 60 60 27 28 0 5582532 = 6060597 := by decide +kernel
private theorem hTR_o5 : triRankFastB 138 187 60 60 27 = 6060597 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 40 267 0 0 = (978551, 8819837) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 40 227 978551 8819837 = (5666787, 81242464) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 40 187 5666787 81242464 = (10019288, 266628765) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 40 147 10019288 266628765 = (12862528, 498186005) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 40 107 12862528 498186005 = (14188128, 656395357) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 40 67 14188128 656395357 = (14369382, 684000884) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 40 27 14369382 684000884 = (14369382, 684000884) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 187 60 60 27 247 5 30 cML_o5 rIL_o5 952 27 0 14369382 684000884 = (14369382, 684000884) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 187 60 60 27 247 5 = (14369382, 684000884) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 60 + 247 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1058 1200 1 ⟨138, 187, 60, 60, 27, 5, 31212⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win0.o6: S=142, D=193, w=62, t=62, u=28, g=6, A=12171
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993]
private theorem hMF_o6 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1015 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 193 62 62 28 = (165445, 18442550, 6608665) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 142 62 62 28 80 114 0 = 822226 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 142 62 62 28 80 34 822226 = 5995280 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 142 62 62 28 34 0 5995280 = 6828595 := by decide +kernel
private theorem hTR_o6 : triRankFastB 142 193 62 62 28 = 6828595 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 40 277 0 0 = (1008301, 10095083) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 40 237 1008301 10095083 = (6027358, 90919112) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 40 197 6027358 90919112 = (10874942, 297363390) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 40 157 10874942 297363390 = (14116082, 561312510) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 40 117 14116082 561312510 = (15734937, 755124073) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 40 77 15734937 755124073 = (16024937, 799681278) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 40 37 16024937 799681278 = (16024937, 799681278) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 193 62 62 28 255 6 31 cML_o6 rIL_o6 1015 37 0 16024937 799681278 = (16024937, 799681278) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 193 62 62 28 255 6 = (16024937, 799681278) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1058 1200 1 ⟨142, 193, 62, 62, 28, 6, 12171⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win0.o7: S=146, D=199, w=63, t=63, u=29, g=7, A=35568
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038]
private theorem hMF_o7 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1050 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 146 63 63 29 80 120 0 = 799413 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 146 63 63 29 80 40 799413 = 6184594 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 146 63 63 29 40 0 6184594 = 7497069 := by decide +kernel
private theorem hTR_o7 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 285 0 0 = (1038051, 11429829) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 245 1038051 11429829 = (6313955, 100964660) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 205 6313955 100964660 = (11525845, 327437577) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 165 11525845 327437577 = (15074885, 619894637) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 125 15074885 619894637 = (16944181, 846031509) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 85 16944181 846031509 = (17352811, 909685660) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 45 17352811 909685660 = (17353260, 909772004) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 40 5 17353260 909772004 = (17353260, 909772004) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 199 63 63 29 262 7 32 cML_o7 rIL_o7 1050 5 0 17353260 909772004 = (17353260, 909772004) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 199 63 63 29 262 7 = (17353260, 909772004) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1058 1200 1 ⟨146, 199, 63, 63, 29, 7, 35568⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win0.o8: S=150, D=204, w=65, t=65, u=30, g=8, A=15767
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082]
private theorem hMF_o8 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o8 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1116 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 204 65 65 30 = (192510, 22659450, 8078910) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 150 65 65 30 80 125 0 = 842564 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 150 65 65 30 80 45 842564 = 6576940 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 150 65 65 30 45 0 6576940 = 8395095 := by decide +kernel
private theorem hTR_o8 : triRankFastB 150 204 65 65 30 = 8395095 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 294 0 0 = (1061851, 12752836) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 254 1061851 12752836 = (6632125, 110888808) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 214 6632125 110888808 = (12360249, 358952173) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 174 12360249 358952173 = (16324129, 684890973) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 134 16324129 684890973 = (18502425, 948502456) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 94 18502425 948502456 = (19063300, 1036350718) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 54 19063300 1036350718 = (19067334, 1037122765) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 40 14 19067334 1037122765 = (19067334, 1037122765) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 204 65 65 30 269 8 33 cML_o8 rIL_o8 1116 14 0 19067334 1037122765 = (19067334, 1037122765) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 204 65 65 30 269 8 = (19067334, 1037122765) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1058 1200 1 ⟨150, 204, 65, 65, 30, 8, 15767⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win0.o9: S=132, D=180, w=58, t=58, u=25, g=1, A=650
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874, 878, 881, 883]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867]
private theorem hMF_o9 : cFastB 58 58 25 238 58 58 = 884 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 884 = 29 := by decide +kernel
private theorem hML_o9 : buildCMid 58 58 25 238 (nmin (180 + 1) 58) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 884 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 180 58 58 25 = (134368, 13974051, 4996862) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 132 58 58 25 80 101 0 = 760188 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 132 58 58 25 80 21 760188 = 4925716 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 132 58 58 25 21 0 4925716 = 5132923 := by decide +kernel
private theorem hTR_o9 : triRankFastB 132 180 58 58 25 = 5132923 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 40 256 0 0 = (960701, 4816866) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 40 216 960701 4816866 = (5378310, 54124114) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 40 176 5378310 54124114 = (9446494, 200019765) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 40 136 9446494 200019765 = (12128414, 398825965) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 40 96 12128414 398825965 = (13402104, 541455622) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 40 56 13402104 541455622 = (13592130, 568972151) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 40 16 13592130 568972151 = (13592130, 568972151) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 180 58 58 25 238 1 29 cML_o9 rIL_o9 884 16 0 13592130 568972151 = (13592130, 568972151) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 180 58 58 25 238 1 = (13592130, 568972151) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 58 + 238 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win0.lo win0.hi 1 (win0.ones 9) = true := by
  change rowCheck 1058 1200 1 ⟨132, 180, 58, 58, 25, 1, 650⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win0.h0: S=72, D=98, w=31, t=31, u=15, g=1, A=90
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 167, 181, 194, 206, 217, 227, 236, 244, 251, 257, 262, 266, 269, 271]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_h0 : cFastB 31 31 15 129 31 31 = 272 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 272 = 16 := by decide +kernel
private theorem hML_h0 : buildCMid 31 31 15 129 (nmin (98 + 1) 31) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 272 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 98 31 31 15 = (22712, 1282752, 453288) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 72 31 31 15 80 19 0 = 401656 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 72 31 31 15 19 0 401656 = 478699 := by decide +kernel
private theorem hTR_h0 : triRankFastB 72 98 31 31 15 = 478699 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 98 31 31 15 129 1 16 cML_h0 rIL_h0 272 40 120 0 0 = (425603, 2375406) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 98 31 31 15 129 1 16 cML_h0 rIL_h0 272 40 80 425603 2375406 = (1035036, 17738349) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 98 31 31 15 129 1 16 cML_h0 rIL_h0 272 40 40 1035036 17738349 = (1221471, 28886802) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 98 31 31 15 129 1 16 cML_h0 rIL_h0 272 40 0 1221471 28886802 = (1222427, 28972777) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 98 31 31 15 129 1 = (1222427, 28972777) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 31 + 129 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1058 1200 2 ⟨72, 98, 31, 31, 15, 1, 90⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win0.h1: S=162, D=220, w=72, t=72, u=34, g=24, A=174
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906, 949, 992, 1036, 1080, 1125, 1170, 1216, 1262, 1309, 1356]
private theorem hMF_h1 : cFastB 72 72 34 292 72 72 = 1365 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_h1 : buildCMid 72 72 34 292 (nmin (220 + 1) 72) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 24 1365 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 220 72 72 34 = (252525, 32167135, 11750795) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 162 72 72 34 80 141 0 = 988026 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 162 72 72 34 80 61 988026 = 7779934 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 162 72 72 34 61 0 7779934 = 11854420 := by decide +kernel
private theorem hTR_h1 : triRankFastB 162 220 72 72 34 = 11854420 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 324 0 0 = (1061851, 29742452) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 284 1061851 29742452 = (7044165, 225905415) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 244 7044165 225905415 = (13888730, 629841921) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 204 13888730 629841921 = (18550510, 1089904121) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 164 18550510 1089904121 = (21028306, 1431509279) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 124 21028306 1431509279 = (21550341, 1522340876) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 84 21550341 1522340876 = (21550415, 1522356870) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 44 21550415 1522356870 = (21550415, 1522356870) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 40 4 21550415 1522356870 = (21550415, 1522356870) := by decide +kernel
private theorem hPK_h1_9 : pluckerChunk 220 72 72 34 292 24 36 cML_h1 rIL_h1 1365 4 0 21550415 1522356870 = (21550415, 1522356870) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 220 72 72 34 292 24 = (21550415, 1522356870) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 72 + 292 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_8]
  exact hPK_h1_9
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1058 1200 2 ⟨162, 220, 72, 72, 34, 24, 174⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
