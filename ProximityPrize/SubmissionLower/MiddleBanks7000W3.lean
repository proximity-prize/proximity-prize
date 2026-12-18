import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=113, D=154, w=49, t=49, u=22, g=0, A=34256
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1401 1480 1 ⟨113, 154, 49, 49, 22, 0, 34256⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=120, D=163, w=52, t=52, u=24, g=1, A=13620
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
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1401 1480 1 ⟨120, 163, 52, 52, 24, 1, 13620⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=126, D=171, w=55, t=55, u=25, g=2, A=30118
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 25 226 55 55 = 806 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 25 226 (nmin (171 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 806 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 171 55 55 25 = (116467, 11504441, 4126200) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 126 55 55 25 80 92 0 = 748110 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 126 55 55 25 80 12 748110 = 4233804 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 126 55 55 25 12 0 4233804 = 4276665 := by decide +kernel
private theorem hTR_o2 : triRankFastB 126 171 55 55 25 = 4276665 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 40 241 0 0 = (901201, 5422177) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 40 201 901201 5422177 = (4771850, 56024290) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 40 161 4771850 56024290 = (8065730, 190990872) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 40 121 8065730 190990872 = (10079130, 351345612) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 40 81 10079130 351345612 = (10833245, 439043718) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 40 41 10833245 439043718 = (10873758, 445028562) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 40 1 10873758 445028562 = (10873758, 445028562) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 171 55 55 25 226 2 28 cML_o2 rIL_o2 806 1 0 10873758 445028562 = (10873758, 445028562) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 171 55 55 25 226 2 = (10873758, 445028562) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1401 1480 1 ⟨126, 171, 55, 55, 25, 2, 30118⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=133, D=181, w=57, t=57, u=26, g=3, A=32687
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 26 238 57 57 = 864 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 26 238 (nmin (181 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 864 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 181 57 57 26 = (132624, 13829328, 4874958) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 133 57 57 26 80 102 0 = 733260 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 133 57 57 26 80 22 733260 = 4901005 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 133 57 57 26 22 0 4901005 = 5138319 := by decide +kernel
private theorem hTR_o3 : triRankFastB 133 181 57 57 26 = 5138319 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 255 0 0 = (954751, 6696779) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 215 954751 6696779 = (5270552, 66224797) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 175 5270552 66224797 = (9105859, 224664483) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 135 9105859 224664483 = (11570379, 422096643) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 95 11570379 422096643 = (12662295, 550571341) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 55 12662295 550571341 = (12783565, 568741397) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 15 12783565 568741397 = (12783565, 568741397) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 15 0 12783565 568741397 = (12783565, 568741397) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 181 57 57 26 238 3 = (12783565, 568741397) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1401 1480 1 ⟨133, 181, 57, 57, 26, 3, 32687⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=138, D=188, w=60, t=60, u=27, g=4, A=28485
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931]
private theorem hMF_o4 : cFastB 60 60 27 248 60 60 = 952 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 60 60 27 248 (nmin (188 + 1) 60) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 952 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 188 60 60 27 = (151368, 16422238, 5849774) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 138 60 60 27 80 109 0 = 779068 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 138 60 60 27 80 29 779068 = 5534886 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 138 60 60 27 29 0 5534886 = 6060691 := by decide +kernel
private theorem hTR_o4 : triRankFastB 138 188 60 60 27 = 6060691 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 40 268 0 0 = (990451, 7936164) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 40 228 990451 7936164 = (5750155, 75821702) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 40 188 5750155 75821702 = (10219867, 257038473) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 40 148 10219867 257038473 = (13185227, 492056513) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 40 108 13185227 492056513 = (14630768, 661660271) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 40 68 14630768 661660271 = (14868116, 697425505) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 40 28 14868116 697425505 = (14868116, 697425505) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 188 60 60 27 248 4 30 cML_o4 rIL_o4 952 28 0 14868116 697425505 = (14868116, 697425505) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 188 60 60 27 248 4 = (14868116, 697425505) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1401 1480 1 ⟨138, 188, 60, 60, 27, 4, 28485⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=144, D=196, w=62, t=62, u=29, g=5, A=20872
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_o5 : cFastB 62 62 29 258 62 62 = 1020 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 62 62 29 258 (nmin (196 + 1) 62) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1020 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 196 62 62 29 = (169320, 19130525, 6783300) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 144 62 62 29 80 117 0 = 795399 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 144 62 62 29 80 37 795399 = 6032489 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 144 62 62 29 37 0 6032489 = 7091469 := by decide +kernel
private theorem hTR_o5 : triRankFastB 144 196 62 62 29 = 7091469 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 280 0 0 = (1032101, 9300338) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 240 1032101 9300338 = (6207632, 86475875) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 200 6207632 86475875 = (11285698, 292425978) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 160 11285698 292425978 = (14755178, 567457818) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 120 14755178 567457818 = (16593063, 783913037) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 80 16593063 783913037 = (17009443, 847408015) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 40 17009443 847408015 = (17010214, 847553089) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 196 62 62 29 258 5 31 cML_o5 rIL_o5 1020 40 0 17010214 847553089 = (17010214, 847553089) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 196 62 62 29 258 5 = (17010214, 847553089) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1401 1480 1 ⟨144, 196, 62, 62, 29, 5, 20872⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=149, D=203, w=65, t=65, u=29, g=6, A=25391
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093]
private theorem hMF_o6 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o6 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1110 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 203 65 65 29 = (190365, 22310630, 7966565) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 149 65 65 29 80 124 0 = 837844 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 149 65 65 29 80 44 837844 = 6518010 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 149 65 65 29 44 0 6518010 = 8220065 := by decide +kernel
private theorem hTR_o6 : triRankFastB 149 203 65 65 29 = 8220065 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 293 0 0 = (1067801, 10688473) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 253 1067801 10688473 = (6662924, 97212554) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 213 6662924 97212554 = (12473043, 328419472) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 173 12473043 328419472 = (16542363, 647143972) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 133 16542363 647143972 = (18835688, 915790772) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 93 18835688 915790772 = (19492863, 1016363345) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 53 19492863 1016363345 = (19503493, 1018347139) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 40 13 19503493 1018347139 = (19503493, 1018347139) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 203 65 65 29 268 6 33 cML_o6 rIL_o6 1110 13 0 19503493 1018347139 = (19503493, 1018347139) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 203 65 65 29 268 6 = (19503493, 1018347139) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1401 1480 1 ⟨149, 203, 65, 65, 29, 6, 25391⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=154, D=209, w=67, t=67, u=31, g=7, A=23651
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176]
private theorem hMF_o7 : cFastB 67 67 31 276 67 67 = 1184 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 67 67 31 276 (nmin (209 + 1) 67) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1184 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 209 67 67 31 = (208976, 25220384, 9040928) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 154 67 67 31 80 130 0 = 887115 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 154 67 67 31 80 50 887115 = 6953695 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 154 67 67 31 50 0 6953695 = 9371235 := by decide +kernel
private theorem hTR_o7 : triRankFastB 154 209 67 67 31 = 9371235 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 303 0 0 = (1097551, 12082719) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 263 1097551 12082719 = (7032284, 107825592) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 223 7032284 107825592 = (13476374, 363403296) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 183 13476374 363403296 = (18068774, 722147936) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 143 18068774 722147936 = (20766774, 1038146976) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 103 20766774 1038146976 = (21664735, 1176164557) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 63 21664735 1176164557 = (21698302, 1182432368) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 40 23 21698302 1182432368 = (21698302, 1182432368) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 209 67 67 31 276 7 34 cML_o7 rIL_o7 1184 23 0 21698302 1182432368 = (21698302, 1182432368) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 209 67 67 31 276 7 = (21698302, 1182432368) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1401 1480 1 ⟨154, 209, 67, 67, 31, 7, 23651⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=159, D=216, w=69, t=69, u=32, g=8, A=25959
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224]
private theorem hMF_o8 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1254 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 159 69 69 32 80 137 0 = 898406 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 159 69 69 32 80 57 898406 = 7208325 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 159 69 69 32 57 0 7208325 = 10586153 := by decide +kernel
private theorem hTR_o8 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 314 0 0 = (1133251, 13607704) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 274 1133251 13607704 = (7417824, 119560779) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 234 7417824 119560779 = (14551311, 402015076) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 194 14551311 402015076 = (19729431, 805775216) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 154 19729431 805775216 = (22901151, 1177360956) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 114 22901151 1177360956 = (24119357, 1365448634) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 74 24119357 1365448634 = (24205371, 1381572793) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 40 34 24205371 1381572793 = (24205371, 1381572793) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 216 69 69 32 285 8 35 cML_o8 rIL_o8 1254 34 0 24205371 1381572793 = (24205371, 1381572793) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 216 69 69 32 285 8 = (24205371, 1381572793) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1401 1480 1 ⟨159, 216, 69, 69, 32, 8, 25959⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=136, D=184, w=59, t=59, u=26, g=1, A=720
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897]
private theorem hMF_o9 : cFastB 59 59 26 243 59 59 = 918 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 59 59 26 243 (nmin (184 + 1) 59) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 918 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 184 59 59 26 = (142749, 15166431, 5413365) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 136 59 59 26 80 105 0 = 799820 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 136 59 59 26 80 25 799820 = 5336783 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 136 59 59 26 25 0 5336783 = 5681933 := by decide +kernel
private theorem hTR_o9 : triRankFastB 136 184 59 59 26 = 5681933 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 40 262 0 0 = (984501, 4935222) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 40 222 984501 4935222 = (5632269, 55692306) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 40 182 5632269 55692306 = (10025196, 208785864) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 40 142 10025196 208785864 = (12984716, 424764524) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 40 102 12984716 424764524 = (14478276, 590736895) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 40 62 14478276 590736895 = (14762096, 631828109) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 40 22 14762096 631828109 = (14762096, 631828109) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 184 59 59 26 243 1 30 cML_o9 rIL_o9 918 22 0 14762096 631828109 = (14762096, 631828109) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 184 59 59 26 243 1 = (14762096, 631828109) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 59 + 243 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1401 1480 1 ⟨136, 184, 59, 59, 26, 1, 720⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=63, D=86, w=27, t=27, u=13, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 132, 144, 155, 165, 174, 182, 189, 195, 200, 204, 207, 209]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 27 27 13 113 27 27 = 210 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 210 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 27 27 13 113 (nmin (86 + 1) 27) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 210 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 86 27 27 13 = (15435, 764225, 267925) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 63 27 27 13 80 7 0 = 279521 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 63 27 27 13 7 0 279521 = 284435 := by decide +kernel
private theorem hTR_h0 : triRankFastB 63 86 27 27 13 = 284435 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 86 27 27 13 113 1 14 cML_h0 rIL_h0 210 40 100 0 0 = (319887, 1999800) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 86 27 27 13 113 1 14 cML_h0 rIL_h0 210 40 60 319887 1999800 = (669816, 12005732) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 86 27 27 13 113 1 14 cML_h0 rIL_h0 210 40 20 669816 12005732 = (723913, 15244198) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 86 27 27 13 113 1 14 cML_h0 rIL_h0 210 20 0 723913 15244198 = (723913, 15244198) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 86 27 27 13 113 1 = (723913, 15244198) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 27 + 113 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1401 1480 2 ⟨63, 86, 27, 27, 13, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=133, D=180, w=58, t=58, u=27, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893]
private theorem hMF_h1 : cFastB 58 58 27 238 58 58 = 896 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 58 58 27 238 (nmin (180 + 1) 58) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 896 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 180 58 58 27 = (136192, 14164640, 5097904) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 133 58 58 27 80 101 0 = 800356 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 133 58 58 27 80 21 800356 = 5085749 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 133 58 58 27 21 0 5085749 = 5294727 := by decide +kernel
private theorem hTR_h1 : triRankFastB 133 180 58 58 27 = 5294727 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 40 256 0 0 = (859551, 18926220) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 40 216 859551 18926220 = (4692733, 137256479) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 40 176 4692733 137256479 = (7777093, 337063439) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 40 136 7777093 337063439 = (9427853, 508367993) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 40 96 9427853 508367993 = (9769349, 555719361) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 40 56 9769349 555719361 = (9769349, 555719361) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 40 16 9769349 555719361 = (9769349, 555719361) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 180 58 58 27 238 18 29 cML_h1 rIL_h1 896 16 0 9769349 555719361 = (9769349, 555719361) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 180 58 58 27 238 18 = (9769349, 555719361) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 58 + 238 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1401 1480 2 ⟨133, 180, 58, 58, 27, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
