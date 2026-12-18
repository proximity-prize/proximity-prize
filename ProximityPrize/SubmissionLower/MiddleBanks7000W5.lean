import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=113, D=154, w=49, t=49, u=22, g=0, A=38976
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
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 1561 1660 1 ⟨113, 154, 49, 49, 22, 0, 38976⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=121, D=165, w=52, t=52, u=24, g=1, A=27872
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 217 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 217 (nmin (165 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 165 52 52 24 = (101500, 9649025, 3404550) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 52 52 24 80 86 0 = 674849 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 52 52 24 80 6 674849 = 3563354 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 52 52 24 6 0 3563354 = 3569920 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 165 52 52 24 = 3569920 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 229 0 0 = (871451, 4373031) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 189 871451 4373031 = (4341244, 48080620) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 149 4341244 48080620 = (7152633, 164958623) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 109 7152633 164958623 = (8809133, 297864123) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 69 8809133 297864123 = (9351704, 360869039) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 29 9351704 360869039 = (9365683, 362931189) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 29 0 9365683 362931189 = (9365683, 362931189) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 165 52 52 24 217 1 = (9365683, 362931189) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 217 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 1561 1660 1 ⟨121, 165, 52, 52, 24, 1, 27872⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=128, D=174, w=55, t=55, u=26, g=2, A=53209
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 810 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 55 55 26 = (119475, 11982195, 4245705) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 55 55 26 80 95 0 = 723764 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 55 55 26 80 15 723764 = 4379855 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 55 55 26 15 0 4379855 = 4459755 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 55 55 26 = 4459755 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 40 244 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 40 204 919051 5528794 = (4892928, 57302303) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 40 164 4892928 57302303 = (8303361, 196838582) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 40 124 8303361 196838582 = (10427001, 365988562) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 40 84 10427001 365988562 = (11275507, 464935974) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 40 44 11275507 464935974 = (11336221, 473927152) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 40 4 11336221 473927152 = (11336221, 473927152) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 55 55 26 229 2 28 cML_o2 rIL_o2 810 4 0 11336221 473927152 = (11336221, 473927152) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 55 55 26 229 2 = (11336221, 473927152) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 1561 1660 1 ⟨128, 174, 55, 55, 26, 2, 53209⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=139, D=189, w=59, t=59, u=27, g=3, A=4810
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 59 59 27 248 59 59 = 924 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 59 27 248 (nmin (189 + 1) 59) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 924 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 189 59 59 27 = (148302, 16129960, 5646452) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 139 59 59 27 80 110 0 = 745757 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 139 59 59 27 80 30 745757 = 5438400 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 139 59 59 27 30 0 5438400 = 6019519 := by decide +kernel
private theorem hTR_o3 : triRankFastB 139 189 59 59 27 = 6019519 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 40 267 0 0 = (1002351, 7028691) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 40 227 1002351 7028691 = (5753240, 70127136) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 40 187 5753240 70127136 = (10191408, 244732873) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 40 147 10191408 244732873 = (13170968, 477215233) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 40 107 13170968 477215233 = (14674034, 651909241) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 40 67 14674034 651909241 = (14955604, 694116265) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 40 27 14955604 694116265 = (14955604, 694116265) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 189 59 59 27 248 3 30 cML_o3 rIL_o3 924 27 0 14955604 694116265 = (14955604, 694116265) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 189 59 59 27 248 3 = (14955604, 694116265) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 248 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 1561 1660 1 ⟨139, 189, 59, 59, 27, 3, 4810⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=144, D=196, w=63, t=62, u=28, g=4, A=4927
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026]
private theorem hMF_o4 : cFastB 63 62 28 259 62 63 = 1043 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1043 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 62 28 259 (nmin (196 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1043 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 196 63 62 28 = (172648, 19543727, 6995464) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 144 63 62 28 80 117 0 = 824422 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 144 63 62 28 80 37 824422 = 6156295 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 144 63 62 28 37 0 6156295 = 7212280 := by decide +kernel
private theorem hTR_o4 : triRankFastB 144 196 63 62 28 = 7212280 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 282 0 0 = (1038051, 8315676) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 242 1038051 8315676 = (6306808, 80145215) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 202 6306808 80145215 = (11598592, 280025895) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 162 11598592 280025895 = (15258492, 558611755) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 122 15258492 558611755 = (17249843, 787035442) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 82 17249843 787035442 = (17754673, 862701880) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 42 17754673 862701880 = (17757927, 863301153) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 2 17757927 863301153 = (17757927, 863301153) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 2 0 17757927 863301153 = (17757927, 863301153) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 196 63 62 28 259 4 = (17757927, 863301153) := by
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
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 1561 1660 1 ⟨144, 196, 63, 62, 28, 4, 4927⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=148, D=201, w=64, t=64, u=29, g=5, A=25050
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077]
private theorem hMF_o5 : cFastB 64 64 29 265 64 64 = 1080 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 64 64 29 265 (nmin (201 + 1) 64) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1080 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 201 64 64 29 = (183600, 21290670, 7575790) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 148 64 64 29 80 122 0 = 834480 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 148 64 64 29 80 42 834480 = 6409752 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 148 64 64 29 42 0 6409752 = 7916600 := by decide +kernel
private theorem hTR_o5 : triRankFastB 148 201 64 64 29 = 7916600 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 289 0 0 = (1061851, 9567283) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 249 1061851 9567283 = (6557542, 89406937) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 209 6557542 89406937 = (12189441, 307677158) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 169 12189441 307677158 = (16129681, 611893998) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 129 16129681 611893998 = (18341937, 868452262) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 89 18341937 868452262 = (18969027, 963584879) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 49 18969027 963584879 = (18978404, 965321253) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 40 9 18978404 965321253 = (18978404, 965321253) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 201 64 64 29 265 5 32 cML_o5 rIL_o5 1080 9 0 18978404 965321253 = (18978404, 965321253) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 201 64 64 29 265 5 = (18978404, 965321253) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 1561 1660 1 ⟨148, 201, 64, 64, 29, 5, 25050⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=154, D=209, w=67, t=67, u=30, g=6, A=25723
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162]
private theorem hMF_o6 : cFastB 67 67 30 276 67 67 = 1178 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 67 67 30 276 (nmin (209 + 1) 67) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1178 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 209 67 67 30 = (207917, 25091989, 8972640) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 154 67 67 30 80 130 0 = 882395 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 154 67 67 30 80 50 882395 = 6917924 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 154 67 67 30 50 0 6917924 = 9324293 := by decide +kernel
private theorem hTR_o6 : triRankFastB 154 209 67 67 30 = 9324293 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 303 0 0 = (1103501, 11044507) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 263 1103501 11044507 = (7060952, 100976594) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 223 7060952 100976594 = (13553600, 347464057) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 183 13553600 347464057 = (18214320, 702429197) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 143 18214320 702429197 = (20990240, 1022192737) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 103 20990240 1022192737 = (21962535, 1169905956) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 63 21962535 1169905956 = (22009145, 1178515874) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 40 23 22009145 1178515874 = (22009145, 1178515874) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 209 67 67 30 276 6 34 cML_o6 rIL_o6 1178 23 0 22009145 1178515874 = (22009145, 1178515874) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 209 67 67 30 276 6 = (22009145, 1178515874) := by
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
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 1561 1660 1 ⟨154, 209, 67, 67, 30, 6, 25723⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=160, D=217, w=70, t=70, u=31, g=7, A=28086
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 815, 845, 874, 902, 929, 955, 980, 1004, 1027, 1049, 1070, 1090, 1109, 1127, 1144, 1160, 1175, 1189, 1202, 1214, 1225, 1235, 1244, 1252, 1259, 1265, 1270, 1274, 1277, 1279]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248]
private theorem hMF_o7 : cFastB 70 70 31 287 70 70 = 1280 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1280 = 35 := by decide +kernel
private theorem hML_o7 : buildCMid 70 70 31 287 (nmin (217 + 1) 70) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1280 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 217 70 70 31 = (234240, 29374400, 10550992) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 160 70 70 31 80 138 0 = 931345 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 160 70 70 31 80 58 931345 = 7377422 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 160 70 70 31 58 0 7377422 = 10909549 := by decide +kernel
private theorem hTR_o7 : triRankFastB 160 217 70 70 31 = 10909549 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 317 0 0 = (1145151, 12605031) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 277 1145151 12605031 = (7543340, 113172546) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 237 7543340 113172546 = (14978109, 389502687) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 197 14978109 389502687 = (20439149, 799349567) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 157 20439149 799349567 = (23852189, 1189375647) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 117 23852189 1189375647 = (25257228, 1402610840) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 77 25257228 1402610840 = (25390753, 1427310602) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 40 37 25390753 1427310602 = (25390753, 1427310602) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 217 70 70 31 287 7 35 cML_o7 rIL_o7 1280 37 0 25390753 1427310602 = (25390753, 1427310602) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 217 70 70 31 287 7 = (25390753, 1427310602) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 70 + 287 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 1561 1660 1 ⟨160, 217, 70, 70, 31, 7, 28086⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=164, D=223, w=72, t=72, u=33, g=8, A=63854
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336]
private theorem hMF_o8 : cFastB 72 72 33 295 72 72 = 1360 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o8 : buildCMid 72 72 33 295 (nmin (223 + 1) 72) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1360 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 223 72 72 33 = (255680, 32954500, 11880620) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 164 72 72 33 80 144 0 = 947748 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 164 72 72 33 80 64 947748 = 7630390 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 164 72 72 33 64 0 7630390 = 12158400 := by decide +kernel
private theorem hTR_o8 : triRankFastB 164 223 72 72 33 = 12158400 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 327 0 0 = (1174901, 14106377) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 287 1174901 14106377 = (7883794, 124576406) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 247 7883794 124576406 = (16066395, 427546940) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 207 16066395 427546940 = (22160590, 883199422) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 167 22160590 883199422 = (26078790, 1330259422) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 127 26078790 1330259422 = (27842344, 1598324926) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 87 27842344 1598324926 = (28077590, 1642046866) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 47 28077590 1642046866 = (28077590, 1642046866) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 40 7 28077590 1642046866 = (28077590, 1642046866) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 223 72 72 33 295 8 36 cML_o8 rIL_o8 1360 7 0 28077590 1642046866 = (28077590, 1642046866) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 223 72 72 33 295 8 = (28077590, 1642046866) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 1561 1660 1 ⟨164, 223, 72, 72, 33, 8, 63854⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=139, D=189, w=60, t=60, u=28, g=1, A=687
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927]
private theorem hMF_o9 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 957 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 139 60 60 28 80 110 0 = 783291 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 139 60 60 28 80 30 783291 = 5615039 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 139 60 60 28 30 0 5615039 = 6196489 := by decide +kernel
private theorem hTR_o9 : triRankFastB 139 189 60 60 28 = 6196489 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 40 269 0 0 = (1014251, 5083167) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 40 229 1014251 5083167 = (5941389, 57635631) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 40 189 5941389 57635631 = (10737403, 219567825) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 40 149 10737403 219567825 = (14046303, 456943845) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 40 109 14046303 456943845 = (15824804, 652898797) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 40 69 15824804 652898797 = (16256754, 715471905) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 40 29 16256754 715471905 = (16258423, 715770992) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 189 60 60 28 249 1 30 cML_o9 rIL_o9 957 29 0 16258423 715770992 = (16258423, 715770992) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 189 60 60 28 249 1 = (16258423, 715770992) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 1561 1660 1 ⟨139, 189, 60, 60, 28, 1, 687⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=58, D=79, w=25, t=25, u=11, g=1, A=86
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem hMF_h0 : cFastB 25 25 11 104 25 25 = 180 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 25 25 11 104 (nmin (79 + 1) 25) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 180 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 79 25 25 11 = (12150, 553110, 193890) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 58 25 25 11 80 0 0 = 206744 := by decide +kernel
private theorem hTR_h0 : triRankFastB 58 79 25 25 11 = 206744 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 79 25 25 11 104 1 13 cML_h0 rIL_h0 180 40 89 0 0 = (262584, 1773183) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 79 25 25 11 104 1 13 cML_h0 rIL_h0 180 40 49 262584 1773183 = (502319, 8994018) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 79 25 25 11 104 1 13 cML_h0 rIL_h0 180 40 9 502319 8994018 = (521580, 10144583) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 79 25 25 11 104 1 13 cML_h0 rIL_h0 180 9 0 521580 10144583 = (521580, 10144583) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 79 25 25 11 104 1 = (521580, 10144583) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 25 + 104 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 1561 1660 2 ⟨58, 79, 25, 25, 11, 1, 86⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=136, D=185, w=60, t=60, u=27, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931]
private theorem hMF_h1 : cFastB 60 60 27 245 60 60 = 952 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 27 245 (nmin (185 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 952 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 185 60 60 27 = (148512, 15888166, 5736500) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 136 60 60 27 80 106 0 = 809347 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 136 60 60 27 80 26 809347 = 5471806 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 136 60 60 27 26 0 5471806 = 5855917 := by decide +kernel
private theorem hTR_h1 : triRankFastB 136 185 60 60 27 = 5855917 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 40 265 0 0 = (889301, 19579915) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 40 225 889301 19579915 = (5032111, 144275061) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 40 185 5032111 144275061 = (8532831, 364833101) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 40 145 8532831 364833101 = (10510351, 566901541) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 40 105 10510351 566901541 = (11036971, 639705098) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 40 65 11036971 639705098 = (11038718, 640010775) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 40 25 11038718 640010775 = (11038718, 640010775) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 185 60 60 27 245 18 30 cML_h1 rIL_h1 952 25 0 11038718 640010775 = (11038718, 640010775) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 185 60 60 27 245 18 = (11038718, 640010775) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 1561 1660 2 ⟨136, 185, 60, 60, 27, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
