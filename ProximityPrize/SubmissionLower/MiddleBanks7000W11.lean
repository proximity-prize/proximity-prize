import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win11.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=33279
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576]
private theorem hMF_o0 : cFastB 47 47 21 194 47 47 = 594 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 47 47 21 194 (nmin (147 + 1) 47) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 594 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 147 47 47 21 = (73953, 6274521, 2233968) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 108 47 47 21 80 68 0 = 635134 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 108 47 47 21 68 0 635134 = 2323843 := by decide +kernel
private theorem hTR_o0 : triRankFastB 108 147 47 47 21 = 2323843 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 201 0 0 = (770301, 3099717) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 161 770301 3099717 = (3353636, 36429657) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 121 3353636 36429657 = (5217920, 118765777) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 81 5217920 118765777 = (6133624, 193988405) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 41 6133624 193988405 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 1 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 1 0 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 147 47 47 21 194 0 = (6273670, 210007311) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win11.lo win11.hi 1 (win11.ones 0) = true := by
  change rowCheck 2891 2960 1 ⟨108, 147, 47, 47, 21, 0, 33279⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win11.o1: S=121, D=165, w=52, t=52, u=24, g=1, A=113873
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
private theorem row_o1_ok : rowCheck win11.lo win11.hi 1 (win11.ones 1) = true := by
  change rowCheck 2891 2960 1 ⟨121, 165, 52, 52, 24, 1, 113873⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win11.o2: S=133, D=180, w=58, t=58, u=28, g=2, A=272860
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 58 58 28 238 58 58 = 899 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 28 238 (nmin (180 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 899 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 180 58 58 28 = (136648, 14212291, 5123894) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 133 58 58 28 80 101 0 = 803162 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 133 58 58 28 80 21 803162 = 5103352 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 133 58 58 28 21 0 5103352 = 5312330 := by decide +kernel
private theorem hTR_o2 : triRankFastB 133 180 58 58 28 = 5312330 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 40 256 0 0 = (954751, 5742028) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 40 216 954751 5742028 = (5388557, 60070362) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 40 176 5388557 60070362 = (9450709, 213905006) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 40 136 9450709 213905006 = (12095449, 415871226) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 40 96 12095449 415871226 = (13310445, 554429806) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 40 56 13310445 554429806 = (13469837, 577778990) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 40 16 13469837 577778990 = (13469837, 577778990) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 180 58 58 28 238 2 29 cML_o2 rIL_o2 899 16 0 13469837 577778990 = (13469837, 577778990) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 180 58 58 28 238 2 = (13469837, 577778990) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 238 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win11.lo win11.hi 1 (win11.ones 2) = true := by
  change rowCheck 2891 2960 1 ⟨133, 180, 58, 58, 28, 2, 272860⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win11.o3: S=144, D=196, w=63, t=63, u=30, g=3, A=92885
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 30 259 63 63 = 1054 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 30 259 (nmin (196 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1054 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 196 63 63 30 = (174437, 19749325, 7104673) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 63 63 30 80 117 0 = 834059 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 63 63 30 80 37 834059 = 6222925 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 63 63 30 37 0 6222925 = 7284985 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 196 63 63 30 = 7284985 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 282 0 0 = (1044001, 7319114) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 242 1044001 7319114 = (6385798, 73680669) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 202 6385798 73680669 = (11831146, 266718927) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 162 11831146 266718927 = (15638626, 546514147) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 122 15638626 546514147 = (17759851, 784372142) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 82 17759851 784372142 = (18350371, 871526534) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 42 18350371 871526534 = (18358267, 872955023) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 40 2 18358267 872955023 = (18358267, 872955023) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 196 63 63 30 259 3 32 cML_o3 rIL_o3 1054 2 0 18358267 872955023 = (18358267, 872955023) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 196 63 63 30 259 3 = (18358267, 872955023) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win11.lo win11.hi 1 (win11.ones 3) = true := by
  change rowCheck 2891 2960 1 ⟨144, 196, 63, 63, 30, 3, 92885⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win11.o4: S=156, D=212, w=68, t=68, u=33, g=4, A=44898
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 696, 728, 759, 789, 818, 846, 873, 899, 924, 948, 971, 993, 1014, 1034, 1053, 1071, 1088, 1104, 1119, 1133, 1146, 1158, 1169, 1179, 1188, 1196, 1203, 1209, 1214, 1218, 1221, 1223]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 33 280 68 68 = 1224 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1224 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 33 280 (nmin (212 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1224 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 212 68 68 33 = (219096, 26823858, 9642893) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 68 68 33 80 133 0 = 897055 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 68 68 33 80 53 897055 = 7111794 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 68 68 33 53 0 7111794 = 9932332 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 212 68 68 33 = 9932332 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 308 0 0 = (1133251, 9074700) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 268 1133251 9074700 = (7375198, 88629061) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 228 7375198 88629061 = (14484980, 324203947) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 188 14484980 324203947 = (19733265, 693514244) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 148 19733265 693514244 = (23023185, 1053797244) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 108 23023185 1053797244 = (24396490, 1255419138) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 68 24396490 1255419138 = (24536540, 1280573635) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 40 28 24536540 1280573635 = (24536540, 1280573635) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 212 68 68 33 280 4 34 cML_o4 rIL_o4 1224 28 0 24536540 1280573635 = (24536540, 1280573635) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 212 68 68 33 280 4 = (24536540, 1280573635) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 280 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win11.lo win11.hi 1 (win11.ones 4) = true := by
  change rowCheck 2891 2960 1 ⟨156, 212, 68, 68, 33, 4, 44898⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win11.o5: S=166, D=226, w=73, t=73, u=35, g=5, A=309206
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 73 73 35 299 73 73 = 1404 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 35 299 (nmin (226 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1404 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 226 73 73 35 = (267462, 34939710, 12633408) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 166 73 73 35 80 147 0 = 958140 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 166 73 73 35 80 67 958140 = 7765611 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 166 73 73 35 67 0 7765611 = 12849587 := by decide +kernel
private theorem hTR_o5 : triRankFastB 166 226 73 73 35 = 12849587 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 332 0 0 = (1210601, 10902008) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 292 1210601 10902008 = (8208863, 103769940) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 252 8208863 103769940 = (17138540, 381069554) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 212 17138540 381069554 = (23994341, 841613212) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 172 23994341 841613212 = (28604701, 1332797692) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 132 28604701 1332797692 = (30975441, 1676148624) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 92 30975441 1676148624 = (31502501, 1770973450) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 52 31502501 1770973450 = (31503912, 1771278994) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 40 12 31503912 1771278994 = (31503912, 1771278994) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 226 73 73 35 299 5 37 cML_o5 rIL_o5 1404 12 0 31503912 1771278994 = (31503912, 1771278994) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 226 73 73 35 299 5 = (31503912, 1771278994) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 299 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win11.lo win11.hi 1 (win11.ones 5) = true := by
  change rowCheck 2891 2960 1 ⟨166, 226, 73, 73, 35, 5, 309206⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win11.o6: S=178, D=242, w=77, t=77, u=37, g=6, A=374454
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 892, 928, 963, 997, 1030, 1062, 1093, 1123, 1152, 1180, 1207, 1233, 1258, 1282, 1305, 1327, 1348, 1368, 1387, 1405, 1422, 1438, 1453, 1467, 1480, 1492, 1503, 1513, 1522, 1530, 1537, 1543, 1548, 1552, 1555, 1557]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537]
private theorem hMF_o6 : cFastB 77 77 37 319 77 77 = 1558 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1558 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 77 77 37 319 (nmin (242 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1558 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 242 77 77 37 = (318611, 44482458, 15886432) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 178 77 77 37 80 163 0 = 977763 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 178 77 77 37 80 83 977763 = 8115882 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 178 77 77 37 80 3 8115882 = 16480577 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 178 77 77 37 3 0 16480577 = 16482342 := by decide +kernel
private theorem hTR_o6 : triRankFastB 178 242 77 77 37 = 16482342 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 356 0 0 = (1299851, 13002694) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 316 1299851 13002694 = (9002659, 121195643) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 276 9002659 121195643 = (19869180, 445469802) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 236 19869180 445469802 = (28492038, 1006488895) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 196 28492038 1006488895 = (34625718, 1647683755) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 156 34625718 1647683755 = (38266614, 2170086071) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 116 38266614 2170086071 = (39566683, 2404601391) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 76 39566683 2404601391 = (39647653, 2421916233) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 40 36 39647653 2421916233 = (39647653, 2421916233) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 242 77 77 37 319 6 39 cML_o6 rIL_o6 1558 36 0 39647653 2421916233 = (39647653, 2421916233) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 242 77 77 37 319 6 = (39647653, 2421916233) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 77 + 319 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win11.lo win11.hi 1 (win11.ones 6) = true := by
  change rowCheck 2891 2960 1 ⟨178, 242, 77, 77, 37, 6, 374454⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win11.o7: S=188, D=256, w=82, t=82, u=40, g=7, A=183798
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 983, 1022, 1060, 1097, 1133, 1168, 1202, 1235, 1267, 1298, 1328, 1357, 1385, 1412, 1438, 1463, 1487, 1510, 1532, 1553, 1573, 1592, 1610, 1627, 1643, 1658, 1672, 1685, 1697, 1708, 1718, 1727, 1735, 1742, 1748, 1753, 1757, 1760, 1762]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722]
private theorem hMF_o7 : cFastB 82 82 40 338 82 82 = 1763 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1763 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 82 82 40 338 (nmin (256 + 1) 82) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1763 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 256 82 82 40 = (380808, 56290827, 20231286) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 188 82 82 40 80 177 0 = 1039432 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 188 82 82 40 80 97 1039432 = 8674082 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 188 82 82 40 80 17 8674082 = 20560695 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 188 82 82 40 17 0 20560695 = 20731239 := by decide +kernel
private theorem hTR_o7 : triRankFastB 188 256 82 82 40 = 20731239 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 380 0 0 = (1377201, 15151302) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 340 1377201 15151302 = (9612491, 138621132) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 300 9612491 138621132 = (22833916, 510027959) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 260 22833916 510027959 = (33641816, 1178117788) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 220 33641816 1178117788 = (41641716, 1987956848) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 180 41641716 1987956848 = (46820816, 2715663108) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 140 46820816 2715663108 = (49224186, 3144536792) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 100 49224186 3144536792 = (49627806, 3230599063) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 60 49627806 3230599063 = (49627806, 3230599063) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 40 20 49627806 3230599063 = (49627806, 3230599063) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 256 82 82 40 338 7 41 cML_o7 rIL_o7 1763 20 0 49627806 3230599063 = (49627806, 3230599063) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 256 82 82 40 338 7 = (49627806, 3230599063) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 82 + 338 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win11.lo win11.hi 1 (win11.ones 7) = true := by
  change rowCheck 2891 2960 1 ⟨188, 256, 82, 82, 40, 7, 183798⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win11.o8: S=198, D=269, w=87, t=87, u=42, g=8, A=273263
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962]
private theorem hMF_o8 : cFastB 87 87 42 356 87 87 = 1978 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 87 87 42 356 (nmin (269 + 1) 87) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1978 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 269 87 87 42 = (448017, 69676039, 25244096) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 198 87 87 42 80 190 0 = 1142125 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 198 87 87 42 80 110 1142125 = 9375520 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 198 87 87 42 80 30 9375520 = 24842567 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 198 87 87 42 30 0 24842567 = 25716767 := by decide +kernel
private theorem hTR_o8 : triRankFastB 198 269 87 87 42 = 25716767 := by
  apply triRankFastB_of_chunk
  rw [show 269 + 1 = 80 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 190 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 403 0 0 = (1448601, 17383371) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 363 1448601 17383371 = (10153691, 156513491) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 323 10153691 156513491 = (25734812, 575186673) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 283 25734812 575186673 = (38950487, 1350781193) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 243 38950487 1350781193 = (49034727, 2337784933) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 203 49034727 2337784933 = (55954167, 3288108673) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 163 55954167 3288108673 = (59716457, 3950079135) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 123 59716457 3950079135 = (60785257, 4177260437) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 83 60785257 4177260437 = (60811593, 4183789155) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 43 60811593 4183789155 = (60811593, 4183789155) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 40 3 60811593 4183789155 = (60811593, 4183789155) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 269 87 87 42 356 8 44 cML_o8 rIL_o8 1978 3 0 60811593 4183789155 = (60811593, 4183789155) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 269 87 87 42 356 8 = (60811593, 4183789155) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 87 + 356 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win11.lo win11.hi 1 (win11.ones 8) = true := by
  change rowCheck 2891 2960 1 ⟨198, 269, 87, 87, 42, 8, 273263⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win11.o9: S=153, D=208, w=67, t=67, u=31, g=1, A=791
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153]
private theorem hMF_o9 : cFastB 67 67 31 275 67 67 = 1184 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 67 67 31 275 (nmin (208 + 1) 67) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1184 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 208 67 67 31 = (207792, 24972928, 8988368) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 153 67 67 31 80 129 0 = 887115 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 153 67 67 31 80 49 887115 = 6936880 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 153 67 67 31 49 0 6936880 = 9228563 := by decide +kernel
private theorem hTR_o9 : triRankFastB 153 208 67 67 31 = 9228563 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 302 0 0 = (1127301, 5645358) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 262 1127301 5645358 = (7260703, 65035989) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 222 7260703 65035989 = (14217299, 260323026) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 182 14217299 260323026 = (19428938, 593748544) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 142 19428938 593748544 = (22746658, 935852664) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 102 22746658 935852664 = (24203178, 1140541206) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 62 24203178 1140541206 = (24383290, 1171772842) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 40 22 24383290 1171772842 = (24383290, 1171772842) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 208 67 67 31 275 1 34 cML_o9 rIL_o9 1184 22 0 24383290 1171772842 = (24383290, 1171772842) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 208 67 67 31 275 1 = (24383290, 1171772842) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 67 + 275 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win11.lo win11.hi 1 (win11.ones 9) = true := by
  change rowCheck 2891 2960 1 ⟨153, 208, 67, 67, 31, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win11.h0: S=38, D=52, w=15, t=15, u=7, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 67 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 67 (nmin (52 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 15 15 7 = (3276, 97032, 31356) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 15 15 7 53 0 0 = 37152 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 15 15 7 = 37152 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 42 0 0 = (74448, 742354) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 2 74448 742354 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 2 0 89273 1224849 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 15 15 7 67 1 = (89273, 1224849) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win11.lo win11.hi 2 (win11.h0) = true := by
  change rowCheck 2891 2960 2 ⟨38, 52, 15, 15, 7, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win11.h1: S=125, D=170, w=54, t=54, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762]
private theorem hMF_h1 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 780 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 54 54 25 80 91 0 = 715360 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 54 54 25 80 11 715360 = 4055516 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 54 54 25 11 0 4055516 = 4089121 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 170 54 54 25 224 15 27 cML_h1 rIL_h1 780 40 238 0 0 = (817901, 15557344) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 170 54 54 25 224 15 27 cML_h1 rIL_h1 780 40 198 817901 15557344 = (4108415, 112188688) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 170 54 54 25 224 15 27 cML_h1 rIL_h1 780 40 158 4108415 112188688 = (6538455, 269506248) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 170 54 54 25 224 15 27 cML_h1 rIL_h1 780 40 118 6538455 269506248 = (7720534, 391599130) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 170 54 54 25 224 15 27 cML_h1 rIL_h1 780 40 78 7720534 391599130 = (7875847, 412813010) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 170 54 54 25 224 15 27 cML_h1 rIL_h1 780 40 38 7875847 412813010 = (7875847, 412813010) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 170 54 54 25 224 15 27 cML_h1 rIL_h1 780 38 0 7875847 412813010 = (7875847, 412813010) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 170 54 54 25 224 15 = (7875847, 412813010) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win11.lo win11.hi 2 (win11.h1) = true := by
  change rowCheck 2891 2960 2 ⟨125, 170, 54, 54, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win11_ok : windowCheck win11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
