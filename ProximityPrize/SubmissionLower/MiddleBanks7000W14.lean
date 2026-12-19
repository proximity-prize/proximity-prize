import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win14.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=33279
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
private theorem row_o0_ok : rowCheck win14.lo win14.hi 1 (win14.ones 0) = true := by
  change rowCheck 2921 2960 1 ⟨108, 147, 47, 47, 21, 0, 33279⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win14.o1: S=121, D=165, w=52, t=52, u=24, g=1, A=113873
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
private theorem row_o1_ok : rowCheck win14.lo win14.hi 1 (win14.ones 1) = true := by
  change rowCheck 2921 2960 1 ⟨121, 165, 52, 52, 24, 1, 113873⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win14.o2: S=133, D=181, w=58, t=58, u=26, g=2, A=78208
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 58 58 26 239 58 58 = 891 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 26 239 (nmin (181 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 891 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 181 58 58 26 = (136323, 14246496, 5089500) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 133 58 58 26 80 102 0 = 766173 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 133 58 58 26 80 22 766173 = 5028292 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 133 58 58 26 22 0 5028292 = 5265606 := by decide +kernel
private theorem hTR_o2 : triRankFastB 133 181 58 58 26 = 5265606 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 40 257 0 0 = (960701, 5777567) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 40 217 960701 5777567 = (5396972, 60466325) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 40 177 5396972 60466325 = (9452313, 214852341) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 40 137 9452313 214852341 = (12102773, 417847581) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 40 97 12102773 417847581 = (13334943, 558743164) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 40 57 13334943 558743164 = (13503549, 583520236) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 40 17 13503549 583520236 = (13503549, 583520236) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 181 58 58 26 239 2 29 cML_o2 rIL_o2 891 17 0 13503549 583520236 = (13503549, 583520236) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 181 58 58 26 239 2 = (13503549, 583520236) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win14.lo win14.hi 1 (win14.ones 2) = true := by
  change rowCheck 2921 2960 1 ⟨133, 181, 58, 58, 26, 2, 78208⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win14.o3: S=146, D=198, w=63, t=63, u=28, g=3, A=133171
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 28 261 63 63 = 1044 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 28 261 (nmin (198 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1044 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 198 63 63 28 = (174870, 19973460, 7090790) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 146 63 63 28 80 119 0 = 825798 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 146 63 63 28 80 39 825798 = 6227437 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 146 63 63 28 39 0 6227437 = 7454647 := by decide +kernel
private theorem hTR_o3 : triRankFastB 146 198 63 63 28 = 7454647 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 284 0 0 = (1055901, 7402092) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 244 1055901 7402092 = (6434324, 74588595) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 204 6434324 74588595 = (11903175, 269706724) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 164 11903175 269706724 = (15749575, 553355044) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 124 15749575 553355044 = (17925614, 798112629) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 84 17925614 798112629 = (18564054, 892732039) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 44 18564054 892732039 = (18575828, 894865441) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 40 4 18575828 894865441 = (18575828, 894865441) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 198 63 63 28 261 3 32 cML_o3 rIL_o3 1044 4 0 18575828 894865441 = (18575828, 894865441) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 198 63 63 28 261 3 = (18575828, 894865441) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 261 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win14.lo win14.hi 1 (win14.ones 3) = true := by
  change rowCheck 2921 2960 1 ⟨146, 198, 63, 63, 28, 3, 133171⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win14.o4: S=156, D=212, w=68, t=68, u=31, g=4, A=84216
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 31 280 68 68 = 1216 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 31 280 (nmin (212 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1216 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 212 68 68 31 = (217664, 26647728, 9547856) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 68 68 31 80 133 0 = 890687 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 68 68 31 80 53 890687 = 7064599 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 68 68 31 53 0 7064599 = 9867955 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 212 68 68 31 = 9867955 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 308 0 0 = (1133251, 9074700) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 268 1133251 9074700 = (7355675, 88616961) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 228 7355675 88616961 = (14411930, 323515492) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 188 14411930 323515492 = (19618775, 690735949) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 148 19618775 690735949 = (22880055, 1048417109) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 108 22880055 1048417109 = (24237520, 1247952183) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 68 24237520 1247952183 = (24374090, 1272510336) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 40 28 24374090 1272510336 = (24374090, 1272510336) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 212 68 68 31 280 4 34 cML_o4 rIL_o4 1216 28 0 24374090 1272510336 = (24374090, 1272510336) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 212 68 68 31 280 4 = (24374090, 1272510336) := by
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
private theorem row_o4_ok : rowCheck win14.lo win14.hi 1 (win14.ones 4) = true := by
  change rowCheck 2921 2960 1 ⟨156, 212, 68, 68, 31, 4, 84216⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win14.o5: S=175, D=238, w=77, t=77, u=35, g=5, A=4076
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 77 35 315 77 77 = 1548 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 35 315 (nmin (238 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1548 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 238 77 77 35 = (310374, 42706482, 15417612) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 175 77 77 35 80 159 0 = 1008493 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 175 77 77 35 80 79 1008493 = 8211852 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 175 77 77 35 79 0 8211852 = 15734100 := by decide +kernel
private theorem hTR_o5 : triRankFastB 175 238 77 77 35 = 15734100 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 352 0 0 = (1282001, 11542676) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 312 1282001 11542676 = (8857619, 110501965) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 272 8857619 110501965 = (19497915, 412711456) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 232 19497915 412711456 = (27944767, 944684242) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 192 27944767 944684242 = (33920247, 1556497922) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 152 33920247 1556497922 = (37419077, 2050704201) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 112 37419077 2050704201 = (38622377, 2264884497) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 72 38622377 2264884497 = (38686760, 2278500282) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 40 32 38686760 2278500282 = (38686760, 2278500282) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 238 77 77 35 315 5 39 cML_o5 rIL_o5 1548 32 0 38686760 2278500282 = (38686760, 2278500282) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 238 77 77 35 315 5 = (38686760, 2278500282) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 315 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win14.lo win14.hi 1 (win14.ones 5) = true := by
  change rowCheck 2921 2960 1 ⟨175, 238, 77, 77, 35, 5, 4076⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win14.o6: S=200, D=273, w=86, t=86, u=40, g=6, A=2265
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917]
private theorem hMF_o6 : cFastB 86 86 40 359 86 86 = 1927 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o6 : buildCMid 86 86 40 359 (nmin (273 + 1) 86) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1927 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 273 86 86 40 = (445137, 70019472, 24767403) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 200 86 86 40 80 194 0 = 1010812 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 200 86 86 40 80 114 1010812 = 8761228 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 200 86 86 40 80 34 8761228 = 24513791 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 200 86 86 40 34 0 24513791 = 25765076 := by decide +kernel
private theorem hTR_o6 : triRankFastB 200 273 86 86 40 = 25765076 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 80 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 194 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 405 0 0 = (1484301, 14842203) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 365 1484301 14842203 = (10424291, 139804843) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 325 10424291 139804843 = (26164329, 529402507) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 285 26164329 529402507 = (39615819, 1278789380) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 245 39615819 1278789380 = (50027439, 2265228340) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 205 50027439 2265228340 = (57355859, 3249049700) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 165 57355859 3249049700 = (61602794, 3983933138) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 125 61602794 3983933138 = (63061674, 4290292586) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 85 63061674 4290292586 = (63148650, 4311534390) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 45 63148650 4311534390 = (63148650, 4311534390) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 40 5 63148650 4311534390 = (63148650, 4311534390) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 273 86 86 40 359 6 43 cML_o6 rIL_o6 1927 5 0 63148650 4311534390 = (63148650, 4311534390) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 273 86 86 40 359 6 = (63148650, 4311534390) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 86 + 359 = 40 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 405 = 40 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 365 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win14.lo win14.hi 1 (win14.ones 6) = true := by
  change rowCheck 2921 2960 1 ⟨200, 273, 86, 86, 40, 6, 2265⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win14.o7: S=209, D=289, w=96, t=95, u=40, g=7, A=15080
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1312, 1353, 1394, 1435, 1476, 1517, 1557, 1596, 1634, 1671, 1707, 1742, 1776, 1809, 1841, 1872, 1902, 1931, 1959, 1986, 2012, 2037, 2061, 2084, 2106, 2127, 2147, 2166, 2184, 2201, 2217, 2232, 2246, 2259, 2271, 2282, 2292, 2301, 2309, 2316, 2322, 2327, 2331, 2334]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 96 95 40 385 95 96 = 2336 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2336 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 96 95 40 385 (nmin (289 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2336 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 289 96 95 40 = (565360, 94778640, 34701160) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 209 96 95 40 80 210 0 = 1144284 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 209 96 95 40 80 130 1144284 = 9714994 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 209 96 95 40 80 50 9714994 = 29505075 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 209 96 95 40 50 0 29505075 = 33285070 := by decide +kernel
private theorem hTR_o7 : triRankFastB 209 289 96 95 40 = 33285070 := by
  apply triRankFastB_of_chunk
  rw [show 289 + 1 = 80 + 210 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 210 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 441 0 0 = (1573551, 17305839) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 401 1573551 17305839 = (11100791, 159902469) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 361 11100791 159902469 = (30508304, 604067993) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 321 30508304 604067993 = (48500430, 1486019493) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 281 48500430 1486019493 = (62936710, 2735185173) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 241 62936710 2735185173 = (73636190, 4085133453) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 201 73636190 4085133453 = (80598070, 5236960133) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 161 80598070 5236960133 = (83916711, 5912706139) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 121 83916711 5912706139 = (84593681, 6075105823) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 81 84593681 6075105823 = (84594935, 6075456595) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 41 84594935 6075456595 = (84594935, 6075456595) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 40 1 84594935 6075456595 = (84594935, 6075456595) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 289 96 95 40 385 7 48 cML_o7 rIL_o7 2336 1 0 84594935 6075456595 = (84594935, 6075456595) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 289 96 95 40 385 7 = (84594935, 6075456595) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 96 + 385 = 40 + 441 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 441 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 401 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck win14.lo win14.hi 1 (win14.ones 7) = true := by
  change rowCheck 2921 2960 1 ⟨209, 289, 96, 95, 40, 7, 15080⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win14.o8: S=206, D=279, w=92, t=92, u=40, g=8, A=9433
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1312, 1353, 1393, 1432, 1470, 1507, 1543, 1578, 1612, 1645, 1677, 1708, 1738, 1767, 1795, 1822, 1848, 1873, 1897, 1920, 1942, 1963, 1983, 2002, 2020, 2037, 2053, 2068, 2082, 2095, 2107, 2118, 2128, 2137, 2145, 2152, 2158, 2163, 2167, 2170, 2172]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 92 92 40 371 92 92 = 2173 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2173 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 40 371 (nmin (279 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2173 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 279 92 92 40 = (508482, 82221974, 30060790) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 206 92 92 40 80 200 0 = 1277722 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 206 92 92 40 80 120 1277722 = 10125243 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 206 92 92 40 80 40 10125243 = 28361590 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 206 92 92 40 40 0 28361590 = 30390680 := by decide +kernel
private theorem hTR_o8 : triRankFastB 206 279 92 92 40 = 30390680 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 423 0 0 = (1508101, 18095761) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 383 1508101 18095761 = (10604691, 163413381) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 343 10604691 163413381 = (28174625, 605290436) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 303 28174625 605290436 = (43748505, 1449640057) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 263 43748505 1449640057 = (55930084, 2580076711) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 223 55930084 2580076711 = (64634864, 3732396451) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 183 64634864 3732396451 = (69863254, 4628534805) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 143 69863254 4628534805 = (71862394, 5046295058) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 103 71862394 5046295058 = (72051349, 5092357535) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 63 72051349 5092357535 = (72051349, 5092357535) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 40 23 72051349 5092357535 = (72051349, 5092357535) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 279 92 92 40 371 8 46 cML_o8 rIL_o8 2173 23 0 72051349 5092357535 = (72051349, 5092357535) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 279 92 92 40 371 8 = (72051349, 5092357535) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 371 = 40 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 423 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win14.lo win14.hi 1 (win14.ones 8) = true := by
  change rowCheck 2921 2960 1 ⟨206, 279, 92, 92, 40, 8, 9433⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win14.o9: S=153, D=208, w=67, t=67, u=31, g=1, A=791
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
private theorem row_o9_ok : rowCheck win14.lo win14.hi 1 (win14.ones 9) = true := by
  change rowCheck 2921 2960 1 ⟨153, 208, 67, 67, 31, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win14.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=70
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win14.lo win14.hi 2 (win14.h0) = true := by
  change rowCheck 2921 2960 2 ⟨39, 53, 16, 16, 7, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win14.h1: S=122, D=166, w=53, t=53, u=25, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem hMF_h1 : cFastB 53 53 25 219 53 53 = 754 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 25 219 (nmin (166 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 754 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 53 53 25 = (105937, 10148840, 3625388) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 53 25 80 87 0 = 710072 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 53 25 80 7 710072 = 3749090 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 53 25 7 0 3749090 = 3758960 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 53 53 25 = 3758960 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 232 0 0 = (788151, 15781050) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 192 788151 15781050 = (3853212, 110647061) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 152 3853212 110647061 = (6030012, 256178441) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 112 6030012 256178441 = (7001037, 358171784) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 72 7001037 358171784 = (7083231, 369498860) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 32 7083231 369498860 = (7083231, 369498860) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 32 0 7083231 369498860 = (7083231, 369498860) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 53 53 25 219 16 = (7083231, 369498860) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win14.lo win14.hi 2 (win14.h1) = true := by
  change rowCheck 2921 2960 2 ⟨122, 166, 53, 53, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win14_ok : windowCheck win14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
