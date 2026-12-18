import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win18.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=71359
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem hMF_o0 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 572 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 46 46 21 80 65 0 = 629327 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 46 46 21 65 0 629327 = 2158447 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 196 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 156 752451 3028800 = (3187690, 35340502) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 116 3187690 35340502 = (4900789, 112700228) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 76 4900789 112700228 = (5700985, 179031578) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 36 5700985 179031578 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 36 0 5799005 190250111 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 46 46 21 190 0 = (5799005, 190250111) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win18.lo win18.hi 1 (win18.ones 0) = true := by
  change rowCheck 3211 3320 1 ⟨106, 144, 46, 46, 21, 0, 71359⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win18.o1: S=121, D=165, w=52, t=52, u=24, g=1, A=39837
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
private theorem row_o1_ok : rowCheck win18.lo win18.hi 1 (win18.ones 1) = true := by
  change rowCheck 3211 3320 1 ⟨121, 165, 52, 52, 24, 1, 39837⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win18.o2: S=136, D=186, w=59, t=59, u=26, g=2, A=20453
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 59 59 26 245 59 59 = 918 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 26 245 (nmin (186 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 918 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 186 59 59 26 = (144585, 15507009, 5484843) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 136 59 59 26 80 107 0 = 740846 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 136 59 59 26 80 27 740846 = 5256408 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 136 59 59 26 27 0 5256408 = 5682099 := by decide +kernel
private theorem hTR_o2 : triRankFastB 136 186 59 59 26 = 5682099 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 40 264 0 0 = (990451, 5955262) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 40 224 990451 5955262 = (5662589, 62627978) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 40 184 5662589 62627978 = (10041180, 225513631) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 40 144 10041180 225513631 = (12977300, 447593611) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 40 104 12977300 447593611 = (14447351, 614848991) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 40 64 14447351 614848991 = (14716741, 654539721) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 40 24 14716741 654539721 = (14716741, 654539721) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 186 59 59 26 245 2 30 cML_o2 rIL_o2 918 24 0 14716741 654539721 = (14716741, 654539721) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 186 59 59 26 245 2 = (14716741, 654539721) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win18.lo win18.hi 1 (win18.ones 2) = true := by
  change rowCheck 3211 3320 1 ⟨136, 186, 59, 59, 26, 2, 20453⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win18.o3: S=157, D=214, w=68, t=68, u=32, g=3, A=3034
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207]
private theorem hMF_o3 : cFastB 68 68 32 282 68 68 = 1221 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o3 : buildCMid 68 68 32 282 (nmin (214 + 1) 68) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1221 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 214 68 68 32 = (221001, 27279175, 9717048) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 157 68 68 32 80 135 0 = 861009 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 157 68 68 32 80 55 861009 = 6991011 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 157 68 68 32 55 0 6991011 = 10058438 := by decide +kernel
private theorem hTR_o3 : triRankFastB 157 214 68 68 32 = 10058438 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 310 0 0 = (1151101, 8065916) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 270 1151101 8065916 = (7498543, 82293604) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 230 7498543 82293604 = (14782253, 310062218) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 190 14782253 310062218 = (20230012, 680743834) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 150 20230012 680743834 = (23724352, 1055496954) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 110 23724352 1055496954 = (25291747, 1282502575) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 70 25291747 1282502575 = (25501408, 1319819311) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 30 25501408 1319819311 = (25501408, 1319819311) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 30 0 25501408 1319819311 = (25501408, 1319819311) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 214 68 68 32 282 3 = (25501408, 1319819311) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 68 + 282 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win18.lo win18.hi 1 (win18.ones 3) = true := by
  change rowCheck 3211 3320 1 ⟨157, 214, 68, 68, 32, 3, 3034⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win18.o4: S=161, D=220, w=70, t=70, u=33, g=4, A=19863
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 33 290 70 70 = 1292 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 33 290 (nmin (220 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1292 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 220 70 70 33 = (240312, 30499921, 10878980) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 70 70 33 80 141 0 = 871400 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 70 70 33 80 61 871400 = 7204986 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 70 70 33 61 0 7204986 = 11173707 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 220 70 70 33 = 11173707 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 320 0 0 = (1180851, 9454212) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 280 1180851 9454212 = (7836391, 92787652) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 240 7836391 92787652 = (15788184, 344040579) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 200 15788184 344040579 = (21805401, 754638835) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 160 21805401 754638835 = (25755721, 1179420115) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 120 25755721 1179420115 = (27653592, 1455513873) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 80 27653592 1455513873 = (27981482, 1514360616) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 40 27981482 1514360616 = (27981482, 1514360616) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 220 70 70 33 290 4 35 cML_o4 rIL_o4 1292 40 0 27981482 1514360616 = (27981482, 1514360616) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 220 70 70 33 290 4 = (27981482, 1514360616) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 290 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win18.lo win18.hi 1 (win18.ones 4) = true := by
  change rowCheck 3211 3320 1 ⟨161, 220, 70, 70, 33, 4, 19863⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win18.o5: S=176, D=239, w=76, t=76, u=33, g=5, A=22004
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 935, 968, 1000, 1031, 1061, 1090, 1118, 1145, 1171, 1196, 1220, 1243, 1265, 1286, 1306, 1325, 1343, 1360, 1376, 1391, 1405, 1418, 1430, 1441, 1451, 1460, 1468, 1475, 1481, 1486, 1490, 1493, 1495]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476]
private theorem hMF_o5 : cFastB 76 76 33 315 76 76 = 1496 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1496 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 33 315 (nmin (239 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1496 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 76 76 33 = (302192, 41660982, 14762154) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 76 76 33 80 160 0 = 957595 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 76 76 33 80 80 957595 = 7911936 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 76 76 33 80 0 7911936 = 15487306 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 76 76 33 = 15487306 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 351 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 311 1287951 11596065 = (8858517, 111031692) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 271 8858517 111031692 = (19176782, 413239312) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 231 19176782 413239312 = (27350133, 938986843) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 191 27350133 938986843 = (33133493, 1539193643) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 151 33133493 1539193643 = (36523334, 2022831408) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 111 36523334 2022831408 = (37687324, 2231701325) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 71 37687324 2231701325 = (37747989, 2244617227) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 40 31 37747989 2244617227 = (37747989, 2244617227) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 76 76 33 315 5 38 cML_o5 rIL_o5 1496 31 0 37747989 2244617227 = (37747989, 2244617227) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 76 76 33 315 5 = (37747989, 2244617227) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 315 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win18.lo win18.hi 1 (win18.ones 5) = true := by
  change rowCheck 3211 3320 1 ⟨176, 239, 76, 76, 33, 5, 22004⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win18.o6: S=185, D=251, w=81, t=81, u=37, g=6, A=32036
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701]
private theorem hMF_o6 : cFastB 81 81 37 332 81 81 = 1710 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 81 81 37 332 (nmin (251 + 1) 81) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1710 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 251 81 81 37 = (361665, 52465650, 18911289) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 185 81 81 37 80 172 0 = 1067219 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 185 81 81 37 80 92 1067219 = 8699114 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 185 81 81 37 80 12 8699114 = 19383552 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 185 81 81 37 12 0 19383552 = 19447889 := by decide +kernel
private theorem hTR_o6 : triRankFastB 185 251 81 81 37 = 19447889 := by
  apply triRankFastB_of_chunk
  rw [show 251 + 1 = 80 + 172 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 172 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 373 0 0 = (1353401, 13536745) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 333 1353401 13536745 = (9429323, 126607925) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 293 9429323 126607925 = (22007086, 471108608) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 253 22007086 471108608 = (32241494, 1094484086) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 213 32241494 1094484086 = (39753054, 1847769946) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 173 39753054 1847769946 = (44528614, 2513876606) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 133 44528614 2513876606 = (46634558, 2887037976) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 93 46634558 2887037976 = (46932008, 2949945478) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 53 46932008 2949945478 = (46932008, 2949945478) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 40 13 46932008 2949945478 = (46932008, 2949945478) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 251 81 81 37 332 6 41 cML_o6 rIL_o6 1710 13 0 46932008 2949945478 = (46932008, 2949945478) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 251 81 81 37 332 6 = (46932008, 2949945478) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 81 + 332 = 40 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 373 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win18.lo win18.hi 1 (win18.ones 6) = true := by
  change rowCheck 3211 3320 1 ⟨185, 251, 81, 81, 37, 6, 32036⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win18.o7: S=201, D=273, w=85, t=85, u=40, g=7, A=70205
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1106, 1145, 1183, 1220, 1256, 1291, 1325, 1358, 1390, 1421, 1451, 1480, 1508, 1535, 1561, 1586, 1610, 1633, 1655, 1676, 1696, 1715, 1733, 1750, 1766, 1781, 1795, 1808, 1820, 1831, 1841, 1850, 1858, 1865, 1871, 1876, 1880, 1883, 1885]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852]
private theorem hMF_o7 : cFastB 85 85 40 358 85 85 = 1886 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1886 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 85 85 40 358 (nmin (273 + 1) 85) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1886 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 273 85 85 40 = (436609, 68576846, 24033995) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 201 85 85 40 80 194 0 = 1008684 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 201 85 85 40 80 114 1008684 = 8704648 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 201 85 85 40 80 34 8704648 = 24364586 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 201 85 85 40 34 0 24364586 = 25623011 := by decide +kernel
private theorem hTR_o7 : triRankFastB 201 273 85 85 40 = 25623011 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 80 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 194 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 403 0 0 = (1478351, 16261215) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 363 1478351 16261215 = (10379191, 149584245) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 323 10379191 149584245 = (25725821, 556961301) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 283 25725821 556961301 = (38694156, 1319564092) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 243 38694156 1319564092 = (48672196, 2298224072) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 203 48672196 2298224072 = (55632636, 3255848852) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 163 55632636 3255848852 = (59577807, 3951493014) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 123 59577807 3951493014 = (60837577, 4219987133) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 83 60837577 4219987133 = (60891512, 4233340690) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 43 60891512 4233340690 = (60891512, 4233340690) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 40 3 60891512 4233340690 = (60891512, 4233340690) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 273 85 85 40 358 7 43 cML_o7 rIL_o7 1886 3 0 60891512 4233340690 = (60891512, 4233340690) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 273 85 85 40 358 7 = (60891512, 4233340690) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 358 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win18.lo win18.hi 1 (win18.ones 7) = true := by
  change rowCheck 3211 3320 1 ⟨201, 273, 85, 85, 40, 7, 70205⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win18.o8: S=208, D=283, w=92, t=92, u=41, g=8, A=68501
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1281, 1323, 1364, 1404, 1443, 1481, 1518, 1554, 1589, 1623, 1656, 1688, 1719, 1749, 1778, 1806, 1833, 1859, 1884, 1908, 1931, 1953, 1974, 1994, 2013, 2031, 2048, 2064, 2079, 2093, 2106, 2118, 2129, 2139, 2148, 2156, 2163, 2169, 2174, 2178, 2181, 2183]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 92 92 41 375 92 92 = 2184 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2184 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 41 375 (nmin (283 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2184 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 283 92 92 41 = (519792, 85099378, 30816198) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 208 92 92 41 80 204 0 = 1192854 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 208 92 92 41 80 124 1192854 = 9803374 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 208 92 92 41 80 44 9803374 = 28581133 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 208 92 92 41 44 0 28581133 = 31248357 := by decide +kernel
private theorem hTR_o8 : triRankFastB 208 283 92 92 41 = 31248357 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 80 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 204 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 427 0 0 = (1531901, 18380717) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 387 1531901 18380717 = (10785091, 166173337) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 347 10785091 166173337 = (28775662, 616703276) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 307 28775662 616703276 = (44790216, 1482722895) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 267 44790216 1482722895 = (57395815, 2650849253) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 227 57395815 2650849253 = (66507015, 3855980293) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 187 66507015 3855980293 = (72123854, 4818571698) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 147 72123854 4818571698 = (74428689, 5300494051) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 107 74428689 5300494051 = (74708373, 5368746253) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 67 74708373 5368746253 = (74708373, 5368746253) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 40 27 74708373 5368746253 = (74708373, 5368746253) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 283 92 92 41 375 8 46 cML_o8 rIL_o8 2184 27 0 74708373 5368746253 = (74708373, 5368746253) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 283 92 92 41 375 8 = (74708373, 5368746253) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 375 = 40 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 427 = 40 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 387 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win18.lo win18.hi 1 (win18.ones 8) = true := by
  change rowCheck 3211 3320 1 ⟨208, 283, 92, 92, 41, 8, 68501⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win18.o9: S=159, D=216, w=70, t=70, u=32, g=1, A=790
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257]
private theorem hMF_o9 : cFastB 70 70 32 286 70 70 = 1287 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 70 70 32 286 (nmin (216 + 1) 70) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1287 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 216 70 70 32 = (234234, 29256513, 10577138) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 70 70 32 80 137 0 = 936665 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 70 70 32 80 57 936665 = 7409027 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 70 70 32 57 0 7409027 = 10807565 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 216 70 70 32 = 10807565 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 316 0 0 = (1174901, 5882070) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 276 1174901 5882070 = (7787293, 68109292) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 236 7787293 68109292 = (15797318, 276516355) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 196 15797318 276516355 = (21972649, 651237434) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 156 21972649 651237434 = (26091109, 1062774174) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 116 26091109 1062774174 = (28162133, 1348540915) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 76 28162133 1348540915 = (28589053, 1422167001) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 40 36 28589053 1422167001 = (28589373, 1422234166) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 216 70 70 32 286 1 35 cML_o9 rIL_o9 1287 36 0 28589373 1422234166 = (28589373, 1422234166) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 216 70 70 32 286 1 = (28589373, 1422234166) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 70 + 286 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win18.lo win18.hi 1 (win18.ones 9) = true := by
  change rowCheck 3211 3320 1 ⟨159, 216, 70, 70, 32, 1, 790⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win18.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win18.lo win18.hi 2 (win18.h0) = true := by
  change rowCheck 3211 3320 2 ⟨36, 49, 14, 14, 6, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win18.h1: S=102, D=139, w=44, t=44, u=20, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522, 524]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 44 44 20 183 44 44 = 525 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 525 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 20 183 (nmin (139 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 525 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 139 44 44 20 = (61950, 4963700, 1754130) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 44 44 20 80 60 0 = 589438 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 44 44 20 60 0 589438 = 1839639 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 139 44 44 20 = 1839639 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 187 0 0 = (651301, 10442549) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 147 651301 10442549 = (2425325, 66494798) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 107 2425325 66494798 = (3387785, 133521738) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 67 3387785 133521738 = (3576947, 153052705) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 27 3576947 153052705 = (3576947, 153052705) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 27 0 3576947 153052705 = (3576947, 153052705) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 139 44 44 20 183 12 = (3576947, 153052705) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 183 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win18.lo win18.hi 2 (win18.h1) = true := by
  change rowCheck 3211 3320 2 ⟨102, 139, 44, 44, 20, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win18_ok : windowCheck win18 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
