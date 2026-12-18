import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=105, D=143, w=45, t=45, u=20, g=0, A=188683
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 45 45 20 80 64 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 45 45 20 64 0 595365 = 2031264 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 193 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 153 746501 3005161 = (3060967, 34841203) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 113 3060967 34841203 = (4658632, 108876328) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 73 4658632 108876328 = (5385152, 169872716) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 33 5385152 169872716 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 33 0 5463356 178882071 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 45 45 20 188 0 = (5463356, 178882071) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1201 1320 1 ⟨105, 143, 45, 45, 20, 0, 188683⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=111, D=151, w=48, t=48, u=21, g=1, A=12992
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 48 21 199 48 48 = 616 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 21 199 (nmin (151 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 616 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 151 48 48 21 = (78848, 6866706, 2428580) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 111 48 48 21 80 72 0 = 640299 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 111 48 48 21 72 0 640299 = 2550520 := by decide +kernel
private theorem hTR_o1 : triRankFastB 111 151 48 48 21 = 2550520 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 151 48 48 21 199 1 24 cML_o1 rIL_o1 616 40 207 0 0 = (788151, 3958785) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 151 48 48 21 199 1 24 cML_o1 rIL_o1 616 40 167 788151 3958785 = (3506021, 42311081) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 151 48 48 21 199 1 24 cML_o1 rIL_o1 616 40 127 3506021 42311081 = (5484546, 133102397) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 151 48 48 21 199 1 24 cML_o1 rIL_o1 616 40 87 5484546 133102397 = (6478761, 216640378) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 151 48 48 21 199 1 24 cML_o1 rIL_o1 616 40 47 6478761 216640378 = (6646734, 236242104) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 151 48 48 21 199 1 24 cML_o1 rIL_o1 616 40 7 6646734 236242104 = (6646734, 236242104) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 151 48 48 21 199 1 24 cML_o1 rIL_o1 616 7 0 6646734 236242104 = (6646734, 236242104) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 151 48 48 21 199 1 = (6646734, 236242104) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1201 1320 1 ⟨111, 151, 48, 48, 21, 1, 12992⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=116, D=157, w=50, t=50, u=24, g=2, A=19197
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 399, 422, 444, 465, 485, 504, 522, 539, 555, 570, 584, 597, 609, 620, 630, 639, 647, 654, 660, 665, 669, 672, 674]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 50 50 24 207 50 50 = 675 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 675 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 50 24 207 (nmin (157 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 675 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 157 50 50 24 = (89775, 8131500, 2899825) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 116 50 50 24 80 78 0 = 689371 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 116 50 50 24 78 0 689371 = 3053216 := by decide +kernel
private theorem hTR_o2 : triRankFastB 116 157 50 50 24 = 3053216 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 157 50 50 24 207 2 25 cML_o2 rIL_o2 675 40 217 0 0 = (817901, 4924631) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 157 50 50 24 207 2 25 cML_o2 rIL_o2 675 40 177 817901 4924631 = (3863242, 49602549) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 157 50 50 24 207 2 25 cML_o2 rIL_o2 675 40 137 3863242 49602549 = (6164710, 155600605) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 157 50 50 24 207 2 25 cML_o2 rIL_o2 675 40 97 6164710 155600605 = (7387608, 258875269) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 157 50 50 24 207 2 25 cML_o2 rIL_o2 675 40 57 7387608 258875269 = (7650968, 290012158) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 157 50 50 24 207 2 25 cML_o2 rIL_o2 675 40 17 7650968 290012158 = (7651018, 290019849) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 157 50 50 24 207 2 25 cML_o2 rIL_o2 675 17 0 7651018 290019849 = (7651018, 290019849) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 157 50 50 24 207 2 = (7651018, 290019849) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 207 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1201 1320 1 ⟨116, 157, 50, 50, 24, 2, 19197⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=134, D=182, w=58, t=57, u=26, g=3, A=669
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 57 26 240 57 58 = 890 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 890 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 57 26 240 (nmin (182 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 890 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 58 57 26 = (137089, 14393658, 5116396) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 58 57 26 80 103 0 = 764816 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 58 57 26 80 23 764816 = 5085124 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 58 57 26 23 0 5085124 = 5355374 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 58 57 26 = 5355374 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 258 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 218 960701 6738268 = (5386313, 66770247) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 178 5386313 66770247 = (9390037, 228488295) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 138 9390037 228488295 = (11984597, 433745355) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 98 11984597 433745355 = (13163436, 571421061) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 58 13163436 571421061 = (13309580, 593230555) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 18 13309580 593230555 = (13309580, 593230555) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 18 0 13309580 593230555 = (13309580, 593230555) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 58 57 26 240 3 = (13309580, 593230555) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1201 1320 1 ⟨134, 182, 58, 57, 26, 3, 669⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=155, D=210, w=68, t=66, u=33, g=4, A=396
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 696, 728, 759, 789, 818, 846, 873, 899, 924, 948, 971, 993, 1014, 1034, 1053, 1071, 1088, 1104, 1119, 1133, 1146, 1158, 1169, 1179, 1188, 1196, 1203, 1209, 1214, 1218]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 66 33 278 66 68 = 1221 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 66 33 278 (nmin (210 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1221 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 210 68 66 33 = (216217, 26246341, 9503195) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 155 68 66 33 80 131 0 = 927377 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 155 68 66 33 80 51 927377 = 7194616 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 155 68 66 33 51 0 7194616 = 9767770 := by decide +kernel
private theorem hTR_o4 : triRankFastB 155 210 68 66 33 = 9767770 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 306 0 0 = (1121351, 8979822) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 266 1121351 8979822 = (7284576, 87605653) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 226 7284576 87605653 = (14279198, 319798114) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 186 14279198 319798114 = (19414285, 681656887) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 146 19414285 681656887 = (22595785, 1030231247) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 106 22595785 1030231247 = (23875741, 1217988766) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 66 23875741 1217988766 = (23989218, 1238340703) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 40 26 23989218 1238340703 = (23989218, 1238340703) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 210 68 66 33 278 4 34 cML_o4 rIL_o4 1221 26 0 23989218 1238340703 = (23989218, 1238340703) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 210 68 66 33 278 4 = (23989218, 1238340703) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 278 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1201 1320 1 ⟨155, 210, 68, 66, 33, 4, 396⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=168, D=229, w=74, t=73, u=33, g=5, A=358
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 74 73 33 303 73 74 = 1427 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1427 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 74 73 33 303 (nmin (229 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1427 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 229 74 73 33 = (275448, 36458077, 13122843) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 168 74 73 33 80 150 0 = 951905 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 168 74 73 33 80 70 951905 = 7776940 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 168 74 73 33 70 0 7776940 = 13371766 := by decide +kernel
private theorem hTR_o5 : triRankFastB 168 229 74 73 33 = 13371766 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 337 0 0 = (1228451, 11062175) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 297 1228451 11062175 = (8358308, 105447792) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 257 8358308 105447792 = (17609201, 388265299) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 217 17609201 388265299 = (24770549, 863524880) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 177 24770549 863524880 = (29650129, 1379601260) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 137 29650129 1379601260 = (32250110, 1754599466) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 97 32250110 1754599466 = (32903620, 1872130841) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 57 32903620 1872130841 = (32909310, 1873354693) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 40 17 32909310 1873354693 = (32909310, 1873354693) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 229 74 73 33 303 5 37 cML_o5 rIL_o5 1427 17 0 32909310 1873354693 = (32909310, 1873354693) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 229 74 73 33 303 5 = (32909310, 1873354693) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 74 + 303 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1201 1320 1 ⟨168, 229, 74, 73, 33, 5, 358⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=197, D=265, w=86, t=86, u=42, g=6, A=311
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1074, 1115, 1155, 1194, 1232, 1269, 1305, 1340, 1374, 1407, 1439, 1470, 1500, 1529, 1557, 1584, 1610, 1635, 1659, 1682, 1704, 1725, 1745, 1764, 1782, 1799, 1815, 1830, 1844, 1857, 1869, 1880, 1890, 1899, 1907, 1914, 1920, 1925, 1929, 1932, 1934]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917]
private theorem hMF_o6 : cFastB 86 86 42 351 86 86 = 1935 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1935 = 43 := by decide +kernel
private theorem hML_o6 : buildCMid 86 86 42 351 (nmin (265 + 1) 86) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1935 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 265 86 86 42 = (431505, 66139590, 24038548) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 197 86 86 42 80 186 0 = 1226196 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 197 86 86 42 80 106 1226196 = 9657890 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 197 86 86 42 80 26 9657890 = 24380438 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 197 86 86 42 26 0 24380438 = 24964385 := by decide +kernel
private theorem hTR_o6 : triRankFastB 197 265 86 86 42 = 24964385 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 397 0 0 = (1436701, 14367491) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 357 1436701 14367491 = (10063491, 135006531) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 317 10063491 135006531 = (25256918, 509703597) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 277 25256918 509703597 = (38153924, 1226131866) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 237 38153924 1226131866 = (47998664, 2156866266) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 197 47998664 2156866266 = (54747404, 3060931866) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 157 54747404 3060931866 = (58410479, 3692661444) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 117 58410479 3692661444 = (59454959, 3910829744) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 77 59454959 3910829744 = (59480975, 3917177347) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 40 37 59480975 3917177347 = (59480975, 3917177347) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 265 86 86 42 351 6 43 cML_o6 rIL_o6 1935 37 0 59480975 3917177347 = (59480975, 3917177347) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 265 86 86 42 351 6 = (59480975, 3917177347) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 86 + 351 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1201 1320 1 ⟨197, 265, 86, 86, 42, 6, 311⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=207, D=284, w=95, t=95, u=45, g=7, A=321
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1356, 1400, 1443, 1485, 1526, 1566, 1605, 1643, 1680, 1716, 1751, 1785, 1818, 1850, 1881, 1911, 1940, 1968, 1995, 2021, 2046, 2070, 2093, 2115, 2136, 2156, 2175, 2193, 2210, 2226, 2241, 2255, 2268, 2280, 2291, 2301, 2310, 2318, 2325, 2331, 2336, 2340, 2343, 2345]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 95 95 45 379 95 95 = 2346 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2346 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 45 379 (nmin (284 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2346 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 284 95 95 45 = (557175, 91890865, 34229405) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 207 95 95 45 80 205 0 = 1260906 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 207 95 95 45 80 125 1260906 = 10278454 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 207 95 95 45 80 45 10278454 = 29963599 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 207 95 95 45 45 0 29963599 = 32785009 := by decide +kernel
private theorem hTR_o7 : triRankFastB 207 284 95 95 45 = 32785009 := by
  apply triRankFastB_of_chunk
  rw [show 284 + 1 = 80 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 205 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 434 0 0 = (1543801, 16979394) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 394 1543801 16979394 = (10875291, 156678024) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 354 10875291 156678024 = (29996801, 591246972) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 314 29996801 591246972 = (47626276, 1456687343) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 274 47626276 1456687343 = (61667695, 2675173725) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 234 61667695 2675173725 = (71956175, 3975319705) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 194 71956175 3975319705 = (78491060, 5056921025) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 154 78491060 5056921025 = (81419965, 5652565303) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 114 81419965 5652565303 = (81912885, 5770321242) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 74 81912885 5770321242 = (81912885, 5770321242) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 40 34 81912885 5770321242 = (81912885, 5770321242) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 284 95 95 45 379 7 48 cML_o7 rIL_o7 2346 34 0 81912885 5770321242 = (81912885, 5770321242) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 284 95 95 45 379 7 = (81912885, 5770321242) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 379 = 40 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 434 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1201 1320 1 ⟨207, 284, 95, 95, 45, 7, 321⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=146, D=199, w=63, t=63, u=26, g=8, A=20942
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014]
private theorem hMF_o8 : cFastB 63 63 26 262 63 63 = 1026 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 63 63 26 262 (nmin (199 + 1) 63) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1026 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 199 63 63 26 = (172881, 19831725, 6955578) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 146 63 63 26 80 120 0 = 781192 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 146 63 63 26 80 40 781192 = 6038568 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 146 63 63 26 40 0 6038568 = 7328379 := by decide +kernel
private theorem hTR_o8 : triRankFastB 146 199 63 63 26 = 7328379 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 285 0 0 = (1032101, 12396641) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 245 1032101 12396641 = (6187447, 106770834) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 205 6187447 106770834 = (11188511, 335360662) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 165 11188511 335360662 = (14559711, 621326402) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 125 14559711 621326402 = (16289721, 834773610) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 85 16289721 834773610 = (16625681, 887835989) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 45 16625681 887835989 = (16625693, 887838356) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 40 5 16625693 887838356 = (16625693, 887838356) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 199 63 63 26 262 8 32 cML_o8 rIL_o8 1026 5 0 16625693 887838356 = (16625693, 887838356) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 199 63 63 26 262 8 = (16625693, 887838356) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1201 1320 1 ⟨146, 199, 63, 63, 26, 8, 20942⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=119, D=162, w=52, t=52, u=23, g=1, A=768
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o9 : cFastB 52 52 23 214 52 52 = 720 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o9 : buildCMid 52 52 23 214 (nmin (162 + 1) 52) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 720 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 162 52 52 23 = (98640, 9227940, 3295460) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 119 52 52 23 80 83 0 = 696366 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 119 52 52 23 80 3 696366 = 3408286 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 119 52 52 23 3 0 3408286 = 3409461 := by decide +kernel
private theorem hTR_o9 : triRankFastB 119 162 52 52 23 = 3409461 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 162 52 52 23 214 1 26 cML_o9 rIL_o9 720 40 226 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 162 52 52 23 214 1 26 cML_o9 rIL_o9 720 40 186 853601 4284264 = (4221663, 46926216) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 162 52 52 23 214 1 26 cML_o9 rIL_o9 720 40 146 4221663 46926216 = (6923755, 159484788) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 162 52 52 23 214 1 26 cML_o9 rIL_o9 720 40 106 6923755 159484788 = (8478955, 284238988) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 162 52 52 23 214 1 26 cML_o9 rIL_o9 720 40 66 8478955 284238988 = (8944494, 338089548) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 162 52 52 23 214 1 26 cML_o9 rIL_o9 720 40 26 8944494 338089548 = (8951400, 339108674) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 162 52 52 23 214 1 26 cML_o9 rIL_o9 720 26 0 8951400 339108674 = (8951400, 339108674) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 162 52 52 23 214 1 = (8951400, 339108674) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1201 1320 1 ⟨119, 162, 52, 52, 23, 1, 768⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=66, D=90, w=28, t=28, u=12, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 28 28 12 118 28 28 = 221 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 28 28 12 118 (nmin (90 + 1) 28) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 221 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 90 28 28 12 = (17017, 880685, 303914) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 66 28 28 12 80 11 0 = 312614 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 66 28 28 12 11 0 312614 = 329345 := by decide +kernel
private theorem hTR_h0 : triRankFastB 66 90 28 28 12 = 329345 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 90 28 28 12 118 1 14 cML_h0 rIL_h0 221 40 106 0 0 = (347189, 2122097) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 90 28 28 12 118 1 14 cML_h0 rIL_h0 221 40 66 347189 2122097 = (754775, 13533829) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 90 28 28 12 118 1 14 cML_h0 rIL_h0 221 40 26 754775 13533829 = (835726, 18417466) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 90 28 28 12 118 1 14 cML_h0 rIL_h0 221 26 0 835726 18417466 = (835726, 18417466) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 90 28 28 12 118 1 = (835726, 18417466) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 28 + 118 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1201 1320 2 ⟨66, 90, 28, 28, 12, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=131, D=178, w=57, t=57, u=26, g=19, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem hMF_h1 : cFastB 57 57 26 235 57 57 = 864 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 57 57 26 235 (nmin (178 + 1) 57) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 19 864 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 178 57 57 26 = (130032, 13362768, 4777218) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 131 57 57 26 80 99 0 = 761925 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 131 57 57 26 80 19 761925 = 4802260 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 131 57 57 26 19 0 4802260 = 4958535 := by decide +kernel
private theorem hTR_h1 : triRankFastB 131 178 57 57 26 = 4958535 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 40 252 0 0 = (841701, 19375704) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 40 212 841701 19375704 = (4488414, 137514853) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 40 172 4488414 137514853 = (7335174, 328047373) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 40 132 7335174 328047373 = (8799534, 482973367) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 40 92 8799534 482973367 = (9048765, 517872106) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 40 52 9048765 517872106 = (9048765, 517872106) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 40 12 9048765 517872106 = (9048765, 517872106) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 178 57 57 26 235 19 29 cML_h1 rIL_h1 864 12 0 9048765 517872106 = (9048765, 517872106) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 178 57 57 26 235 19 = (9048765, 517872106) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1201 1320 2 ⟨131, 178, 57, 57, 26, 19, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
