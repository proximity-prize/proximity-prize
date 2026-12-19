import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=13037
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1101 1250 1 ⟨108, 147, 47, 47, 21, 0, 13037⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=114, D=155, w=49, t=49, u=22, g=1, A=14133
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 644 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o1 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 213 0 0 = (811951, 4077141) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 173 811951 4077141 = (3731304, 43981988) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 133 3731304 43981988 = (5921233, 142027188) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 93 5921233 142027188 = (7082299, 238554064) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 53 7082299 238554064 = (7329489, 267425796) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 13 7329489 267425796 = (7329511, 267429153) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 13 0 7329511 267429153 = (7329511, 267429153) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 155 49 49 22 204 1 = (7329511, 267429153) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1101 1250 1 ⟨114, 155, 49, 49, 22, 1, 14133⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=118, D=160, w=52, t=52, u=25, g=2, A=21095
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720]
private theorem hMF_o2 : cFastB 52 52 25 212 52 52 = 728 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 52 25 212 (nmin (160 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 728 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 160 52 52 25 = (98280, 9095814, 3300453) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 118 52 52 25 80 81 0 = 731327 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 118 52 52 25 80 1 731327 = 3379040 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 118 52 52 25 1 0 3379040 = 3379158 := by decide +kernel
private theorem hTR_o2 : triRankFastB 118 160 52 52 25 = 3379158 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 160 52 52 25 212 2 26 cML_o2 rIL_o2 728 40 224 0 0 = (835751, 5031248) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 160 52 52 25 212 2 26 cML_o2 rIL_o2 728 40 184 835751 5031248 = (4142699, 51125170) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 160 52 52 25 212 2 26 cML_o2 rIL_o2 728 40 144 4142699 51125170 = (6748638, 165528765) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 160 52 52 25 212 2 26 cML_o2 rIL_o2 728 40 104 6748638 165528765 = (8193079, 284541350) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 160 52 52 25 212 2 26 cML_o2 rIL_o2 728 40 64 8193079 284541350 = (8565929, 328208510) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 160 52 52 25 212 2 26 cML_o2 rIL_o2 728 40 24 8565929 328208510 = (8567619, 328462433) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 160 52 52 25 212 2 26 cML_o2 rIL_o2 728 24 0 8567619 328462433 = (8567619, 328462433) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 160 52 52 25 212 2 = (8567619, 328462433) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 212 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1101 1250 1 ⟨118, 160, 52, 52, 25, 2, 21095⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=132, D=179, w=57, t=57, u=27, g=3, A=943
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 27 236 57 57 = 868 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 27 236 (nmin (179 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 868 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 179 57 57 27 = (131502, 13580294, 4843426) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 132 57 57 27 80 100 0 = 765559 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 132 57 57 27 80 20 765559 = 4889780 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 132 57 57 27 20 0 4889780 = 5071115 := by decide +kernel
private theorem hTR_o3 : triRankFastB 132 179 57 57 27 = 5071115 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 40 253 0 0 = (942851, 6613801) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 40 213 942851 6613801 = (5212267, 65316543) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 40 173 5212267 65316543 = (8998935, 221307010) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 40 133 8998935 221307010 = (11408495, 413958010) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 40 93 11408495 413958010 = (12442676, 535297123) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 40 53 12442676 535297123 = (12544127, 550442549) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 40 13 12544127 550442549 = (12544127, 550442549) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 179 57 57 27 236 3 29 cML_o3 rIL_o3 868 13 0 12544127 550442549 = (12544127, 550442549) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 179 57 57 27 236 3 = (12544127, 550442549) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1101 1250 1 ⟨132, 179, 57, 57, 27, 3, 943⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=151, D=205, w=67, t=67, u=33, g=4, A=445
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 662, 694, 725, 755, 784, 812, 839, 865, 890, 914, 937, 959, 980, 1000, 1019, 1037, 1054, 1070, 1085, 1099, 1112, 1124, 1135, 1145, 1154, 1162, 1169, 1175, 1180, 1184, 1187, 1189]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 33 272 67 67 = 1190 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1190 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 33 272 (nmin (205 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1190 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 205 67 67 33 = (205275, 24361085, 8898820) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 151 67 67 33 80 126 0 = 926329 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 151 67 67 33 80 46 926329 = 7034300 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 151 67 67 33 46 0 7034300 = 8991640 := by decide +kernel
private theorem hTR_o4 : triRankFastB 151 205 67 67 33 = 8991640 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 299 0 0 = (1091601, 8742627) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 259 1091601 8742627 = (7013591, 85013568) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 219 7013591 85013568 = (13574985, 307651420) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 179 13574985 307651420 = (18314180, 646016152) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 139 18314180 646016152 = (21149380, 958916452) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 99 21149380 958916452 = (22166265, 1108408082) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 59 22166265 1108408082 = (22222255, 1118460083) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 40 19 22222255 1118460083 = (22222255, 1118460083) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 205 67 67 33 272 4 34 cML_o4 rIL_o4 1190 19 0 22222255 1118460083 = (22222255, 1118460083) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 205 67 67 33 272 4 = (22222255, 1118460083) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 272 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1101 1250 1 ⟨151, 205, 67, 67, 33, 4, 445⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=172, D=233, w=75, t=75, u=33, g=5, A=362
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 934, 966, 997, 1027, 1056, 1084, 1111, 1137, 1162, 1186, 1209, 1231, 1252, 1272, 1291, 1309, 1326, 1342, 1357, 1371, 1384, 1396, 1407, 1417, 1426, 1434, 1441, 1447, 1452, 1456, 1459, 1461]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 75 75 33 308 75 75 = 1462 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1462 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 75 75 33 308 (nmin (233 + 1) 75) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1462 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 233 75 75 33 = (287283, 38672093, 13861324) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 172 75 75 33 80 154 0 = 992491 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 172 75 75 33 80 74 992491 = 7993185 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 172 75 75 33 74 0 7993185 = 14406346 := by decide +kernel
private theorem hTR_o5 : triRankFastB 172 233 75 75 33 = 14406346 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 343 0 0 = (1252251, 11275731) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 303 1252251 11275731 = (8566627, 107687509) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 263 8566627 107687509 = (18289564, 398473695) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 223 18289564 398473695 = (25894154, 895147225) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 183 25894154 895147225 = (31161954, 1446877965) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 143 31161954 1446877965 = (34091780, 1867015169) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 103 34091780 1867015169 = (34942350, 2019746895) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 63 34942350 2019746895 = (34961684, 2023878307) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 40 23 34961684 2023878307 = (34961684, 2023878307) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 233 75 75 33 308 5 38 cML_o5 rIL_o5 1462 23 0 34961684 2023878307 = (34961684, 2023878307) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 233 75 75 33 308 5 = (34961684, 2023878307) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 75 + 308 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1101 1250 1 ⟨172, 233, 75, 75, 33, 5, 362⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=167, D=229, w=78, t=77, u=36, g=6, A=555
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577]
private theorem hMF_o6 : cFastB 78 77 36 307 77 78 = 1590 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1590 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 78 77 36 307 (nmin (229 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1590 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 229 78 77 36 = (303729, 40483528, 15271697) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 167 78 77 36 80 150 0 = 1093001 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 167 78 77 36 80 70 1093001 = 8603247 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 167 78 77 36 70 0 8603247 = 14401144 := by decide +kernel
private theorem hTR_o6 : triRankFastB 167 229 78 77 36 = 14401144 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 345 0 0 = (1222501, 12231287) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 305 1222501 12231287 = (8426834, 113405382) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 265 8426834 113405382 = (18697919, 413896590) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 225 18697919 413896590 = (26702435, 926146026) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 185 26702435 926146026 = (32167915, 1490867806) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 145 32167915 1490867806 = (35094120, 1905877207) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 105 35094120 1905877207 = (35855900, 2041280406) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 65 35855900 2041280406 = (35865358, 2043294993) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 40 25 35865358 2043294993 = (35865358, 2043294993) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 229 78 77 36 307 6 39 cML_o6 rIL_o6 1590 25 0 35865358 2043294993 = (35865358, 2043294993) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 229 78 77 36 307 6 = (35865358, 2043294993) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 78 + 307 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1101 1250 1 ⟨167, 229, 78, 77, 36, 6, 555⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=141, D=192, w=61, t=61, u=27, g=7, A=23631
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974, 977, 979]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972]
private theorem hMF_o7 : cFastB 61 61 27 253 61 61 = 980 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 980 = 31 := by decide +kernel
private theorem hML_o7 : buildCMid 61 61 27 253 (nmin (192 + 1) 61) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 980 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 192 61 61 27 = (159250, 17634610, 6249320) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 141 61 61 27 80 113 0 = 782640 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 141 61 61 27 80 33 782640 = 5761518 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 141 61 61 27 33 0 5761518 = 6523433 := by decide +kernel
private theorem hTR_o7 : triRankFastB 141 192 61 61 27 = 6523433 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 40 274 0 0 = (996401, 10972806) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 40 234 996401 10972806 = (5846750, 96083782) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 40 194 5846750 96083782 = (10390482, 302987113) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 40 154 10390482 302987113 = (13375842, 555562913) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 40 114 13375842 555562913 = (14796240, 729884873) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 40 74 14796240 729884873 = (15002016, 762004466) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 40 34 15002016 762004466 = (15002016, 762004466) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 192 61 61 27 253 7 31 cML_o7 rIL_o7 980 34 0 15002016 762004466 = (15002016, 762004466) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 192 61 61 27 253 7 = (15002016, 762004466) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1101 1250 1 ⟨141, 192, 61, 61, 27, 7, 23631⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=152, D=207, w=65, t=65, u=26, g=8, A=78486
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem hMF_o8 : cFastB 65 65 26 272 65 65 = 1080 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 65 65 26 272 (nmin (207 + 1) 65) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1080 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 207 65 65 26 = (189540, 22592700, 7839702) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 152 65 65 26 80 128 0 = 784881 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 152 65 65 26 80 48 784881 = 6305343 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 152 65 65 26 48 0 6305343 = 8386023 := by decide +kernel
private theorem hTR_o8 : triRankFastB 152 207 65 65 26 = 8386023 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 297 0 0 = (1079701, 12966553) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 257 1079701 12966553 = (6636000, 112475426) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 217 6636000 112475426 = (12282038, 360831289) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 177 12282038 360831289 = (16219358, 687600009) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 137 16219358 687600009 = (18428678, 956970329) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 97 18428678 956970329 = (19040232, 1053582838) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 57 19040232 1053582838 = (19047402, 1054961351) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 40 17 19047402 1054961351 = (19047402, 1054961351) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 207 65 65 26 272 8 32 cML_o8 rIL_o8 1080 17 0 19047402 1054961351 = (19047402, 1054961351) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 207 65 65 26 272 8 = (19047402, 1054961351) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 65 + 272 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1101 1250 1 ⟨152, 207, 65, 65, 26, 8, 78486⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.o9: S=152, D=211, w=64, t=62, u=31, g=1, A=452
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053]
private theorem hMF_o9 : cFastB 64 62 31 275 62 64 = 1085 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 64 62 31 275 (nmin (211 + 1) 62) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1085 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 211 64 62 31 = (195394, 23634648, 8094453) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 152 64 62 31 80 132 0 = 659045 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 152 64 62 31 80 52 659045 = 5937109 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 152 64 62 31 52 0 5937109 = 8475724 := by decide +kernel
private theorem hTR_o9 : triRankFastB 152 211 64 62 31 = 8475724 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 299 0 0 = (1145151, 5734125) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 259 1145151 5734125 = (7162778, 66055134) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 219 7162778 66055134 = (13629766, 262691291) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 179 13629766 262691291 = (18451497, 588276022) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 139 18451497 588276022 = (21537237, 917528642) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 99 21537237 917528642 = (22910197, 1115450547) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 59 22910197 1115450547 = (23082525, 1145920104) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 40 19 23082525 1145920104 = (23082525, 1145920104) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 211 64 62 31 275 1 32 cML_o9 rIL_o9 1085 19 0 23082525 1145920104 = (23082525, 1145920104) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 211 64 62 31 275 1 = (23082525, 1145920104) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 64 + 275 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1101 1250 1 ⟨152, 211, 64, 62, 31, 1, 452⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win2.h0: S=70, D=95, w=29, t=29, u=13, g=1, A=90
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 29 29 13 124 29 29 = 238 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 29 29 13 124 (nmin (95 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 238 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 95 29 29 13 = (19397, 1057196, 360675) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 70 29 29 13 80 16 0 = 353924 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 70 29 29 13 16 0 353924 = 401643 := by decide +kernel
private theorem hTR_h0 : triRankFastB 70 95 29 29 13 = 401643 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 95 29 29 13 124 1 15 cML_h0 rIL_h0 238 40 113 0 0 = (385617, 2277048) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 95 29 29 13 124 1 15 cML_h0 rIL_h0 238 40 73 385617 2277048 = (878612, 15668932) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 95 29 29 13 124 1 15 cML_h0 rIL_h0 238 40 33 878612 15668932 = (1005903, 23420958) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 95 29 29 13 124 1 15 cML_h0 rIL_h0 238 33 0 1005903 23420958 = (1005921, 23422631) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 95 29 29 13 124 1 = (1005921, 23422631) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 29 + 124 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1101 1250 2 ⟨70, 95, 29, 29, 13, 1, 90⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=137, D=186, w=60, t=60, u=29, g=18, A=151
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931]
private theorem hMF_h1 : cFastB 60 60 29 246 60 60 = 960 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 29 246 (nmin (186 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 960 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 186 60 60 29 = (150720, 16200880, 5847565) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 137 60 60 29 80 107 0 = 816425 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 137 60 60 29 80 27 816425 = 5578025 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 137 60 60 29 27 0 5578025 = 6007370 := by decide +kernel
private theorem hTR_h1 : triRankFastB 137 186 60 60 29 = 6007370 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 40 266 0 0 = (895251, 19710654) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 40 226 895251 19710654 = (5094377, 145855630) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 40 186 5094377 145855630 = (8667577, 370547430) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 40 146 8667577 370547430 = (10704777, 578503230) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 40 106 10704777 578503230 = (11270148, 656688982) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 40 66 11270148 656688982 = (11273042, 657193807) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 40 26 11273042 657193807 = (11273042, 657193807) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 186 60 60 29 246 18 30 cML_h1 rIL_h1 960 26 0 11273042 657193807 = (11273042, 657193807) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 186 60 60 29 246 18 = (11273042, 657193807) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1101 1250 2 ⟨137, 186, 60, 60, 29, 18, 151⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
