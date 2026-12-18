import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win14.o0: S=106, D=144, w=45, t=45, u=20, g=0, A=66781
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 189 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 189 (nmin (144 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 45 45 20 = (66885, 5542810, 1934380) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 45 45 20 80 65 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 45 45 20 65 0 595365 = 2076855 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 45 45 20 = 2076855 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 194 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 154 752451 3028800 = (3088442, 35169181) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 114 3088442 35169181 = (4707947, 110260201) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 74 4707947 110260201 = (5455863, 173138167) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 34 5455863 173138167 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 34 0 5541973 183079846 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 45 45 20 189 0 = (5541973, 183079846) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win14.lo win14.hi 1 (win14.ones 0) = true := by
  change rowCheck 3431 3607 1 ⟨106, 144, 45, 45, 20, 0, 66781⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win14.o1: S=120, D=163, w=52, t=52, u=24, g=1, A=39152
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
private theorem row_o1_ok : rowCheck win14.lo win14.hi 1 (win14.ones 1) = true := by
  change rowCheck 3431 3607 1 ⟨120, 163, 52, 52, 24, 1, 39152⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win14.o2: S=134, D=182, w=59, t=59, u=27, g=2, A=61538
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 27 241 59 59 = 924 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 27 241 (nmin (182 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 924 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 182 59 59 27 = (141834, 14926912, 5393906) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 134 59 59 27 80 103 0 = 805099 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 134 59 59 27 80 23 805099 = 5252453 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 134 59 59 27 23 0 5252453 = 5522703 := by decide +kernel
private theorem hTR_o2 : triRankFastB 134 182 59 59 27 = 5522703 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 40 260 0 0 = (966651, 5813106) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 40 220 966651 5813106 = (5533428, 60967490) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 40 180 5533428 60967490 = (9797583, 218847833) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 40 140 9797583 218847833 = (12609863, 430878913) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 40 100 12609863 430878913 = (13949867, 582656613) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 40 60 13949867 582656613 = (14153804, 612468854) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 40 20 14153804 612468854 = (14153804, 612468854) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 182 59 59 27 241 2 30 cML_o2 rIL_o2 924 20 0 14153804 612468854 = (14153804, 612468854) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 182 59 59 27 241 2 = (14153804, 612468854) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 241 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win14.lo win14.hi 1 (win14.ones 2) = true := by
  change rowCheck 3431 3607 1 ⟨134, 182, 59, 59, 27, 2, 61538⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win14.o3: S=149, D=203, w=64, t=64, u=30, g=3, A=79726
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 64 30 267 64 64 = 1085 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 64 30 267 (nmin (203 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1085 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 64 64 30 = (186620, 21829115, 7720550) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 64 64 30 80 124 0 = 806915 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 64 64 30 80 44 806915 = 6375069 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 64 64 30 44 0 6375069 = 8079919 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 203 64 64 30 = 8079919 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 291 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 251 1085651 7609537 = (6744561, 76988548) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 211 6744561 76988548 = (12671784, 282203390) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 171 12671784 282203390 = (16921884, 590311890) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 131 16921884 590311890 = (19435984, 870396390) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 91 19435984 870396390 = (20300269, 998127284) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 51 20300269 998127284 = (20337864, 1004898099) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 40 11 20337864 1004898099 = (20337864, 1004898099) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 64 64 30 267 3 32 cML_o3 rIL_o3 1085 11 0 20337864 1004898099 = (20337864, 1004898099) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 64 64 30 267 3 = (20337864, 1004898099) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 267 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win14.lo win14.hi 1 (win14.ones 3) = true := by
  change rowCheck 3431 3607 1 ⟨149, 203, 64, 64, 30, 3, 79726⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win14.o4: S=163, D=222, w=70, t=70, u=32, g=4, A=99674
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 32 292 70 70 = 1287 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 32 292 (nmin (222 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1287 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 70 70 32 = (241956, 30951492, 10935056) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 163 70 70 32 80 143 0 = 867745 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 163 70 70 32 80 63 867745 = 7184807 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 163 70 70 32 63 0 7184807 = 11459057 := by decide +kernel
private theorem hTR_o4 : triRankFastB 163 222 70 70 32 = 11459057 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 322 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 282 1192751 9549090 = (7911835, 93800434) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 242 7911835 93800434 = (15931335, 347992755) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 202 15931335 347992755 = (22023615, 764436507) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 162 22023615 764436507 = (26056995, 1198757407) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 122 26056995 1198757407 = (28041940, 1488061659) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 82 28041940 1488061659 = (28414550, 1555149778) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 42 28414550 1555149778 = (28414571, 1555154391) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 40 2 28414571 1555154391 = (28414571, 1555154391) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 70 70 32 292 4 35 cML_o4 rIL_o4 1287 2 0 28414571 1555154391 = (28414571, 1555154391) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 70 70 32 292 4 = (28414571, 1555154391) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 292 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win14.lo win14.hi 1 (win14.ones 4) = true := by
  change rowCheck 3431 3607 1 ⟨163, 222, 70, 70, 32, 4, 99674⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win14.o5: S=176, D=239, w=76, t=76, u=35, g=5, A=98849
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476]
private theorem hMF_o5 : cFastB 76 76 35 315 76 76 = 1512 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 35 315 (nmin (239 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1512 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 76 76 35 = (305424, 42108570, 14996184) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 76 76 35 80 160 0 = 968265 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 76 76 35 80 80 968265 = 7996373 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 76 76 35 80 0 7996373 = 15650747 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 76 76 35 = 15650747 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 351 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 311 1287951 11596065 = (8883047, 111044425) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 271 8883047 111044425 = (19326282, 414231613) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 231 19326282 414231613 = (27602836, 944294915) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 191 27602836 944294915 = (33463956, 1550869875) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 151 33463956 1550869875 = (36905957, 2040901400) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 111 36905957 2040901400 = (38096507, 2254133654) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 71 38096507 2254133654 = (38160868, 2267809819) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 40 31 38160868 2267809819 = (38160868, 2267809819) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 76 76 35 315 5 38 cML_o5 rIL_o5 1512 31 0 38160868 2267809819 = (38160868, 2267809819) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 76 76 35 315 5 = (38160868, 2267809819) := by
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
private theorem row_o5_ok : rowCheck win14.lo win14.hi 1 (win14.ones 5) = true := by
  change rowCheck 3431 3607 1 ⟨176, 239, 76, 76, 35, 5, 98849⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win14.o6: S=189, D=257, w=82, t=82, u=37, g=6, A=90303
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1082, 1118, 1153, 1187, 1220, 1252, 1283, 1313, 1342, 1370, 1397, 1423, 1448, 1472, 1495, 1517, 1538, 1558, 1577, 1595, 1612, 1628, 1643, 1657, 1670, 1682, 1693, 1703, 1712, 1720, 1727, 1733, 1738, 1742, 1745, 1747]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 82 82 37 339 82 82 = 1748 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1748 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 82 82 37 339 (nmin (257 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1748 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 257 82 82 37 = (379316, 56258943, 20067857) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 189 82 82 37 80 178 0 = 1029739 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 189 82 82 37 80 98 1029739 = 8599665 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 189 82 82 37 80 18 8599665 = 20614201 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 189 82 82 37 18 0 20614201 = 20815126 := by decide +kernel
private theorem hTR_o6 : triRankFastB 189 257 82 82 37 = 20815126 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 381 0 0 = (1389101, 13892779) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 341 1389101 13892779 = (9699845, 130206659) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 301 9699845 130206659 = (22968257, 486662772) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 261 22968257 486662772 = (33886748, 1141027144) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 221 33886748 1141027144 = (42025508, 1949023904) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 181 42025508 1949023904 = (47367468, 2689343864) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 141 47367468 2689343864 = (49946207, 3144881928) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 101 49946207 3144881928 = (50442307, 3249963327) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 61 50442307 3249963327 = (50442505, 3250013158) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 40 21 50442505 3250013158 = (50442505, 3250013158) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 257 82 82 37 339 6 41 cML_o6 rIL_o6 1748 21 0 50442505 3250013158 = (50442505, 3250013158) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 257 82 82 37 339 6 = (50442505, 3250013158) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 82 + 339 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win14.lo win14.hi 1 (win14.ones 6) = true := by
  change rowCheck 3431 3607 1 ⟨189, 257, 82, 82, 37, 6, 90303⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win14.o7: S=201, D=273, w=88, t=88, u=41, g=7, A=64315
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 41 361 88 88 = 2016 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 41 361 (nmin (273 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2016 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 273 88 88 41 = (463680, 73151736, 26385842) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 201 88 88 41 80 194 0 = 1141962 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 201 88 88 41 80 114 1141962 = 9415356 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 201 88 88 41 80 34 9415356 = 25785675 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 201 88 88 41 34 0 25785675 = 27044100 := by decide +kernel
private theorem hTR_o7 : triRankFastB 201 273 88 88 41 = 27044100 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 80 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 194 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 409 0 0 = (1478351, 16261215) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 369 1478351 16261215 = (10379191, 149584245) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 329 10379191 149584245 = (26621600, 558851346) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 289 26621600 558851346 = (40612207, 1339040069) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 249 40612207 1339040069 = (51428647, 2363465709) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 209 51428647 2363465709 = (59019487, 3382294549) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 169 59019487 3382294549 = (63387058, 4137934178) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 129 63387058 4137934178 = (64861228, 4447562949) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 89 64861228 4447562949 = (64944498, 4467924454) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 49 64944498 4467924454 = (64944498, 4467924454) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 40 9 64944498 4467924454 = (64944498, 4467924454) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 273 88 88 41 361 7 44 cML_o7 rIL_o7 2016 9 0 64944498 4467924454 = (64944498, 4467924454) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 273 88 88 41 361 7 = (64944498, 4467924454) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 361 = 40 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 409 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win14.lo win14.hi 1 (win14.ones 7) = true := by
  change rowCheck 3431 3607 1 ⟨201, 273, 88, 88, 41, 7, 64315⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win14.o8: S=213, D=290, w=93, t=93, u=43, g=8, A=788051
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238, 2241, 2243]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196]
private theorem hMF_o8 : cFastB 93 93 43 383 93 93 = 2244 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2244 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 93 43 383 (nmin (290 + 1) 93) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2244 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 290 93 93 43 = (548658, 91887686, 32991244) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 213 93 93 43 80 211 0 = 1159413 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 213 93 93 43 80 131 1159413 = 9742332 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 213 93 93 43 80 51 9742332 = 29724080 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 213 93 93 43 51 0 29724080 = 33821525 := by decide +kernel
private theorem hTR_o8 : triRankFastB 213 290 93 93 43 = 33821525 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 80 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 211 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 436 0 0 = (1573551, 18879390) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 396 1573551 18879390 = (11100791, 171003260) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 356 11100791 171003260 = (30063742, 636989425) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 316 30063742 636989425 = (47204268, 1544865342) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 276 47204268 1544865342 = (60856493, 2792626404) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 236 60856493 2792626404 = (70918333, 4111095964) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 196 70918333 4111095964 = (77389773, 5213043924) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 156 77389773 5213043924 = (80369669, 5833734531) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 116 80369669 5833734531 = (80903259, 5963908913) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 76 80903259 5963908913 = (80903307, 5963922663) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 40 36 80903307 5963922663 = (80903307, 5963922663) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 290 93 93 43 383 8 47 cML_o8 rIL_o8 2244 36 0 80903307 5963922663 = (80903307, 5963922663) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 290 93 93 43 383 8 = (80903307, 5963922663) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 93 + 383 = 40 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 436 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win14.lo win14.hi 1 (win14.ones 8) = true := by
  change rowCheck 3431 3607 1 ⟨213, 290, 93, 93, 43, 8, 788051⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win14.o9: S=163, D=221, w=72, t=72, u=33, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329]
private theorem hMF_o9 : cFastB 72 72 33 293 72 72 = 1360 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 72 33 293 (nmin (221 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1360 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 221 72 72 33 = (252960, 32349300, 11750910) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 163 72 72 33 80 142 0 = 984096 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 163 72 72 33 80 62 984096 = 7757630 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 163 72 72 33 62 0 7757630 = 11984135 := by decide +kernel
private theorem hTR_o9 : triRankFastB 163 221 72 72 33 = 11984135 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 325 0 0 = (1204651, 6030015) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 285 1204651 6030015 = (8111601, 70022052) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 245 8111601 70022052 = (16868711, 286565385) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 205 16868711 286565385 = (23736200, 688079995) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 165 23736200 688079995 = (28432800, 1147035995) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 125 28432800 1147035995 = (30958555, 1490765448) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 85 30958555 1490765448 = (31620365, 1604285216) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 45 31620365 1604285216 = (31627880, 1605833504) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 40 5 31627880 1605833504 = (31627880, 1605833504) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 221 72 72 33 293 1 36 cML_o9 rIL_o9 1360 5 0 31627880 1605833504 = (31627880, 1605833504) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 221 72 72 33 293 1 = (31627880, 1605833504) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 293 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win14.lo win14.hi 1 (win14.ones 9) = true := by
  change rowCheck 3431 3607 1 ⟨163, 221, 72, 72, 33, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win14.h0: S=33, D=45, w=13, t=13, u=6, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 40 31 0 0 = (47510, 491651) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 31 0 47510 491651 = (51623, 623879) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win14.lo win14.hi 2 (win14.h0) = true := by
  change rowCheck 3431 3607 2 ⟨33, 45, 13, 13, 6, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win14.h1: S=100, D=136, w=43, t=43, u=19, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497, 499]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem hMF_h1 : cFastB 43 43 19 179 43 43 = 500 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 500 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 43 43 19 179 (nmin (136 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 500 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 136 43 43 19 = (57750, 4526500, 1594010) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 100 43 43 19 80 57 0 = 578134 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 100 43 43 19 57 0 578134 = 1686634 := by decide +kernel
private theorem hTR_h1 : triRankFastB 100 136 43 43 19 = 1686634 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 136 43 43 19 179 12 22 cML_h1 rIL_h1 500 40 182 0 0 = (633451, 10157432) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 136 43 43 19 179 12 22 cML_h1 rIL_h1 500 40 142 633451 10157432 = (2262536, 62843203) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 136 43 43 19 179 12 22 cML_h1 rIL_h1 500 40 102 2262536 62843203 = (3108376, 122449203) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 136 43 43 19 179 12 22 cML_h1 rIL_h1 500 40 62 3108376 122449203 = (3245089, 136577840) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 136 43 43 19 179 12 22 cML_h1 rIL_h1 500 40 22 3245089 136577840 = (3245089, 136577840) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 136 43 43 19 179 12 22 cML_h1 rIL_h1 500 22 0 3245089 136577840 = (3245089, 136577840) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 136 43 43 19 179 12 = (3245089, 136577840) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win14.lo win14.hi 2 (win14.h1) = true := by
  change rowCheck 3431 3607 2 ⟨100, 136, 43, 43, 19, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win14_ok : windowCheck win14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
