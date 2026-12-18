import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win13.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=61756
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
private theorem row_o0_ok : rowCheck win13.lo win13.hi 1 (win13.ones 0) = true := by
  change rowCheck 2881 2920 1 ⟨106, 144, 46, 46, 21, 0, 61756⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win13.o1: S=119, D=162, w=51, t=51, u=24, g=1, A=98742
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
private theorem row_o1_ok : rowCheck win13.lo win13.hi 1 (win13.ones 1) = true := by
  change rowCheck 2881 2920 1 ⟨119, 162, 51, 51, 24, 1, 98742⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win13.o2: S=132, D=180, w=56, t=56, u=27, g=2, A=323142
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 27 236 56 56 = 840 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 27 236 (nmin (180 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 840 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 180 56 56 27 = (128520, 13307210, 4656778) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 56 56 27 80 101 0 = 703693 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 56 56 27 80 21 703693 = 4731902 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 56 56 27 21 0 4731902 = 4939109 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 180 56 56 27 = 4939109 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 252 0 0 = (954751, 5742028) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 212 954751 5742028 = (5205436, 59912012) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 172 5205436 59912012 = (8964033, 209909109) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 132 8964033 209909109 = (11390993, 400823509) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 92 11390993 400823509 = (12482609, 527709137) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 52 12482609 527709137 = (12611257, 546793957) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 12 12611257 546793957 = (12611257, 546793957) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 12 0 12611257 546793957 = (12611257, 546793957) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 180 56 56 27 236 2 = (12611257, 546793957) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win13.lo win13.hi 1 (win13.ones 2) = true := by
  change rowCheck 2881 2920 1 ⟨132, 180, 56, 56, 27, 2, 323142⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win13.o3: S=144, D=196, w=61, t=61, u=29, g=3, A=120324
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 61 29 257 61 61 = 990 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 29 257 (nmin (196 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 990 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 196 61 61 29 = (164835, 18585600, 6505230) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 61 61 29 80 117 0 = 760889 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 61 61 29 80 37 760889 = 5865576 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 61 61 29 37 0 5865576 = 6923466 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 196 61 61 29 = 6923466 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 40 278 0 0 = (1044001, 7319114) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 40 238 1044001 7319114 = (6217081, 73547241) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 40 198 6217081 73547241 = (11293836, 263097760) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 40 158 11293836 263097760 = (14818436, 530213060) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 40 118 14818436 530213060 = (16759181, 752220225) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 40 78 16759181 752220225 = (17271621, 828862381) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 40 38 17271621 828862381 = (17275981, 829661092) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 196 61 61 29 257 3 31 cML_o3 rIL_o3 990 38 0 17275981 829661092 = (17275981, 829661092) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 196 61 61 29 257 3 = (17275981, 829661092) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 257 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win13.lo win13.hi 1 (win13.ones 3) = true := by
  change rowCheck 2881 2920 1 ⟨144, 196, 61, 61, 29, 3, 120324⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win13.o4: S=156, D=212, w=67, t=67, u=31, g=4, A=11274
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 31 279 67 67 = 1184 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 31 279 (nmin (212 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1184 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 212 67 67 31 = (212528, 25969856, 9198608) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 67 67 31 80 133 0 = 853855 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 67 67 31 80 53 853855 = 6871719 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 67 67 31 53 0 6871719 = 9660251 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 212 67 67 31 = 9660251 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 306 0 0 = (1133251, 9074700) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 266 1133251 9074700 = (7294043, 88570851) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 226 7294043 88570851 = (14148614, 322212506) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 186 14148614 322212506 = (19190169, 683280853) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 146 19190169 683280853 = (22337329, 1031852733) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 106 22337329 1031852733 = (23631874, 1223457795) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 66 23631874 1223457795 = (23754843, 1245678186) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 40 26 23754843 1245678186 = (23754843, 1245678186) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 212 67 67 31 279 4 34 cML_o4 rIL_o4 1184 26 0 23754843 1245678186 = (23754843, 1245678186) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 212 67 67 31 279 4 = (23754843, 1245678186) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 279 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win13.lo win13.hi 1 (win13.ones 4) = true := by
  change rowCheck 2881 2920 1 ⟨156, 212, 67, 67, 31, 4, 11274⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win13.o5: S=176, D=239, w=76, t=76, u=36, g=5, A=2886
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 76 76 36 315 76 76 = 1517 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 36 315 (nmin (239 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1517 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 76 76 36 = (306434, 42248450, 15070914) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 76 76 36 80 160 0 = 971785 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 76 76 36 80 80 971785 = 8023003 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 76 76 36 80 0 8023003 = 15702057 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 76 76 36 = 15702057 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 351 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 311 1287951 11596065 = (8889117, 111047641) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 271 8889117 111047641 = (19371540, 414517748) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 231 19371540 414517748 = (27680406, 945923508) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 191 27680406 945923508 = (33565906, 1554486808) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 151 33565906 1554486808 = (37024287, 2046521073) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 111 37024287 2046521073 = (38223217, 2261127025) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 71 38223217 2261127025 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 31 38288777 2275049497 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 31 0 38288777 2275049497 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 76 76 36 315 5 = (38288777, 2275049497) := by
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
private theorem row_o5_ok : rowCheck win13.lo win13.hi 1 (win13.ones 5) = true := by
  change rowCheck 2881 2920 1 ⟨176, 239, 76, 76, 36, 5, 2886⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win13.o6: S=193, D=262, w=84, t=84, u=37, g=6, A=2369
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1158, 1194, 1229, 1263, 1296, 1328, 1359, 1389, 1418, 1446, 1473, 1499, 1524, 1548, 1571, 1593, 1614, 1634, 1653, 1671, 1688, 1704, 1719, 1733, 1746, 1758, 1769, 1779, 1788, 1796, 1803, 1809, 1814, 1818, 1821, 1823]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o6 : cFastB 84 84 37 346 84 84 = 1824 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1824 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 84 84 37 346 (nmin (262 + 1) 84) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1824 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 262 84 84 37 = (403104, 60987112, 21798681) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 193 84 84 37 80 183 0 = 1073190 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 193 84 84 37 80 103 1073190 = 8872090 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 193 84 84 37 80 23 8872090 = 22213780 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 193 84 84 37 23 0 22213780 = 22619730 := by decide +kernel
private theorem hTR_o6 : triRankFastB 193 262 84 84 37 = 22619730 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 390 0 0 = (1418851, 14189474) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 350 1418851 14189474 = (9925280, 133205604) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 310 9925280 133205604 = (24091572, 500259087) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 270 24091572 500259087 = (35923830, 1186286686) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 230 35923830 1186286686 = (44865150, 2055305246) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 190 44865150 2055305246 = (50888070, 2877927006) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 150 50888070 2877927006 = (54009450, 3423991912) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 110 54009450 3423991912 = (54772160, 3584894847) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 70 54772160 3584894847 = (54778900, 3586561884) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 30 54778900 3586561884 = (54778900, 3586561884) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 30 0 54778900 3586561884 = (54778900, 3586561884) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 262 84 84 37 346 6 = (54778900, 3586561884) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 84 + 346 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win13.lo win13.hi 1 (win13.ones 6) = true := by
  change rowCheck 2881 2920 1 ⟨193, 262, 84, 84, 37, 6, 2369⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win13.o7: S=206, D=285, w=88, t=88, u=41, g=7, A=4606
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 41 373 88 88 = 2016 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 41 373 (nmin (285 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2016 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 285 88 88 41 = (487872, 79913400, 27798134) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 206 88 88 41 80 206 0 = 867151 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 206 88 88 41 80 126 867151 = 8230959 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 206 88 88 41 80 46 8230959 = 25682015 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 206 88 88 41 46 0 25682015 = 28658016 := by decide +kernel
private theorem hTR_o7 : triRankFastB 206 285 88 88 41 = 28658016 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 80 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 206 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 421 0 0 = (1549751, 17044683) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 381 1549751 17044683 = (10920391, 157322913) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 341 10920391 157322913 = (28112348, 590461242) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 301 28112348 590461242 = (43070635, 1425329081) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 261 43070635 1425329081 = (54854755, 2542523841) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 221 54854755 2542523841 = (63413275, 3692829001) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 181 63413275 3692829001 = (68746196, 4618196757) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 141 68746196 4618196757 = (70989091, 5091802607) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 101 70989091 5091802607 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 61 71276850 5162528938 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 21 71276850 5162528938 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 21 0 71276850 5162528938 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 285 88 88 41 373 7 = (71276850, 5162528938) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 373 = 40 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 421 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win13.lo win13.hi 1 (win13.ones 7) = true := by
  change rowCheck 2881 2920 1 ⟨206, 285, 88, 88, 41, 7, 4606⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win13.o8: S=209, D=288, w=96, t=96, u=43, g=8, A=7802
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1430, 1473, 1515, 1556, 1596, 1635, 1673, 1710, 1746, 1781, 1815, 1848, 1880, 1911, 1941, 1970, 1998, 2025, 2051, 2076, 2100, 2123, 2145, 2166, 2186, 2205, 2223, 2240, 2256, 2271, 2285, 2298, 2310, 2321, 2331, 2340, 2348, 2355, 2361, 2366, 2370, 2373, 2375]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342]
private theorem hMF_o8 : cFastB 96 96 43 384 96 96 = 2376 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2376 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 96 96 43 384 (nmin (288 + 1) 96) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2376 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 288 96 96 43 = (572616, 95719338, 35416722) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 209 96 96 43 80 209 0 = 1208331 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 209 96 96 43 80 129 1208331 = 10070049 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 209 96 96 43 80 49 10070049 = 30241595 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 209 96 96 43 49 0 30241595 = 33838650 := by decide +kernel
private theorem hTR_o8 : triRankFastB 209 288 96 96 43 = 33838650 := by
  apply triRankFastB_of_chunk
  rw [show 288 + 1 = 80 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 209 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 440 0 0 = (1561651, 18736912) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 400 1561651 18736912 = (11010591, 169623282) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 360 11010591 169623282 = (30513222, 632637616) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 320 30513222 632637616 = (48584388, 1542744596) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 280 48584388 1542744596 = (63014346, 2814835208) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 240 63014346 2814835208 = (73643186, 4173050168) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 200 73643186 4173050168 = (80470426, 5313322728) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 160 80470426 5313322728 = (83615146, 5958209351) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 120 83615146 5958209351 = (84191676, 6097154712) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 80 84191676 6097154712 = (84191827, 6097197456) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 40 84191827 6097197456 = (84191827, 6097197456) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 0 84191827 6097197456 = (84191827, 6097197456) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 288 96 96 43 384 8 = (84191827, 6097197456) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 96 + 384 = 40 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 440 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win13.lo win13.hi 1 (win13.ones 8) = true := by
  change rowCheck 2881 2920 1 ⟨209, 288, 96, 96, 43, 8, 7802⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win13.o9: S=173, D=236, w=72, t=72, u=30, g=1, A=757
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 898, 927, 955, 982, 1008, 1033, 1057, 1080, 1102, 1123, 1143, 1162, 1180, 1197, 1213, 1228, 1242, 1255, 1267, 1278, 1288, 1297, 1305, 1312, 1318, 1323, 1327, 1330, 1332]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329]
private theorem hMF_o9 : cFastB 72 72 30 308 72 72 = 1333 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1333 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 72 30 308 (nmin (236 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1333 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 236 72 72 30 = (267933, 36282927, 12355701) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 173 72 72 30 80 157 0 = 794944 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 173 72 72 30 80 77 794944 = 6966533 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 173 72 72 30 77 0 6966533 = 13516895 := by decide +kernel
private theorem hTR_o9 : triRankFastB 173 236 72 72 30 = 13516895 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 340 0 0 = (1293901, 6473850) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 300 1293901 6473850 = (8704650, 75617724) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 260 8704650 75617724 = (18065205, 311467873) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 220 18065205 311467873 = (25570142, 755191094) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 180 25570142 755191094 = (30947202, 1285056774) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 140 30947202 1285056774 = (34191496, 1731087894) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 100 34191496 1731087894 = (35410216, 1943585929) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 60 35410216 1943585929 = (35498252, 1961835069) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 40 20 35498252 1961835069 = (35498252, 1961835069) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 236 72 72 30 308 1 36 cML_o9 rIL_o9 1333 20 0 35498252 1961835069 = (35498252, 1961835069) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 236 72 72 30 308 1 = (35498252, 1961835069) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 308 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win13.lo win13.hi 1 (win13.ones 9) = true := by
  change rowCheck 2881 2920 1 ⟨173, 236, 72, 72, 30, 1, 757⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win13.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=70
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
private theorem row_h0_ok : rowCheck win13.lo win13.hi 2 (win13.h0) = true := by
  change rowCheck 2881 2920 2 ⟨39, 53, 16, 16, 7, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win13.h1: S=102, D=139, w=45, t=45, u=21, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 340, 360, 379, 397, 414, 430, 445, 459, 472, 484, 495, 505, 514, 522, 529, 535, 540, 544, 547, 549]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 45 45 21 184 45 45 = 550 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 550 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 21 184 (nmin (139 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 550 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 139 45 45 21 = (64625, 5193100, 1873795) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 45 45 21 80 60 0 = 622810 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 45 45 21 60 0 622810 = 1911464 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 139 45 45 21 = 1911464 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 189 0 0 = (651301, 10442549) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 149 651301 10442549 = (2508010, 67738759) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 109 2508010 67738759 = (3527970, 137749739) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 69 3527970 137749739 = (3734707, 158925477) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 40 29 3734707 158925477 = (3734707, 158925477) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 139 45 45 21 184 12 23 cML_h1 rIL_h1 550 29 0 3734707 158925477 = (3734707, 158925477) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 139 45 45 21 184 12 = (3734707, 158925477) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 184 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win13.lo win13.hi 2 (win13.h1) = true := by
  change rowCheck 2881 2920 2 ⟨102, 139, 45, 45, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win13_ok : windowCheck win13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
