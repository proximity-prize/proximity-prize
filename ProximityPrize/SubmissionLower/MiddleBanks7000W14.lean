import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win14.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=35789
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
  change rowCheck 3091 3155 1 ⟨108, 147, 47, 47, 21, 0, 35789⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win14.o1: S=122, D=166, w=53, t=53, u=24, g=1, A=25617
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_o1 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 232 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 192 877401 4402620 = (4459340, 48535410) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 152 4459340 48535410 = (7414106, 168410380) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 112 7414106 168410380 = (9176066, 307937640) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 72 9176066 307937640 = (9779455, 377525677) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 32 9779455 377525677 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 32 0 9799735 380500186 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 166 53 53 24 219 1 = (9799735, 380500186) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win14.lo win14.hi 1 (win14.ones 1) = true := by
  change rowCheck 3091 3155 1 ⟨122, 166, 53, 53, 24, 1, 25617⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win14.o2: S=135, D=184, w=58, t=58, u=28, g=2, A=130037
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 58 58 28 242 58 58 = 899 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 28 242 (nmin (184 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 899 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 184 58 58 28 = (140244, 14868561, 5262282) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 58 58 28 80 105 0 = 744126 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 58 58 28 80 25 744126 = 5159960 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 58 58 28 25 0 5159960 = 5502185 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 184 58 58 28 = 5502185 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 40 260 0 0 = (978551, 5884184) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 40 220 978551 5884184 = (5537849, 61747918) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 40 180 5537849 61747918 = (9743841, 221197634) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 40 140 9743841 221197634 = (12532421, 434448574) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 40 100 12532421 434448574 = (13886782, 589434490) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 40 60 13886782 589434490 = (14106555, 621841472) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 40 20 14106555 621841472 = (14106555, 621841472) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 184 58 58 28 242 2 29 cML_o2 rIL_o2 899 20 0 14106555 621841472 = (14106555, 621841472) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 184 58 58 28 242 2 = (14106555, 621841472) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win14.lo win14.hi 1 (win14.ones 2) = true := by
  change rowCheck 3091 3155 1 ⟨135, 184, 58, 58, 28, 2, 130037⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win14.o3: S=147, D=200, w=64, t=64, u=31, g=3, A=52686
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 64 31 264 64 64 = 1088 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 64 31 264 (nmin (200 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1088 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 200 64 64 31 = (183872, 21230416, 7614384) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 147 64 64 31 80 121 0 = 841075 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 147 64 64 31 80 41 841075 = 6431725 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 147 64 64 31 41 0 6431725 = 7848523 := by decide +kernel
private theorem hTR_o3 : triRankFastB 147 200 64 64 31 = 7848523 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 288 0 0 = (1067801, 7485070) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 248 1067801 7485070 = (6630887, 75600523) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 208 6630887 75600523 = (12446520, 276476150) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 168 12446520 276476150 = (16580400, 575686270) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 128 16580400 575686270 = (18973485, 841780260) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 88 18973485 841780260 = (19738165, 954379917) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 48 19738165 954379917 = (19761573, 958588602) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 40 8 19761573 958588602 = (19761573, 958588602) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 200 64 64 31 264 3 32 cML_o3 rIL_o3 1088 8 0 19761573 958588602 = (19761573, 958588602) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 200 64 64 31 264 3 = (19761573, 958588602) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win14.lo win14.hi 1 (win14.ones 3) = true := by
  change rowCheck 3091 3155 1 ⟨147, 200, 64, 64, 31, 3, 52686⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win14.o4: S=160, D=217, w=69, t=69, u=33, g=4, A=230272
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 33 286 69 69 = 1258 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 33 286 (nmin (217 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1258 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 217 69 69 33 = (230843, 28896260, 10307491) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 160 69 69 33 80 138 0 = 901546 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 160 69 69 33 80 58 901546 = 7239261 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 160 69 69 33 58 0 7239261 = 10777538 := by decide +kernel
private theorem hTR_o4 : triRankFastB 160 217 69 69 33 = 10777538 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 315 0 0 = (1163001, 9311895) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 275 1163001 9311895 = (7650360, 91220311) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 235 7650360 91220311 = (15226360, 336340347) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 195 15226360 336340347 = (20903398, 729822917) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 155 20903398 729822917 = (24567758, 1127605297) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 115 24567758 1127605297 = (26241907, 1372477678) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 75 26241907 1372477678 = (26481703, 1415567046) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 40 35 26481703 1415567046 = (26481703, 1415567046) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 217 69 69 33 286 4 35 cML_o4 rIL_o4 1258 35 0 26481703 1415567046 = (26481703, 1415567046) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 217 69 69 33 286 4 = (26481703, 1415567046) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 286 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win14.lo win14.hi 1 (win14.ones 4) = true := by
  change rowCheck 3091 3155 1 ⟨160, 217, 69, 69, 33, 4, 230272⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win14.o5: S=172, D=234, w=74, t=74, u=36, g=5, A=151601
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 74 74 36 308 74 74 = 1443 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 74 74 36 308 (nmin (234 + 1) 74) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1443 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 234 74 74 36 = (285714, 38540606, 13696660) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 172 74 74 36 80 155 0 = 927996 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 172 74 74 36 80 75 927996 = 7725636 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 172 74 74 36 75 0 7725636 = 14287438 := by decide +kernel
private theorem hTR_o5 : triRankFastB 172 234 74 74 36 = 14287438 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 342 0 0 = (1258201, 11329120) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 302 1258201 11329120 = (8605771, 108235673) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 262 8605771 108235673 = (18262555, 400933647) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 222 18262555 400933647 = (25808209, 899710500) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 182 25808209 899710500 = (31046709, 1452582640) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 142 31046709 1452582640 = (33977289, 1875187214) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 102 33977289 1875187214 = (34841769, 2031065458) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 62 34841769 2031065458 = (34862985, 2035610064) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 40 22 34862985 2035610064 = (34862985, 2035610064) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 234 74 74 36 308 5 37 cML_o5 rIL_o5 1443 22 0 34862985 2035610064 = (34862985, 2035610064) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 234 74 74 36 308 5 = (34862985, 2035610064) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 74 + 308 = 40 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 342 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win14.lo win14.hi 1 (win14.ones 5) = true := by
  change rowCheck 3091 3155 1 ⟨172, 234, 74, 74, 36, 5, 151601⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win14.o6: S=182, D=247, w=80, t=80, u=39, g=6, A=419531
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 939, 977, 1014, 1050, 1085, 1119, 1152, 1184, 1215, 1245, 1274, 1302, 1329, 1355, 1380, 1404, 1427, 1449, 1470, 1490, 1509, 1527, 1544, 1560, 1575, 1589, 1602, 1614, 1625, 1635, 1644, 1652, 1659, 1665, 1670, 1674, 1677, 1679]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 80 39 327 80 80 = 1680 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1680 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 39 327 (nmin (247 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1680 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 247 80 80 39 = (349440, 49909300, 18103720) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 182 80 80 39 80 168 0 = 1070316 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 182 80 80 39 80 88 1070316 = 8676075 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 182 80 80 39 80 8 8676075 = 18446045 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 182 80 80 39 8 0 18446045 = 18467255 := by decide +kernel
private theorem hTR_o6 : triRankFastB 182 247 80 80 39 = 18467255 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 80 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 168 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 367 0 0 = (1329601, 13299389) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 327 1329601 13299389 = (9251691, 124210329) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 287 9251691 124210329 = (21346772, 460836824) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 247 21346772 460836824 = (31104428, 1063686648) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 207 31104428 1063686648 = (38184228, 1780000848) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 167 38184228 1780000848 = (42576028, 2396075048) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 127 42576028 2396075048 = (44378042, 2716278599) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 87 44378042 2716278599 = (44575018, 2757940143) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 47 44575018 2757940143 = (44575018, 2757940143) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 40 7 44575018 2757940143 = (44575018, 2757940143) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 247 80 80 39 327 6 40 cML_o6 rIL_o6 1680 7 0 44575018 2757940143 = (44575018, 2757940143) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 247 80 80 39 327 6 = (44575018, 2757940143) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 327 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win14.lo win14.hi 1 (win14.ones 6) = true := by
  change rowCheck 3091 3155 1 ⟨182, 247, 80, 80, 39, 6, 419531⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win14.o7: S=194, D=263, w=85, t=85, u=41, g=7, A=173133
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1070, 1110, 1149, 1187, 1224, 1260, 1295, 1329, 1362, 1394, 1425, 1455, 1484, 1512, 1539, 1565, 1590, 1614, 1637, 1659, 1680, 1700, 1719, 1737, 1754, 1770, 1785, 1799, 1812, 1824, 1835, 1845, 1854, 1862, 1869, 1875, 1880, 1884, 1887, 1889]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852]
private theorem hMF_o7 : cFastB 85 85 41 348 85 85 = 1890 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1890 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 85 85 41 348 (nmin (263 + 1) 85) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1890 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 263 85 85 41 = (418635, 63648270, 23044021) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 194 85 85 41 80 184 0 = 1133567 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 194 85 85 41 80 104 1133567 = 9227364 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 194 85 85 41 80 24 9227364 = 23159534 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 194 85 85 41 24 0 23159534 = 23619084 := by decide +kernel
private theorem hTR_o7 : triRankFastB 194 263 85 85 41 = 23619084 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 393 0 0 = (1418851, 15608325) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 353 1418851 15608325 = (9928191, 143135355) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 313 9928191 143135355 = (24558497, 530762550) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 273 24558497 530762550 = (36802618, 1249434572) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 233 36802618 1249434572 = (46050178, 2154990672) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 193 46050178 2154990672 = (52273738, 3009575572) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 153 52273738 3009575572 = (55490974, 3574753147) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 113 55490974 3574753147 = (56273164, 3740340777) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 73 56273164 3740340777 = (56280024, 3742043749) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 40 33 56280024 3742043749 = (56280024, 3742043749) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 263 85 85 41 348 7 43 cML_o7 rIL_o7 1890 33 0 56280024 3742043749 = (56280024, 3742043749) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 263 85 85 41 348 7 = (56280024, 3742043749) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 348 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win14.lo win14.hi 1 (win14.ones 7) = true := by
  change rowCheck 3091 3155 1 ⟨194, 263, 85, 85, 41, 7, 173133⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win14.o8: S=205, D=278, w=90, t=90, u=44, g=8, A=306472
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1169, 1212, 1254, 1295, 1335, 1374, 1412, 1449, 1485, 1520, 1554, 1587, 1619, 1650, 1680, 1709, 1737, 1764, 1790, 1815, 1839, 1862, 1884, 1905, 1925, 1944, 1962, 1979, 1995, 2010, 2024, 2037, 2049, 2060, 2070, 2079, 2087, 2094, 2100, 2105, 2109, 2112, 2114]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101]
private theorem hMF_o8 : cFastB 90 90 44 368 90 90 = 2115 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2115 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 44 368 (nmin (278 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2115 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 278 90 90 44 = (494910, 79555020, 28860960) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 205 90 90 44 80 199 0 = 1199000 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 205 90 90 44 80 119 1199000 = 9774299 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 205 90 90 44 80 39 9774299 = 27594749 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 205 90 90 44 39 0 27594749 = 29476239 := by decide +kernel
private theorem hTR_o8 : triRankFastB 205 278 90 90 44 = 29476239 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 418 0 0 = (1502151, 18024522) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 378 1502151 18024522 = (10559591, 162723392) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 338 10559591 162723392 = (27744206, 602184811) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 298 27744206 602184811 = (42772065, 1438893815) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 258 42772065 1438893815 = (54477125, 2545517355) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 218 54477125 2545517355 = (62798185, 3661329695) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 178 62798185 3661329695 = (67735870, 4515733083) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 138 67735870 4515733083 = (69555520, 4898537814) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 98 69555520 4898537814 = (69703773, 4934848160) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 58 69703773 4934848160 = (69703773, 4934848160) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 40 18 69703773 4934848160 = (69703773, 4934848160) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 278 90 90 44 368 8 45 cML_o8 rIL_o8 2115 18 0 69703773 4934848160 = (69703773, 4934848160) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 278 90 90 44 368 8 = (69703773, 4934848160) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 368 = 40 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 418 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win14.lo win14.hi 1 (win14.ones 8) = true := by
  change rowCheck 3091 3155 1 ⟨205, 278, 90, 90, 44, 8, 306472⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win14.o9: S=158, D=214, w=70, t=70, u=33, g=1, A=793
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257]
private theorem hMF_o9 : cFastB 70 70 33 284 70 70 = 1292 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 70 70 33 284 (nmin (214 + 1) 70) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1292 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 214 70 70 33 = (232560, 28813861, 10519022) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 158 70 70 33 80 135 0 = 976510 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 158 70 70 33 80 55 976510 = 7548393 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 158 70 70 33 55 0 7548393 = 10688752 := by decide +kernel
private theorem hTR_o9 : triRankFastB 158 214 70 70 33 = 10688752 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 314 0 0 = (1163001, 5822892) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 274 1163001 5822892 = (7711489, 67364415) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 234 7711489 67364415 = (15653642, 273255090) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 194 15653642 273255090 = (21754313, 642706411) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 154 21754313 642706411 = (25790113, 1045363651) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 114 25790113 1045363651 = (27774378, 1318619312) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 74 27774378 1318619312 = (28153078, 1383711450) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 40 34 28153078 1383711450 = (28153113, 1383718835) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 214 70 70 33 284 1 35 cML_o9 rIL_o9 1292 34 0 28153113 1383718835 = (28153113, 1383718835) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 214 70 70 33 284 1 = (28153113, 1383718835) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 70 + 284 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win14.lo win14.hi 1 (win14.ones 9) = true := by
  change rowCheck 3091 3155 1 ⟨158, 214, 70, 70, 33, 1, 793⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win14.h0: S=34, D=46, w=14, t=14, u=7, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 43, 49, 54, 58, 61, 63]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 7 60 14 14 = 64 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 64 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 7 60 (nmin (46 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 64 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 46 14 14 7 = (2560, 67504, 22848) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 34 14 14 7 47 0 0 = 26207 := by decide +kernel
private theorem hTR_h0 : triRankFastB 34 46 14 14 7 = 26207 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 46 14 14 7 60 1 8 cML_h0 rIL_h0 64 40 34 0 0 = (55450, 555493) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 46 14 14 7 60 1 8 cML_h0 rIL_h0 64 34 0 55450 555493 = (61524, 747137) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 46 14 14 7 60 1 = (61524, 747137) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 60 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win14.lo win14.hi 2 (win14.h0) = true := by
  change rowCheck 3091 3155 2 ⟨34, 46, 14, 14, 7, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win14.h1: S=127, D=172, w=56, t=56, u=27, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem hMF_h1 : cFastB 56 56 27 228 56 56 = 840 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 27 228 (nmin (172 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 840 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 172 56 56 27 = (121800, 12121130, 4407130) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 27 80 93 0 = 789233 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 27 80 13 789233 = 4456799 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 27 13 0 4456799 = 4510489 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 172 56 56 27 = 4510489 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 244 0 0 = (829801, 15783122) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 204 829801 15783122 = (4360818, 116083188) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 164 4360818 116083188 = (7079818, 286720388) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 124 7079818 286720388 = (8454823, 426237956) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 84 8454823 426237956 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 44 8675138 456052013 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 4 8675138 456052013 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 4 0 8675138 456052013 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 172 56 56 27 228 15 = (8675138, 456052013) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 228 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win14.lo win14.hi 2 (win14.h1) = true := by
  change rowCheck 3091 3155 2 ⟨127, 172, 56, 56, 27, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win14_ok : windowCheck win14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
