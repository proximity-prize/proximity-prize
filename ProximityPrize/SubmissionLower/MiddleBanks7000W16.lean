import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win16.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=66279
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
private theorem row_o0_ok : rowCheck win16.lo win16.hi 1 (win16.ones 0) = true := by
  change rowCheck 3011 3110 1 ⟨106, 144, 46, 46, 21, 0, 66279⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win16.o1: S=119, D=162, w=52, t=52, u=24, g=1, A=88099
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 214 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 214 (nmin (162 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 52 52 24 = (99325, 9292325, 3329700) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 52 52 24 80 83 0 = 701216 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 52 52 24 80 3 701216 = 3431666 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 52 52 24 3 0 3431666 = 3432841 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 52 52 24 = 3432841 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 226 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 186 853601 4284264 = (4242094, 46958002) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 146 4242094 46958002 = (6966483, 160090172) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 106 6966483 160090172 = (8535983, 285785172) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 66 8535983 285785172 = (9007822, 340302245) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 26 9007822 340302245 = (9015058, 341368663) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 26 0 9015058 341368663 = (9015058, 341368663) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 52 52 24 214 1 = (9015058, 341368663) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win16.lo win16.hi 1 (win16.ones 1) = true := by
  change rowCheck 3011 3110 1 ⟨119, 162, 52, 52, 24, 1, 88099⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win16.o2: S=132, D=179, w=58, t=58, u=27, g=2, A=44470
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 58 58 27 237 58 58 = 896 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 27 237 (nmin (179 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 896 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 58 58 27 = (135296, 14003360, 5063478) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 58 58 27 80 100 0 = 800356 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 58 58 27 80 20 800356 = 5020208 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 58 58 27 20 0 5020208 = 5201543 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 58 58 27 = 5201543 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 40 255 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 40 215 948801 5706489 = (5340816, 59643013) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 40 175 5340816 59643013 = (9351194, 211760970) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 40 135 9351194 211760970 = (11948874, 410249090) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 40 95 11948874 410249090 = (13123129, 544126890) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 40 55 13123129 544126890 = (13267689, 565282662) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 40 15 13267689 565282662 = (13267689, 565282662) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 58 58 27 237 2 29 cML_o2 rIL_o2 896 15 0 13267689 565282662 = (13267689, 565282662) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 58 58 27 237 2 = (13267689, 565282662) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 237 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win16.lo win16.hi 1 (win16.ones 2) = true := by
  change rowCheck 3011 3110 1 ⟨132, 179, 58, 58, 27, 2, 44470⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win16.o3: S=145, D=197, w=63, t=63, u=28, g=3, A=68406
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 28 260 63 63 = 1044 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 28 260 (nmin (197 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1044 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 197 63 63 28 = (173826, 19766748, 7047348) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 145 63 63 28 80 118 0 = 825798 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 145 63 63 28 80 38 825798 = 6195262 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 145 63 63 28 38 0 6195262 = 7335109 := by decide +kernel
private theorem hTR_o3 : triRankFastB 145 197 63 63 28 = 7335109 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 283 0 0 = (1049951, 7360603) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 243 1049951 7360603 = (6394246, 74124109) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 203 6394246 74124109 = (11821337, 267716289) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 163 11821337 267716289 = (15625977, 548216209) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 123 15625977 548216209 = (17760297, 788160529) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 83 17760297 788160529 = (18368147, 878135929) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 43 18368147 878135929 = (18377472, 879825806) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 3 18377472 879825806 = (18377472, 879825806) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 3 0 18377472 879825806 = (18377472, 879825806) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 197 63 63 28 260 3 = (18377472, 879825806) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win16.lo win16.hi 1 (win16.ones 3) = true := by
  change rowCheck 3011 3110 1 ⟨145, 197, 63, 63, 28, 3, 68406⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win16.o4: S=159, D=216, w=69, t=69, u=32, g=4, A=9503
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1254 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 159 69 69 32 80 137 0 = 898406 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 159 69 69 32 80 57 898406 = 7208325 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 159 69 69 32 57 0 7208325 = 10586153 := by decide +kernel
private theorem hTR_o4 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 314 0 0 = (1157051, 9264456) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 274 1157051 9264456 = (7598203, 90705334) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 234 7598203 90705334 = (15096381, 333849457) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 194 15096381 333849457 = (20701579, 722721305) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 154 20701579 722721305 = (24300499, 1113582685) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 114 24300499 1113582685 = (25918785, 1350266839) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 74 25918785 1350266839 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 34 26137524 1389547898 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 34 0 26137524 1389547898 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 216 69 69 32 285 4 = (26137524, 1389547898) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win16.lo win16.hi 1 (win16.ones 4) = true := by
  change rowCheck 3011 3110 1 ⟨159, 216, 69, 69, 32, 4, 9503⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win16.o5: S=180, D=246, w=77, t=77, u=36, g=5, A=3703
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 77 36 323 77 77 = 1554 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 36 323 (nmin (246 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1554 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 246 77 77 36 = (324009, 45887548, 16142138) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 180 77 77 36 80 167 0 = 902230 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 180 77 77 36 80 87 902230 = 7801384 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 180 77 77 36 80 7 7801384 = 16864074 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 180 77 77 36 7 0 16864074 = 16878816 := by decide +kernel
private theorem hTR_o5 : triRankFastB 180 246 77 77 36 = 16878816 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 360 0 0 = (1329601, 11969788) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 320 1329601 11969788 = (9223893, 114942948) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 280 9223893 114942948 = (20408281, 431671706) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 240 20408281 431671706 = (29391116, 997027066) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 200 29391116 997027066 = (35893036, 1662855246) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 160 35893036 1662855246 = (39908556, 2230966626) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 120 39908556 2230966626 = (41529906, 2520811785) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 80 41529906 2520811785 = (41692471, 2555317434) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 40 41692471 2555317434 = (41692471, 2555317434) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 0 41692471 2555317434 = (41692471, 2555317434) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 246 77 77 36 323 5 = (41692471, 2555317434) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 323 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win16.lo win16.hi 1 (win16.ones 5) = true := by
  change rowCheck 3011 3110 1 ⟨180, 246, 77, 77, 36, 5, 3703⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win16.o6: S=194, D=267, w=88, t=88, u=42, g=6, A=3983
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1160, 1201, 1241, 1280, 1318, 1355, 1391, 1426, 1460, 1493, 1525, 1556, 1586, 1615, 1643, 1670, 1696, 1721, 1745, 1768, 1790, 1811, 1831, 1850, 1868, 1885, 1901, 1916, 1930, 1943, 1955, 1966, 1976, 1985, 1993, 2000, 2006, 2011, 2015, 2018, 2020]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 42 355 88 88 = 2021 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2021 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 42 355 (nmin (267 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2021 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 267 88 88 42 = (452704, 70053923, 25776006) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 194 88 88 42 80 188 0 = 1102583 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 194 88 88 42 80 108 1102583 = 9263473 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 194 88 88 42 80 28 9263473 = 24226862 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 194 88 88 42 28 0 24226862 = 24932287 := by decide +kernel
private theorem hTR_o6 : triRankFastB 194 267 88 88 42 = 24932287 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 80 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 188 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 403 0 0 = (1448601, 14486169) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 363 1448601 14486169 = (10153691, 136206109) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 323 10153691 136206109 = (26063248, 515682110) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 283 26063248 515682110 = (39776906, 1250611970) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 243 39776906 1250611970 = (50321166, 2224060470) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 203 50321166 2224060470 = (57631826, 3187379370) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 163 57631826 3187379370 = (61716030, 3883256819) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 123 61716030 3883256819 = (62993430, 4147822409) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 83 62993430 4147822409 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 43 63045230 4160349005 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 3 63045230 4160349005 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 3 0 63045230 4160349005 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 267 88 88 42 355 6 = (63045230, 4160349005) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 355 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win16.lo win16.hi 1 (win16.ones 6) = true := by
  change rowCheck 3011 3110 1 ⟨194, 267, 88, 88, 42, 6, 3983⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win16.o7: S=209, D=281, w=92, t=92, u=42, g=7, A=3475
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1332, 1373, 1413, 1452, 1490, 1527, 1563, 1598, 1632, 1665, 1697, 1728, 1758, 1787, 1815, 1842, 1868, 1893, 1917, 1940, 1962, 1983, 2003, 2022, 2040, 2057, 2073, 2088, 2102, 2115, 2127, 2138, 2148, 2157, 2165, 2172, 2178, 2183, 2187, 2190, 2192]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172]
private theorem hMF_o7 : cFastB 92 92 42 373 92 92 = 2193 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2193 = 46 := by decide +kernel
private theorem hML_o7 : buildCMid 92 92 42 373 (nmin (281 + 1) 92) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2193 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 281 92 92 42 = (517548, 84212662, 30737260) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 209 92 92 42 80 202 0 = 1337190 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 209 92 92 42 80 122 1337190 = 10408299 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 209 92 92 42 80 42 10408299 = 29370847 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 209 92 92 42 42 0 29370847 = 31731590 := by decide +kernel
private theorem hTR_o7 : triRankFastB 209 281 92 92 42 = 31731590 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 80 + 202 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 202 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 425 0 0 = (1525951, 16783527) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 385 1525951 16783527 = (10739991, 154743357) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 345 10739991 154743357 = (28733974, 581927592) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 305 28733974 581927592 = (44821663, 1418241891) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 265 44821663 1418241891 = (57504928, 2563765918) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 225 57504928 2563765918 = (66679428, 3755520938) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 185 66679428 3755520938 = (72345209, 4712822629) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 145 72345209 4712822629 = (74690479, 5197356093) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 105 74690479 5197356093 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 65 74985973 5268712097 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 25 74985973 5268712097 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 25 0 74985973 5268712097 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 281 92 92 42 373 7 = (74985973, 5268712097) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 92 + 373 = 40 + 425 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 425 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win16.lo win16.hi 1 (win16.ones 7) = true := by
  change rowCheck 3011 3110 1 ⟨209, 281, 92, 92, 42, 7, 3475⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win16.o8: S=206, D=277, w=93, t=93, u=43, g=8, A=39836
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238, 2241, 2243]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196]
private theorem hMF_o8 : cFastB 93 93 43 370 93 93 = 2244 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2244 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 93 43 370 (nmin (277 + 1) 93) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2244 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 277 93 93 43 = (519486, 83602838, 31192018) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 206 93 93 43 80 198 0 = 1443462 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 206 93 93 43 80 118 1443462 = 10890897 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 206 93 93 43 80 38 10890897 = 29489246 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 206 93 93 43 38 0 29489246 = 31250356 := by decide +kernel
private theorem hTR_o8 : triRankFastB 206 277 93 93 43 = 31250356 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 80 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 198 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 423 0 0 = (1496201, 17953283) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 383 1496201 17953283 = (10514491, 162033403) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 343 10514491 162033403 = (28362328, 600797763) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 303 28362328 600797763 = (44335974, 1446198358) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 263 44335974 1446198358 = (56821319, 2586136185) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 223 56821319 2586136185 = (65716279, 3750107505) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 183 65716279 3750107505 = (71021753, 4651057261) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 143 71021753 4651057261 = (73022073, 5065698797) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 103 73022073 5065698797 = (73204213, 5109793218) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 63 73204213 5109793218 = (73204213, 5109793218) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 40 23 73204213 5109793218 = (73204213, 5109793218) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 277 93 93 43 370 8 47 cML_o8 rIL_o8 2244 23 0 73204213 5109793218 = (73204213, 5109793218) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 277 93 93 43 370 8 = (73204213, 5109793218) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 93 + 370 = 40 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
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
private theorem row_o8_ok : rowCheck win16.lo win16.hi 1 (win16.ones 8) = true := by
  change rowCheck 3011 3110 1 ⟨206, 277, 93, 93, 43, 8, 39836⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win16.o9: S=174, D=235, w=79, t=79, u=34, g=1, A=672
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1015, 1049, 1082, 1114, 1145, 1175, 1204, 1232, 1259, 1285, 1310, 1334, 1357, 1379, 1400, 1420, 1439, 1457, 1474, 1490, 1505, 1519, 1532, 1544, 1555, 1565, 1574, 1582, 1589, 1595, 1600, 1604, 1607, 1609]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597]
private theorem hMF_o9 : cFastB 79 79 34 314 79 79 = 1610 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1610 = 40 := by decide +kernel
private theorem hML_o9 : buildCMid 79 79 34 314 (nmin (235 + 1) 79) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1610 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 235 79 79 34 = (316365, 43197105, 16023630) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 174 79 79 34 80 156 0 = 1167133 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 174 79 79 34 80 76 1167133 = 8906616 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 174 79 79 34 76 0 8906616 = 15992396 := by decide +kernel
private theorem hTR_o9 : triRankFastB 174 235 79 79 34 = 15992396 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 353 0 0 = (1287951, 6444261) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 313 1287951 6444261 = (8911281, 75325180) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 273 8911281 75325180 = (20203135, 314073992) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 233 20203135 314073992 = (29483363, 790776079) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 193 29483363 790776079 = (36222923, 1398760139) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 153 36222923 1398760139 = (40386549, 1936695031) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 113 40386549 1936695031 = (42090699, 2220329914) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 73 42090699 2220329914 = (42276387, 2257478679) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 33 42276387 2257478679 = (42276387, 2257478679) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 33 0 42276387 2257478679 = (42276387, 2257478679) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 235 79 79 34 314 1 = (42276387, 2257478679) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 79 + 314 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win16.lo win16.hi 1 (win16.ones 9) = true := by
  change rowCheck 3011 3110 1 ⟨174, 235, 79, 79, 34, 1, 672⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win16.h0: S=38, D=52, w=15, t=15, u=7, g=1, A=71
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
private theorem row_h0_ok : rowCheck win16.lo win16.hi 2 (win16.h0) = true := by
  change rowCheck 3011 3110 2 ⟨38, 52, 15, 15, 7, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win16.h1: S=103, D=140, w=44, t=44, u=21, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 318, 338, 357, 375, 392, 408, 423, 437, 450, 462, 473, 483, 492, 500, 507, 513, 518, 522, 525, 527]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 44 44 21 184 44 44 = 528 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 528 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 21 184 (nmin (140 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 528 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 140 44 44 21 = (62832, 5066116, 1784739) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 103 44 44 21 80 61 0 = 592844 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 103 44 44 21 61 0 592844 = 1892825 := by decide +kernel
private theorem hTR_h1 : triRankFastB 103 140 44 44 21 = 1892825 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 140 44 44 21 184 12 22 cML_h1 rIL_h1 528 40 188 0 0 = (657251, 10537588) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 140 44 44 21 184 12 22 cML_h1 rIL_h1 528 40 148 657251 10537588 = (2462784, 67507435) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 140 44 44 21 184 12 22 cML_h1 rIL_h1 528 40 108 2462784 67507435 = (3453264, 136466595) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 140 44 44 21 184 12 22 cML_h1 rIL_h1 528 40 68 3453264 136466595 = (3658473, 157692372) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 140 44 44 21 184 12 22 cML_h1 rIL_h1 528 40 28 3658473 157692372 = (3658473, 157692372) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 140 44 44 21 184 12 22 cML_h1 rIL_h1 528 28 0 3658473 157692372 = (3658473, 157692372) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 140 44 44 21 184 12 = (3658473, 157692372) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 184 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win16.lo win16.hi 2 (win16.h1) = true := by
  change rowCheck 3011 3110 2 ⟨103, 140, 44, 44, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win16_ok : windowCheck win16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
