import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win14.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=62703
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
private theorem row_o0_ok : rowCheck win14.lo win14.hi 1 (win14.ones 0) = true := by
  change rowCheck 2921 2960 1 ⟨106, 144, 46, 46, 21, 0, 62703⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win14.o1: S=120, D=163, w=51, t=51, u=24, g=1, A=127689
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 51 51 24 214 51 51 = 700 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 24 214 (nmin (163 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 700 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 51 51 24 = (96950, 9096500, 3193450) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 51 51 24 80 84 0 = 669540 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 51 51 24 80 4 669540 = 3401690 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 51 51 24 4 0 3401690 = 3404045 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 51 51 24 = 3404045 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 51 51 24 214 1 26 cML_o1 rIL_o1 700 40 225 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 51 51 24 214 1 26 cML_o1 rIL_o1 700 40 185 859551 4313853 = (4188361, 47243781) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 51 51 24 214 1 26 cML_o1 rIL_o1 700 40 145 4188361 47243781 = (6830825, 159777297) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 51 51 24 214 1 26 cML_o1 rIL_o1 700 40 105 6830825 159777297 = (8356825, 283739297) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 51 51 24 214 1 26 cML_o1 rIL_o1 700 40 65 8356825 283739297 = (8819331, 337714015) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 51 51 24 214 1 26 cML_o1 rIL_o1 700 40 25 8819331 337714015 = (8826550, 338785291) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 51 51 24 214 1 26 cML_o1 rIL_o1 700 25 0 8826550 338785291 = (8826550, 338785291) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 51 51 24 214 1 = (8826550, 338785291) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win14.lo win14.hi 1 (win14.ones 1) = true := by
  change rowCheck 2921 2960 1 ⟨120, 163, 51, 51, 24, 1, 127689⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win14.o2: S=132, D=179, w=57, t=56, u=26, g=2, A=71448
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 56 26 236 56 57 = 863 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 863 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 56 26 236 (nmin (179 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 863 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 57 56 26 = (130773, 13502910, 4802787) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 57 56 26 80 100 0 = 760568 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 57 56 26 80 20 760568 = 4862945 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 57 56 26 20 0 4862945 = 5044280 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 57 56 26 = 5044280 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 40 253 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 40 213 948801 5706489 = (5239685, 59554787) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 40 173 5239685 59554787 = (9081481, 209513230) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 40 133 9081481 209513230 = (11558181, 401870670) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 40 93 11558181 401870670 = (12664256, 529302315) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 40 53 12664256 529302315 = (12792288, 548171788) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 40 13 12792288 548171788 = (12792288, 548171788) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 57 56 26 236 2 29 cML_o2 rIL_o2 863 13 0 12792288 548171788 = (12792288, 548171788) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 57 56 26 236 2 = (12792288, 548171788) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win14.lo win14.hi 1 (win14.ones 2) = true := by
  change rowCheck 2921 2960 1 ⟨132, 179, 57, 56, 26, 2, 71448⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win14.o3: S=143, D=195, w=62, t=61, u=28, g=3, A=171013
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 61 28 257 61 62 = 1014 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 61 28 257 (nmin (195 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1014 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 195 62 61 28 = (167341, 18820166, 6683587) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 143 62 61 28 80 116 0 = 789979 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 143 62 61 28 80 36 789979 = 5962468 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 143 62 61 28 36 0 5962468 = 6938065 := by decide +kernel
private theorem hTR_o3 : triRankFastB 143 195 62 61 28 = 6938065 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 40 279 0 0 = (1038051, 7277625) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 40 239 1038051 7277625 = (6239207, 73134290) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 40 199 6239207 73134290 = (11412498, 262239015) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 40 159 11412498 262239015 = (15001978, 530789595) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 40 119 15001978 530789595 = (16969299, 753889889) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 40 79 16969299 753889889 = (17482329, 830115235) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 40 39 17482329 830115235 = (17486399, 830857698) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 195 62 61 28 257 3 31 cML_o3 rIL_o3 1014 39 0 17486399 830857698 = (17486399, 830857698) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 195 62 61 28 257 3 = (17486399, 830857698) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win14.lo win14.hi 1 (win14.ones 3) = true := by
  change rowCheck 2921 2960 1 ⟨143, 195, 62, 61, 28, 3, 171013⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win14.o4: S=156, D=212, w=68, t=67, u=31, g=4, A=11439
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 67 31 280 67 68 = 1215 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1215 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 67 31 280 (nmin (212 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1215 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 212 68 67 31 = (217519, 26627428, 9537996) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 68 67 31 80 133 0 = 889287 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 68 67 31 80 53 889287 = 7059510 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 68 67 31 53 0 7059510 = 9862866 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 212 68 67 31 = 9862866 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 308 0 0 = (1133251, 9074700) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 268 1133251 9074700 = (7353935, 88615560) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 228 7353935 88615560 = (14404390, 323489208) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 188 14404390 323489208 = (19606065, 690569935) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 148 19606065 690569935 = (22863765, 1047993895) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 108 22863765 1047993895 = (24219250, 1247285204) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 68 24219250 1247285204 = (24355385, 1271768726) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 40 28 24355385 1271768726 = (24355385, 1271768726) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 212 68 67 31 280 4 34 cML_o4 rIL_o4 1215 28 0 24355385 1271768726 = (24355385, 1271768726) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 212 68 67 31 280 4 = (24355385, 1271768726) := by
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
  change rowCheck 2921 2960 1 ⟨156, 212, 68, 67, 31, 4, 11439⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win14.o5: S=175, D=238, w=77, t=77, u=35, g=5, A=3069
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
  change rowCheck 2921 2960 1 ⟨175, 238, 77, 77, 35, 5, 3069⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win14.o6: S=200, D=273, w=86, t=86, u=40, g=6, A=1956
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
  change rowCheck 2921 2960 1 ⟨200, 273, 86, 86, 40, 6, 1956⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win14.o7: S=209, D=289, w=96, t=95, u=40, g=7, A=7574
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
  change rowCheck 2921 2960 1 ⟨209, 289, 96, 95, 40, 7, 7574⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win14.o8: S=206, D=279, w=92, t=92, u=40, g=8, A=5698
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
  change rowCheck 2921 2960 1 ⟨206, 279, 92, 92, 40, 8, 5698⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win14.o9: S=150, D=204, w=65, t=65, u=30, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086]
private theorem hMF_o9 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1116 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 204 65 65 30 = (192510, 22659450, 8078910) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 150 65 65 30 80 125 0 = 842564 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 150 65 65 30 80 45 842564 = 6576940 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 150 65 65 30 45 0 6576940 = 8395095 := by decide +kernel
private theorem hTR_o9 : triRankFastB 150 204 65 65 30 = 8395095 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 294 0 0 = (1103501, 5527002) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 254 1103501 5527002 = (6947601, 63470736) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 214 6947601 63470736 = (13297982, 251439133) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 174 13297982 251439133 = (17972643, 561083676) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 134 17972643 561083676 = (20861803, 865259756) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 94 20861803 865259756 = (22016453, 1029525224) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 54 22016453 1029525224 = (22114044, 1046560410) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 40 14 22114044 1046560410 = (22114044, 1046560410) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 204 65 65 30 269 1 33 cML_o9 rIL_o9 1116 14 0 22114044 1046560410 = (22114044, 1046560410) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 204 65 65 30 269 1 = (22114044, 1046560410) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win14.lo win14.hi 1 (win14.ones 9) = true := by
  change rowCheck 2921 2960 1 ⟨150, 204, 65, 65, 30, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win14.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=69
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
  change rowCheck 2921 2960 2 ⟨39, 53, 16, 16, 7, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win14.h1: S=102, D=139, w=45, t=45, u=21, g=12, A=142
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
private theorem row_h1_ok : rowCheck win14.lo win14.hi 2 (win14.h1) = true := by
  change rowCheck 2921 2960 2 ⟨102, 139, 45, 45, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win14_ok : windowCheck win14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
