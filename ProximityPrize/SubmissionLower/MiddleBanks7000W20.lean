import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win20.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=76203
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
private theorem row_o0_ok : rowCheck win20.lo win20.hi 1 (win20.ones 0) = true := by
  change rowCheck 3421 3517 1 ⟨106, 144, 46, 46, 21, 0, 76203⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win20.o1: S=122, D=166, w=53, t=52, u=24, g=1, A=38489
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 52 24 219 52 53 = 749 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 749 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 52 24 219 (nmin (166 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 749 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 166 53 52 24 = (105261, 10082267, 3590408) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 122 53 52 24 80 87 0 = 704892 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 122 53 52 24 80 7 704892 = 3726211 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 122 53 52 24 7 0 3726211 = 3736081 := by decide +kernel
private theorem hTR_o1 : triRankFastB 122 166 53 52 24 = 3736081 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 166 53 52 24 219 1 27 cML_o1 rIL_o1 749 40 232 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 166 53 52 24 219 1 27 cML_o1 rIL_o1 749 40 192 877401 4402620 = (4456262, 48532319) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 166 53 52 24 219 1 27 cML_o1 rIL_o1 749 40 152 4456262 48532319 = (7406621, 168361241) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 166 53 52 24 219 1 27 cML_o1 rIL_o1 749 40 112 7406621 168361241 = (9165521, 307739481) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 166 53 52 24 219 1 27 cML_o1 rIL_o1 749 40 72 9165521 307739481 = (9767450, 377184529) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 166 53 52 24 219 1 27 cML_o1 rIL_o1 749 40 32 9767450 377184529 = (9787594, 380139807) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 166 53 52 24 219 1 27 cML_o1 rIL_o1 749 32 0 9787594 380139807 = (9787594, 380139807) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 166 53 52 24 219 1 = (9787594, 380139807) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win20.lo win20.hi 1 (win20.ones 1) = true := by
  change rowCheck 3421 3517 1 ⟨122, 166, 53, 52, 24, 1, 38489⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win20.o2: S=136, D=185, w=59, t=58, u=27, g=2, A=131793
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 58 27 244 58 59 = 923 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 923 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 58 27 244 (nmin (185 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 923 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 185 59 58 27 = (144479, 15421466, 5494647) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 136 59 58 27 80 106 0 = 773702 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 136 59 58 27 80 26 773702 = 5330683 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 136 59 58 27 26 0 5330683 = 5714794 := by decide +kernel
private theorem hTR_o2 : triRankFastB 136 185 59 58 27 = 5714794 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 40 263 0 0 = (984501, 5919723) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 40 223 984501 5919723 = (5644287, 62223325) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 40 183 5644287 62223325 = (10014270, 224298138) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 40 143 10014270 224298138 = (12933450, 444759338) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 40 103 12933450 444759338 = (14379230, 608981216) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 40 63 14379230 608981216 = (14633870, 646402775) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 40 23 14633870 646402775 = (14633870, 646402775) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 185 59 58 27 244 2 30 cML_o2 rIL_o2 923 23 0 14633870 646402775 = (14633870, 646402775) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 185 59 58 27 244 2 = (14633870, 646402775) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win20.lo win20.hi 1 (win20.ones 2) = true := by
  change rowCheck 3421 3517 1 ⟨136, 185, 59, 58, 27, 2, 131793⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win20.o3: S=151, D=206, w=65, t=65, u=30, g=3, A=26654
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 30 271 65 65 = 1116 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 30 271 (nmin (206 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1116 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 206 65 65 30 = (194742, 23118126, 8175010) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 151 65 65 30 80 127 0 = 810704 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 151 65 65 30 80 47 810704 = 6500524 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 151 65 65 30 47 0 6500524 = 8527435 := by decide +kernel
private theorem hTR_o3 : triRankFastB 151 206 65 65 30 = 8527435 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 296 0 0 = (1103501, 7734004) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 256 1103501 7734004 = (6939861, 78433630) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 216 6939861 78433630 = (13187404, 289592310) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 176 13187404 289592310 = (17720083, 613389559) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 136 17720083 613389559 = (20467163, 916789919) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 96 20467163 916789919 = (21493418, 1067862746) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 56 21493418 1067862746 = (21558682, 1079578418) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 40 16 21558682 1079578418 = (21558682, 1079578418) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 206 65 65 30 271 3 33 cML_o3 rIL_o3 1116 16 0 21558682 1079578418 = (21558682, 1079578418) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 206 65 65 30 271 3 = (21558682, 1079578418) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 271 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win20.lo win20.hi 1 (win20.ones 3) = true := by
  change rowCheck 3421 3517 1 ⟨151, 206, 65, 65, 30, 3, 26654⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win20.o4: S=163, D=222, w=71, t=71, u=33, g=4, A=48024
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 33 293 71 71 = 1326 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 33 293 (nmin (222 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1326 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 71 71 33 = (248625, 31862675, 11405725) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 163 71 71 33 80 143 0 = 909132 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 163 71 71 33 80 63 909132 = 7419230 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 163 71 71 33 63 0 7419230 = 11744940 := by decide +kernel
private theorem hTR_o4 : triRankFastB 163 222 71 71 33 = 11744940 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 324 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 284 1192751 9549090 = (7974686, 93840463) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 244 7974686 93840463 = (16256616, 349469177) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 204 16256616 349469177 = (22570283, 773501437) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 164 22570283 773501437 = (26762963, 1219946697) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 124 26762963 1219946697 = (28844808, 1520939249) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 84 28844808 1520939249 = (29251918, 1593834978) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 44 29251918 1593834978 = (29252026, 1593858491) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 40 4 29252026 1593858491 = (29252026, 1593858491) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 71 71 33 293 4 36 cML_o4 rIL_o4 1326 4 0 29252026 1593858491 = (29252026, 1593858491) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 71 71 33 293 4 = (29252026, 1593858491) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win20.lo win20.hi 1 (win20.ones 4) = true := by
  change rowCheck 3421 3517 1 ⟨163, 222, 71, 71, 33, 4, 48024⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win20.o5: S=177, D=241, w=77, t=77, u=35, g=5, A=36736
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 77 35 318 77 77 = 1548 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 35 318 (nmin (241 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1548 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 241 77 77 35 = (315018, 43821042, 15654366) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 177 77 77 35 80 162 0 = 970877 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 177 77 77 35 80 82 970877 = 8063429 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 177 77 77 35 80 2 8063429 = 16160828 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 177 77 77 35 2 0 16160828 = 16161533 := by decide +kernel
private theorem hTR_o5 : triRankFastB 177 241 77 77 35 = 16161533 := by
  apply triRankFastB_of_chunk
  rw [show 241 + 1 = 80 + 162 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 162 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 355 0 0 = (1299851, 11702843) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 315 1299851 11702843 = (8992385, 112166032) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 275 8992385 112166032 = (19818441, 419699515) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 235 19818441 419699515 = (28451053, 963576625) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 195 28451053 963576625 = (34612293, 1594708745) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 155 34612293 1594708745 = (38296749, 2115641889) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 115 38296749 2115641889 = (39647239, 2356500736) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 75 39647239 2356500736 = (39741053, 2376365919) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 40 35 39741053 2376365919 = (39741053, 2376365919) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 241 77 77 35 318 5 39 cML_o5 rIL_o5 1548 35 0 39741053 2376365919 = (39741053, 2376365919) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 241 77 77 35 318 5 = (39741053, 2376365919) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 318 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win20.lo win20.hi 1 (win20.ones 5) = true := by
  change rowCheck 3421 3517 1 ⟨177, 241, 77, 77, 35, 5, 36736⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win20.o6: S=190, D=258, w=83, t=83, u=38, g=6, A=33628
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o6 : cFastB 83 83 38 341 83 83 = 1794 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 83 83 38 341 (nmin (258 + 1) 83) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1794 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 258 83 83 38 = (390195, 58159985, 20914465) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 190 83 83 38 80 179 0 = 1076522 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 190 83 83 38 80 99 1076522 = 8857364 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 190 83 83 38 80 19 8857364 = 21298724 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 190 83 83 38 19 0 21298724 = 21533469 := by decide +kernel
private theorem hTR_o6 : triRankFastB 190 258 83 83 38 = 21533469 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 384 0 0 = (1395051, 13952118) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 344 1395051 13952118 = (9747132, 130807648) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 304 9747132 130807648 = (23425817, 490067626) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 264 23425817 490067626 = (34748968, 1156004355) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 224 34748968 1156004355 = (43223848, 1987241295) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 184 43223848 1987241295 = (48828328, 2757340635) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 144 48828328 2757340635 = (51591969, 3242487211) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 104 51591969 3242487211 = (52166759, 3363756060) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 64 52166759 3363756060 = (52167728, 3363997782) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 40 24 52167728 3363997782 = (52167728, 3363997782) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 258 83 83 38 341 6 42 cML_o6 rIL_o6 1794 24 0 52167728 3363997782 = (52167728, 3363997782) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 258 83 83 38 341 6 = (52167728, 3363997782) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win20.lo win20.hi 1 (win20.ones 6) = true := by
  change rowCheck 3421 3517 1 ⟨190, 258, 83, 83, 38, 6, 33628⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win20.o7: S=205, D=279, w=88, t=88, u=41, g=7, A=28782
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 41 367 88 88 = 2016 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 41 367 (nmin (279 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2016 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 279 88 88 41 = (475776, 76496280, 27091988) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 205 88 88 41 80 200 0 = 1058243 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 205 88 88 41 80 120 1058243 = 9067079 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 205 88 88 41 80 40 9067079 = 26313193 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 205 88 88 41 40 0 26313193 = 28330803 := by decide +kernel
private theorem hTR_o7 : triRankFastB 205 279 88 88 41 = 28330803 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 415 0 0 = (1514051, 16652949) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 375 1514051 16652949 = (10649791, 153453579) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 335 10649791 153453579 = (27366974, 574656294) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 295 27366974 574656294 = (41841421, 1382184575) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 255 41841421 1382184575 = (53141701, 2452994775) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 215 53141701 2452994775 = (61216381, 3537561775) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 175 61216381 3537561775 = (66065717, 4377887730) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 135 66065717 4377887730 = (67908787, 4766092427) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 95 67908787 4766092427 = (68074386, 4806662728) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 55 68074386 4806662728 = (68074386, 4806662728) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 40 15 68074386 4806662728 = (68074386, 4806662728) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 279 88 88 41 367 7 44 cML_o7 rIL_o7 2016 15 0 68074386 4806662728 = (68074386, 4806662728) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 279 88 88 41 367 7 = (68074386, 4806662728) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 367 = 40 + 415 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 415 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win20.lo win20.hi 1 (win20.ones 7) = true := by
  change rowCheck 3421 3517 1 ⟨205, 279, 88, 88, 41, 7, 28782⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win20.o8: S=215, D=292, w=94, t=94, u=43, g=8, A=51874
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244]
private theorem hMF_o8 : cFastB 94 94 43 386 94 94 = 2288 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 94 94 43 386 (nmin (292 + 1) 94) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2288 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 292 94 94 43 = (562848, 94960580, 34180036) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 215 94 94 43 80 213 0 = 1205631 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 215 94 94 43 80 133 1205631 = 9978347 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 215 94 94 43 80 53 9978347 = 30525360 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 215 94 94 43 53 0 30525360 = 35115332 := by decide +kernel
private theorem hTR_o8 : triRankFastB 215 292 94 94 43 = 35115332 := by
  apply triRankFastB_of_chunk
  rw [show 292 + 1 = 80 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 213 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 440 0 0 = (1585451, 19021868) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 400 1585451 19021868 = (11190991, 172383238) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 360 11190991 172383238 = (30577748, 642986862) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 320 30577748 642986862 = (48275374, 1564745452) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 280 48275374 1564745452 = (62431784, 2843441964) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 240 62431784 2843441964 = (72927464, 4207659004) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 200 72927464 4207659004 = (79762344, 5364541644) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 160 79762344 5364541644 = (83017649, 6039661822) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 120 83017649 6039661822 = (83670339, 6198539988) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 80 83670339 6198539988 = (83671258, 6198800504) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 40 83671258 6198800504 = (83671258, 6198800504) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 292 94 94 43 386 8 47 cML_o8 rIL_o8 2288 40 0 83671258 6198800504 = (83671258, 6198800504) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 292 94 94 43 386 8 = (83671258, 6198800504) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 94 + 386 = 40 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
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
private theorem row_o8_ok : rowCheck win20.lo win20.hi 1 (win20.ones 8) = true := by
  change rowCheck 3421 3517 1 ⟨215, 292, 94, 94, 43, 8, 51874⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win20.o9: S=166, D=225, w=73, t=73, u=33, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 33 298 73 73 = 1394 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 33 298 (nmin (225 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1394 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 225 73 73 33 = (264163, 34374646, 12431029) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 166 73 73 33 80 146 0 = 987260 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 166 73 73 33 80 66 987260 = 7846391 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 166 73 73 33 66 0 7846391 = 12758757 := by decide +kernel
private theorem hTR_o9 : triRankFastB 166 225 73 73 33 = 12758757 := by
  apply triRankFastB_of_chunk
  rw [show 225 + 1 = 80 + 146 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 146 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 331 0 0 = (1228451, 6148371) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 291 1228451 6148371 = (8327722, 71534405) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 251 8327722 71534405 = (17532663, 294021699) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 211 17532663 294021699 = (24826908, 713047204) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 171 24826908 713047204 = (29897948, 1203446624) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 131 29897948 1203446624 = (32740864, 1588012806) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 91 32740864 1588012806 = (33596194, 1734490331) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 51 33596194 1734490331 = (33619238, 1739209657) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 40 11 33619238 1739209657 = (33619238, 1739209657) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 225 73 73 33 298 1 37 cML_o9 rIL_o9 1394 11 0 33619238 1739209657 = (33619238, 1739209657) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 225 73 73 33 298 1 = (33619238, 1739209657) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 298 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win20.lo win20.hi 1 (win20.ones 9) = true := by
  change rowCheck 3421 3517 1 ⟨166, 225, 73, 73, 33, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win20.h0: S=34, D=46, w=14, t=14, u=6, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 60 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 60 (nmin (46 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 46 14 14 6 = (2520, 66444, 22288) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 34 14 14 6 47 0 0 = 25801 := by decide +kernel
private theorem hTR_h0 : triRankFastB 34 46 14 14 6 = 25801 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 40 34 0 0 = (54646, 549047) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 34 0 54646 549047 = (60549, 735725) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 46 14 14 6 60 1 = (60549, 735725) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 60 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win20.lo win20.hi 2 (win20.h0) = true := by
  change rowCheck 3421 3517 2 ⟨34, 46, 14, 14, 6, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win20.h1: S=102, D=138, w=44, t=44, u=21, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 318, 338, 357, 375, 392, 408, 423, 437, 450, 462, 473, 483, 492, 500, 507, 513, 518, 522, 525, 527]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 44 44 21 182 44 44 = 528 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 528 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 21 182 (nmin (138 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 528 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 138 44 44 21 = (61776, 4918804, 1753961) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 44 44 21 80 59 0 = 615510 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 44 44 21 59 0 615510 = 1850018 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 138 44 44 21 = 1850018 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 138 44 44 21 182 12 22 cML_h1 rIL_h1 528 40 186 0 0 = (645351, 10347510) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 138 44 44 21 182 12 22 cML_h1 rIL_h1 528 40 146 645351 10347510 = (2409082, 65949361) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 138 44 44 21 182 12 22 cML_h1 rIL_h1 528 40 106 2409082 65949361 = (3357322, 131862921) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 138 44 44 21 182 12 22 cML_h1 rIL_h1 528 40 66 3357322 131862921 = (3535183, 150169202) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 138 44 44 21 182 12 22 cML_h1 rIL_h1 528 40 26 3535183 150169202 = (3535183, 150169202) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 138 44 44 21 182 12 22 cML_h1 rIL_h1 528 26 0 3535183 150169202 = (3535183, 150169202) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 138 44 44 21 182 12 = (3535183, 150169202) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 182 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win20.lo win20.hi 2 (win20.h1) = true := by
  change rowCheck 3421 3517 2 ⟨102, 138, 44, 44, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win20_ok : windowCheck win20 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
