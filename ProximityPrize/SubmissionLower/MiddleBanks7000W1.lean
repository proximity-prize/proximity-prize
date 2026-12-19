import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=16939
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
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 1401 1600 1 ⟨108, 147, 47, 47, 21, 0, 16939⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=115, D=156, w=50, t=50, u=23, g=1, A=15176
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 23 206 50 50 = 672 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 23 206 (nmin (156 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 672 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 156 50 50 23 = (88704, 7989688, 2858048) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 115 50 50 23 80 77 0 = 686244 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 115 50 50 23 77 0 686244 = 2978601 := by decide +kernel
private theorem hTR_o1 : triRankFastB 115 156 50 50 23 = 2978601 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 216 0 0 = (817901, 4106730) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 176 817901 4106730 = (3864241, 44502220) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 136 3864241 44502220 = (6194872, 146147979) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 96 6194872 146147979 = (7452666, 249299229) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 56 7452666 249299229 = (7742486, 282941758) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 16 7742486 282941758 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 16 0 7742736 282979374 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 156 50 50 23 206 1 = (7742736, 282979374) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 1401 1600 1 ⟨115, 156, 50, 50, 23, 1, 15176⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=123, D=168, w=52, t=52, u=25, g=2, A=307461
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720]
private theorem hMF_o2 : cFastB 52 52 25 220 52 52 = 728 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 52 25 220 (nmin (168 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 728 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 168 52 52 25 = (104104, 10053862, 3501277) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 123 52 52 25 80 89 0 = 651899 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 123 52 52 25 80 9 651899 = 3705818 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 123 52 52 25 9 0 3705818 = 3725123 := by decide +kernel
private theorem hTR_o2 : triRankFastB 123 168 52 52 25 = 3725123 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 168 52 52 25 220 2 26 cML_o2 rIL_o2 728 40 232 0 0 = (883351, 5315560) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 168 52 52 25 220 2 26 cML_o2 rIL_o2 728 40 192 883351 5315560 = (4407795, 54479154) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 168 52 52 25 220 2 26 cML_o2 rIL_o2 728 40 152 4407795 54479154 = (7246694, 179484837) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 168 52 52 25 220 2 26 cML_o2 rIL_o2 728 40 112 7246694 179484837 = (8924094, 318391397) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 168 52 52 25 220 2 26 cML_o2 rIL_o2 728 40 72 8924094 318391397 = (9479295, 384337014) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 168 52 52 25 220 2 26 cML_o2 rIL_o2 728 40 32 9479295 384337014 = (9494339, 386596145) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 168 52 52 25 220 2 26 cML_o2 rIL_o2 728 32 0 9494339 386596145 = (9494339, 386596145) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 168 52 52 25 220 2 = (9494339, 386596145) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 1401 1600 1 ⟨123, 168, 52, 52, 25, 2, 307461⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=134, D=182, w=56, t=56, u=27, g=3, A=4021
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_o3 : cFastB 56 56 27 238 56 56 = 840 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 56 56 27 238 (nmin (182 + 1) 56) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 840 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 56 56 27 = (130200, 13612130, 4719190) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 56 56 27 80 103 0 = 703693 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 56 56 27 80 23 703693 = 4846099 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 56 56 27 23 0 4846099 = 5116349 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 56 56 27 = 5116349 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 40 254 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 40 214 960701 6738268 = (5232350, 66615465) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 40 174 5232350 66615465 = (8979342, 224914713) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 40 134 8979342 224914713 = (11391062, 420635113) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 40 94 11391062 420635113 = (12467061, 548385322) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 40 54 12467061 548385322 = (12588521, 566704891) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 40 14 12588521 566704891 = (12588521, 566704891) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 56 56 27 238 3 28 cML_o3 rIL_o3 840 14 0 12588521 566704891 = (12588521, 566704891) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 56 56 27 238 3 = (12588521, 566704891) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 56 + 238 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 1401 1600 1 ⟨134, 182, 56, 56, 27, 3, 4021⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=145, D=198, w=61, t=61, u=29, g=4, A=1552
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962]
private theorem hMF_o4 : cFastB 61 61 29 259 61 61 = 990 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 61 61 29 259 (nmin (198 + 1) 61) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 990 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 198 61 61 29 = (166815, 18976650, 6585340) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 145 61 61 29 80 119 0 = 731635 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 145 61 61 29 80 39 731635 = 5819032 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 145 61 61 29 39 0 5819032 = 7036875 := by decide +kernel
private theorem hTR_o4 : triRankFastB 145 198 61 61 29 = 7036875 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 280 0 0 = (1049951, 8410554) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 240 1049951 8410554 = (6250274, 81036381) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 200 6250274 81036381 = (11320709, 281229707) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 160 11320709 281229707 = (14831389, 555686727) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 120 14831389 555686727 = (16758150, 780745486) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 80 16758150 780745486 = (17257180, 856581678) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 40 17257180 856581678 = (17260746, 857244492) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 198 61 61 29 259 4 31 cML_o4 rIL_o4 990 40 0 17260746 857244492 = (17260746, 857244492) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 198 61 61 29 259 4 = (17260746, 857244492) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 61 + 259 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 1401 1600 1 ⟨145, 198, 61, 61, 29, 4, 1552⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=157, D=214, w=66, t=66, u=32, g=5, A=1080
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 659, 690, 720, 749, 777, 804, 830, 855, 879, 902, 924, 945, 965, 984, 1002, 1019, 1035, 1050, 1064, 1077, 1089, 1100, 1110, 1119, 1127, 1134, 1140, 1145, 1149, 1152, 1154]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 66 66 32 280 66 66 = 1155 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1155 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 66 32 280 (nmin (214 + 1) 66) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1155 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 214 66 66 32 = (210210, 25849670, 8988672) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 157 66 66 32 80 135 0 = 788741 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 157 66 66 32 80 55 788741 = 6594363 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 157 66 66 32 55 0 6594363 = 9618120 := by decide +kernel
private theorem hTR_o5 : triRankFastB 157 214 66 66 32 = 9618120 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 306 0 0 = (1139201, 10261340) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 266 1139201 10261340 = (7273439, 96785264) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 226 7273439 96785264 = (13946887, 342429376) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 186 13946887 342429376 = (18827387, 708297076) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 146 18827387 708297076 = (21859887, 1054348776) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 106 21859887 1054348776 = (23084557, 1239671012) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 66 23084557 1239671012 = (23190257, 1259111356) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 26 23190257 1259111356 = (23190257, 1259111356) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 26 0 23190257 1259111356 = (23190257, 1259111356) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 214 66 66 32 280 5 = (23190257, 1259111356) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 280 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 1401 1600 1 ⟨157, 214, 66, 66, 32, 5, 1080⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=169, D=230, w=72, t=72, u=35, g=6, A=788
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 773, 807, 840, 872, 903, 933, 962, 990, 1017, 1043, 1068, 1092, 1115, 1137, 1158, 1178, 1197, 1215, 1232, 1248, 1263, 1277, 1290, 1302, 1313, 1323, 1332, 1340, 1347, 1353, 1358, 1362, 1365, 1367]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 72 72 35 302 72 72 = 1368 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1368 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 72 35 302 (nmin (230 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1368 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 230 72 72 35 = (266760, 35323014, 12444378) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 169 72 72 35 80 151 0 = 883445 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 169 72 72 35 80 71 883445 = 7415409 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 169 72 72 35 71 0 7415409 = 13125653 := by decide +kernel
private theorem hTR_o6 : triRankFastB 169 230 72 72 35 = 13125653 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 334 0 0 = (1228451, 12290626) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 294 1228451 12290626 = (8296633, 113870073) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 254 8296633 113870073 = (17104126, 409325240) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 214 17104126 409325240 = (23849240, 885126364) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 174 23849240 885126364 = (28405760, 1386162564) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 134 28405760 1386162564 = (30777246, 1737995512) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 94 30777246 1737995512 = (31317156, 1837104529) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 54 31317156 1837104529 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 14 31318965 1837502275 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 14 0 31318965 1837502275 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 230 72 72 35 302 6 = (31318965, 1837502275) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 302 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 1401 1600 1 ⟨169, 230, 72, 72, 35, 6, 788⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=181, D=246, w=77, t=77, u=37, g=7, A=715
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 892, 928, 963, 997, 1030, 1062, 1093, 1123, 1152, 1180, 1207, 1233, 1258, 1282, 1305, 1327, 1348, 1368, 1387, 1405, 1422, 1438, 1453, 1467, 1480, 1492, 1503, 1513, 1522, 1530, 1537, 1543, 1548, 1552, 1555, 1557]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 77 77 37 323 77 77 = 1558 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1558 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 77 77 37 323 (nmin (246 + 1) 77) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1558 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 246 77 77 37 = (324843, 46006182, 16205100) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 181 77 77 37 80 167 0 = 940829 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 181 77 77 37 80 87 940829 = 7968022 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 181 77 77 37 80 7 7968022 = 17129037 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 181 77 77 37 7 0 17129037 = 17143863 := by decide +kernel
private theorem hTR_o7 : triRankFastB 181 246 77 77 37 = 17143863 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 360 0 0 = (1317701, 14498412) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 320 1317701 14498412 = (9137451, 132154387) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 280 9137451 132154387 = (20153631, 478292346) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 240 20153631 478292346 = (28893314, 1065900935) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 200 28893314 1065900935 = (35142314, 1733124955) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 160 35142314 1733124955 = (38898514, 2280808175) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 120 38898514 2280808175 = (40286164, 2534616377) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 80 40286164 2534616377 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 40 40383950 2555779242 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 0 40383950 2555779242 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 246 77 77 37 323 7 = (40383950, 2555779242) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 77 + 323 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 1401 1600 1 ⟨181, 246, 77, 77, 37, 7, 715⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=155, D=211, w=67, t=67, u=32, g=8, A=37498
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152]
private theorem hMF_o8 : cFastB 67 67 32 278 67 67 = 1188 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o8 : buildCMid 67 67 32 278 (nmin (211 + 1) 67) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1188 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 211 67 67 32 = (212058, 25806132, 9192810) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 155 67 67 32 80 132 0 = 856995 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 155 67 67 32 80 52 856995 = 6883465 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 155 67 67 32 52 0 6883465 = 9547103 := by decide +kernel
private theorem hTR_o8 : triRankFastB 155 211 67 67 32 = 9547103 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 305 0 0 = (1103501, 13251509) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 265 1103501 13251509 = (7081863, 115957902) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 225 7081863 115957902 = (13561885, 383938984) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 185 13561885 383938984 = (18175165, 753231424) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 145 18175165 753231424 = (20887645, 1076261464) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 105 20887645 1076261464 = (21789055, 1216630483) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 65 21789055 1216630483 = (21821779, 1222810857) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 40 25 21821779 1222810857 = (21821779, 1222810857) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 211 67 67 32 278 8 34 cML_o8 rIL_o8 1188 25 0 21821779 1222810857 = (21821779, 1222810857) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 211 67 67 32 278 8 = (21821779, 1222810857) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 1401 1600 1 ⟨155, 211, 67, 67, 32, 8, 37498⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.o9: S=127, D=173, w=55, t=55, u=25, g=1, A=793
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o9 : cFastB 55 55 25 228 55 55 = 806 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o9 : buildCMid 55 55 25 228 (nmin (173 + 1) 55) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 806 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 173 55 55 25 = (118079, 11782511, 4184830) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 127 55 55 25 80 94 0 = 720106 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 127 55 55 25 80 14 720106 = 4291274 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 127 55 55 25 14 0 4291274 = 4356934 := by decide +kernel
private theorem hTR_o9 : triRankFastB 127 173 55 55 25 = 4356934 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 243 0 0 = (919051, 4609743) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 203 919051 4609743 = (4887222, 51321740) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 163 4887222 51321740 = (8325743, 183916233) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 123 8325743 183916233 = (10487863, 350736373) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 83 10487863 350736373 = (11378324, 452475267) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 43 11378324 452475267 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 3 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 3 0 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 173 55 55 25 228 1 = (11451163, 463094897) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 1401 1600 1 ⟨127, 173, 55, 55, 25, 1, 793⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win1.h0: S=61, D=83, w=26, t=26, u=13, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_h0 : cFastB 26 26 13 109 26 26 = 196 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 26 26 13 109 (nmin (83 + 1) 26) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 196 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 83 26 26 13 = (13916, 664783, 232687) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 61 26 26 13 80 4 0 = 248421 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 61 26 26 13 4 0 248421 = 249596 := by decide +kernel
private theorem hTR_h0 : triRankFastB 61 83 26 26 13 = 249596 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 83 26 26 13 109 1 14 cML_h0 rIL_h0 196 40 95 0 0 = (294369, 1903953) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 83 26 26 13 109 1 14 cML_h0 rIL_h0 196 40 55 294369 1903953 = (592628, 10666898) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 83 26 26 13 109 1 14 cML_h0 rIL_h0 196 40 15 592628 10666898 = (628611, 12821009) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 83 26 26 13 109 1 14 cML_h0 rIL_h0 196 15 0 628611 12821009 = (628611, 12821009) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 83 26 26 13 109 1 = (628611, 12821009) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 1401 1600 2 ⟨61, 83, 26, 26, 13, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=127, D=173, w=56, t=56, u=27, g=17, A=161
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837]
private theorem hMF_h1 : cFastB 56 56 27 229 56 56 = 840 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 27 229 (nmin (173 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 840 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 173 56 56 27 = (122640, 12266450, 4438336) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 27 80 94 0 = 760003 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 27 80 14 760003 = 4444923 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 27 14 0 4444923 = 4510583 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 173 56 56 27 = 4510583 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 40 245 0 0 = (823851, 17317935) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 40 205 823851 17317935 = (4317665, 124307085) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 40 165 4317665 124307085 = (6985025, 298530925) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 40 125 6985025 298530925 = (8308401, 436160805) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 40 85 8308401 436160805 = (8499527, 462476936) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 40 45 8499527 462476936 = (8499527, 462476936) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 40 5 8499527 462476936 = (8499527, 462476936) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 173 56 56 27 229 17 28 cML_h1 rIL_h1 840 5 0 8499527 462476936 = (8499527, 462476936) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 173 56 56 27 229 17 = (8499527, 462476936) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 229 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 1401 1600 2 ⟨127, 173, 56, 56, 27, 17, 161⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
