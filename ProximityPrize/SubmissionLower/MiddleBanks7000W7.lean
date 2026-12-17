import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=52690
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 42 19 180 42 43 = 499 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 499 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 42 19 180 (nmin (137 + 1) 42) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 499 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 137 43 42 19 = (58155, 4586450, 1604095) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 101 43 42 19 80 58 0 = 576707 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 101 43 42 19 58 0 576707 = 1724192 := by decide +kernel
private theorem hTR_o0 : triRankFastB 101 137 43 42 19 = 1724192 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 183 0 0 = (710801, 2863327) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 143 710801 2863327 = (2721512, 32525695) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 103 2721512 32525695 = (4034781, 96248691) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 63 4034781 96248691 = (4556545, 140798570) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 23 4556545 140798570 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 23 0 4585655 144168752 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 137 43 42 19 180 0 = (4585655, 144168752) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 180 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 2801 3050 1 ⟨101, 137, 43, 42, 19, 0, 52690⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=120, D=163, w=51, t=48, u=21, g=1, A=52690
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 48 21 214 48 51 = 676 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 676 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 48 21 214 (nmin (163 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 676 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 51 48 21 = (93771, 8788624, 3038631) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 51 48 21 80 84 0 = 644619 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 51 48 21 80 4 644619 = 3296445 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 51 48 21 4 0 3296445 = 3298800 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 51 48 21 = 3298800 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 51 48 21 214 1 26 cML_o1 rIL_o1 676 40 225 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 51 48 21 214 1 26 cML_o1 rIL_o1 676 40 185 859551 4313853 = (4089646, 47062648) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 51 48 21 214 1 26 cML_o1 rIL_o1 676 40 145 4089646 47062648 = (6626013, 157074795) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 51 48 21 214 1 26 cML_o1 rIL_o1 676 40 105 6626013 157074795 = (8083333, 276662775) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 51 48 21 214 1 26 cML_o1 rIL_o1 676 40 65 8083333 276662775 = (8515559, 327430685) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 51 48 21 214 1 26 cML_o1 rIL_o1 676 40 25 8515559 327430685 = (8521182, 328270634) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 51 48 21 214 1 26 cML_o1 rIL_o1 676 25 0 8521182 328270634 = (8521182, 328270634) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 51 48 21 214 1 = (8521182, 328270634) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 2801 3050 1 ⟨120, 163, 51, 48, 21, 1, 52690⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=132, D=179, w=56, t=53, u=23, g=2, A=31841
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 53 23 235 53 56 = 810 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 53 23 235 (nmin (179 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 810 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 56 53 23 = (123280, 12690635, 4390415) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 56 53 23 80 100 0 = 702851 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 56 53 23 80 20 702851 = 4595652 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 56 53 23 20 0 4595652 = 4776987 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 56 53 23 = 4776987 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 40 251 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 40 211 948801 5706489 = (5053050, 59340115) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 40 171 5053050 59340115 = (8624574, 204813575) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 40 131 8624574 204813575 = (10910214, 386621255) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 40 91 10910214 386621255 = (11910029, 503617238) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 40 51 11910029 503617238 = (12014014, 519115832) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 40 11 12014014 519115832 = (12014014, 519115832) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 56 53 23 235 2 28 cML_o2 rIL_o2 810 11 0 12014014 519115832 = (12014014, 519115832) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 56 53 23 235 2 = (12014014, 519115832) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 235 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 2801 3050 1 ⟨132, 179, 56, 53, 23, 2, 31841⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=138, D=188, w=60, t=57, u=26, g=3, A=32395
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 60 57 26 248 57 60 = 939 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 939 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 57 26 248 (nmin (188 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 939 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 188 60 57 26 = (149473, 16204490, 5739964) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 138 60 57 26 80 109 0 = 765390 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 138 60 57 26 80 29 765390 = 5466819 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 138 60 57 26 29 0 5466819 = 5992293 := by decide +kernel
private theorem hTR_o3 : triRankFastB 138 188 60 57 26 = 5992293 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 40 268 0 0 = (996401, 6987202) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 40 228 996401 6987202 = (5753465, 69693377) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 40 188 5753465 69693377 = (10235990, 243483934) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 40 148 10235990 243483934 = (13238290, 475775934) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 40 108 13238290 475775934 = (14740639, 649338915) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 40 68 14740639 649338915 = (15014779, 690229522) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 40 28 15014779 690229522 = (15014779, 690229522) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 188 60 57 26 248 3 30 cML_o3 rIL_o3 939 28 0 15014779 690229522 = (15014779, 690229522) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 188 60 57 26 248 3 = (15014779, 690229522) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 2801 3050 1 ⟨138, 188, 60, 57, 26, 3, 32395⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=150, D=204, w=63, t=63, u=27, g=4, A=65194
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026]
private theorem hMF_o4 : cFastB 63 63 27 267 63 63 = 1036 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 63 27 267 (nmin (204 + 1) 63) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1036 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 63 63 27 = (179746, 21072240, 7268898) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 63 63 27 80 125 0 = 758494 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 63 63 27 80 45 758494 = 6105774 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 63 63 27 45 0 6105774 = 7883409 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 63 63 27 = 7883409 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 290 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 250 1085651 8695188 = (6601271, 84194864) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 210 6601271 84194864 = (12182885, 296071453) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 170 12182885 296071453 = (16143925, 598640413) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 130 16143925 598640413 = (18447365, 864194973) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 90 18447365 864194973 = (19187160, 976268178) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 50 19187160 976268178 = (19209244, 980334320) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 40 10 19209244 980334320 = (19209244, 980334320) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 63 63 27 267 4 32 cML_o4 rIL_o4 1036 10 0 19209244 980334320 = (19209244, 980334320) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 63 63 27 267 4 = (19209244, 980334320) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 63 + 267 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 2801 3050 1 ⟨150, 204, 63, 63, 27, 4, 65194⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=158, D=215, w=68, t=68, u=29, g=5, A=46665
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 794, 822, 849, 875, 900, 924, 947, 969, 990, 1010, 1029, 1047, 1064, 1080, 1095, 1109, 1122, 1134, 1145, 1155, 1164, 1172, 1179, 1185, 1190, 1194, 1197, 1199]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180]
private theorem hMF_o5 : cFastB 68 68 29 283 68 68 = 1200 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1200 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 68 68 29 283 (nmin (215 + 1) 68) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1200 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 215 68 68 29 = (218400, 27065900, 9524510) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 158 68 68 29 80 136 0 = 845710 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 158 68 68 29 80 56 845710 = 6879123 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 158 68 68 29 56 0 6879123 = 10036550 := by decide +kernel
private theorem hTR_o5 : triRankFastB 158 215 68 68 29 = 10036550 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 311 0 0 = (1145151, 10314729) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 271 1145151 10314729 = (7392822, 97411815) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 231 7392822 97411815 = (14394550, 345902293) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 191 14394550 345902293 = (19553349, 723423986) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 151 19553349 723423986 = (22792149, 1087409586) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 111 22792149 1087409586 = (24146624, 1290348669) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 71 24146624 1290348669 = (24282759, 1315238828) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 40 31 24282759 1315238828 = (24282759, 1315238828) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 215 68 68 29 283 5 34 cML_o5 rIL_o5 1200 31 0 24282759 1315238828 = (24282759, 1315238828) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 215 68 68 29 283 5 = (24282759, 1315238828) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 2801 3050 1 ⟨158, 215, 68, 68, 29, 5, 46665⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=170, D=232, w=72, t=72, u=31, g=6, A=65132
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 879, 909, 938, 966, 993, 1019, 1044, 1068, 1091, 1113, 1134, 1154, 1173, 1191, 1208, 1224, 1239, 1253, 1266, 1278, 1289, 1299, 1308, 1316, 1323, 1329, 1334, 1338, 1341, 1343]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 72 72 31 304 72 72 = 1344 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1344 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 72 31 304 (nmin (232 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1344 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 232 72 72 31 = (264768, 35322896, 12248688) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 170 72 72 31 80 153 0 = 833794 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 170 72 72 31 80 73 833794 = 7153721 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 170 72 72 31 73 0 7153721 = 13078185 := by decide +kernel
private theorem hTR_o6 : triRankFastB 170 232 72 72 31 = 13078185 := by
  apply triRankFastB_of_chunk
  rw [show 232 + 1 = 80 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 153 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 336 0 0 = (1240351, 12409304) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 296 1240351 12409304 = (8332966, 115034800) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 256 8332966 115034800 = (17072472, 411902927) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 216 17072472 411902927 = (23784539, 888493236) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 176 23784539 888493236 = (28346339, 1392399996) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 136 28346339 1392399996 = (30760014, 1751995254) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 96 30760014 1751995254 = (31338304, 1858685723) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 56 31338304 1858685723 = (31341402, 1859367990) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 40 16 31341402 1859367990 = (31341402, 1859367990) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 232 72 72 31 304 6 36 cML_o6 rIL_o6 1344 16 0 31341402 1859367990 = (31341402, 1859367990) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 232 72 72 31 304 6 = (31341402, 1859367990) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 304 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 2801 3050 1 ⟨170, 232, 72, 72, 31, 6, 65132⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=182, D=248, w=79, t=75, u=34, g=7, A=22619
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1015, 1049, 1082, 1114, 1145, 1175, 1204, 1232, 1259, 1285, 1310, 1334, 1357, 1379, 1400, 1420, 1439, 1457, 1474, 1490, 1505, 1519, 1532, 1544, 1555, 1565, 1574, 1582, 1589, 1595]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597]
private theorem hMF_o7 : cFastB 79 75 34 327 75 79 = 1600 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1600 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 79 75 34 327 (nmin (248 + 1) 75) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1600 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 248 79 75 34 = (335575, 47982670, 16979200) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 182 79 75 34 80 169 0 = 955321 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 182 79 75 34 80 89 955321 = 8077145 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 182 79 75 34 80 9 8077145 = 17684085 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 182 79 75 34 9 0 17684085 = 17713125 := by decide +kernel
private theorem hTR_o7 : triRankFastB 182 248 79 75 34 = 17713125 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 366 0 0 = (1329601, 14628990) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 326 1329601 14628990 = (9221911, 133442582) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 286 9221911 133442582 = (20671046, 483794724) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 246 20671046 483794724 = (29815956, 1085983489) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 206 29815956 1085983489 = (36403916, 1780292429) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 166 36403916 1780292429 = (40431876, 2362318169) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 126 40431876 2362318169 = (42003506, 2648120245) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 86 42003506 2648120245 = (42141798, 2677939007) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 46 42141798 2677939007 = (42141798, 2677939007) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 40 6 42141798 2677939007 = (42141798, 2677939007) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 248 79 75 34 327 7 40 cML_o7 rIL_o7 1600 6 0 42141798 2677939007 = (42141798, 2677939007) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 248 79 75 34 327 7 = (42141798, 2677939007) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 79 + 327 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 2801 3050 1 ⟨182, 248, 79, 75, 34, 7, 22619⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=190, D=259, w=82, t=82, u=35, g=8, A=17615
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1133, 1167, 1200, 1232, 1263, 1293, 1322, 1350, 1377, 1403, 1428, 1452, 1475, 1497, 1518, 1538, 1557, 1575, 1592, 1608, 1623, 1637, 1650, 1662, 1673, 1683, 1692, 1700, 1707, 1713, 1718, 1722, 1725, 1727]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698]
private theorem hMF_o8 : cFastB 82 82 35 341 82 82 = 1728 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1728 = 41 := by decide +kernel
private theorem hML_o8 : buildCMid 82 82 35 341 (nmin (259 + 1) 82) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1728 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 259 82 82 35 = (378432, 56505744, 19918530) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 190 82 82 35 80 180 0 = 979548 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 190 82 82 35 80 100 979548 = 8344889 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 190 82 82 35 80 20 8344889 = 20567530 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 190 82 82 35 20 0 20567530 = 20838185 := by decide +kernel
private theorem hTR_o8 : triRankFastB 190 259 82 82 35 = 20838185 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 383 0 0 = (1389101, 16670981) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 343 1389101 16670981 = (9687191, 149603010) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 303 9687191 149603010 = (22724136, 540770072) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 263 22724136 540770072 = (33348221, 1225348494) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 223 33348221 1225348494 = (41215701, 2043285174) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 183 41215701 2043285174 = (46318381, 2774537054) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 143 46318381 2774537054 = (48693151, 3205340064) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 103 48693151 3205340064 = (49088191, 3290834329) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 63 49088191 3290834329 = (49088191, 3290834329) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 40 23 49088191 3290834329 = (49088191, 3290834329) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 259 82 82 35 341 8 41 cML_o8 rIL_o8 1728 23 0 49088191 3290834329 = (49088191, 3290834329) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 259 82 82 35 341 8 = (49088191, 3290834329) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 82 + 341 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 2801 3050 1 ⟨190, 259, 82, 82, 35, 8, 17615⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 293 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 293 (nmin (220 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 73 73 32 = (255717, 32631060, 11991804) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 73 73 32 80 141 0 = 1018623 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 73 73 32 80 61 1018623 = 7913691 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 73 73 32 61 0 7913691 = 11976708 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 73 73 32 = 11976708 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 326 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 286 1198701 6000426 = (8091267, 69658252) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 246 8091267 69658252 = (16959427, 285076918) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 206 16959427 285076918 = (23926727, 686043538) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 166 23926727 686043538 = (28683607, 1146290758) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 126 28683607 1146290758 = (31229057, 1490214008) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 86 31229057 1490214008 = (31888077, 1602640438) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 46 31888077 1602640438 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 6 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 6 0 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 73 73 32 293 1 = (31895082, 1604078626) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 293 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 2801 3050 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=38, D=52, w=15, t=15, u=6, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 40 42 0 0 = (72541, 728160) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 40 2 72541 728160 = (86716, 1191345) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 2 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 2801 3050 2 ⟨38, 52, 15, 15, 6, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=95, D=129, w=41, t=41, u=18, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453, 455]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem hMF_h1 : cFastB 41 41 18 170 41 41 = 456 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 456 = 21 := by decide +kernel
private theorem hML_h1 : buildCMid 41 41 18 170 (nmin (129 + 1) 41) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 456 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 129 41 41 18 = (49932, 3714652, 1312634) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 95 41 41 18 80 50 0 = 559484 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 95 41 41 18 50 0 559484 = 1387732 := by decide +kernel
private theorem hTR_h1 : triRankFastB 95 129 41 41 18 = 1387732 := by
  apply triRankFastB_of_chunk
  rw [show 129 + 1 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 129 41 41 18 170 12 21 cML_h1 rIL_h1 456 40 171 0 0 = (591488, 9490001) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 129 41 41 18 170 12 21 cML_h1 rIL_h1 456 40 131 591488 9490001 = (1943265, 55205030) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 129 41 41 18 170 12 21 cML_h1 rIL_h1 456 40 91 1943265 55205030 = (2569310, 100143779) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 129 41 41 18 170 12 21 cML_h1 rIL_h1 456 40 51 2569310 100143779 = (2626116, 106018075) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 129 41 41 18 170 12 21 cML_h1 rIL_h1 456 40 11 2626116 106018075 = (2626116, 106018075) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 129 41 41 18 170 12 21 cML_h1 rIL_h1 456 11 0 2626116 106018075 = (2626116, 106018075) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 129 41 41 18 170 12 = (2626116, 106018075) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 41 + 170 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 2801 3050 2 ⟨95, 129, 41, 41, 18, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
