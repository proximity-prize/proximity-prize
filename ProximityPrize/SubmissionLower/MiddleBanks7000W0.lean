import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win0 : WindowCert :=
  { lo := 1609, hi := 1820
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 32785⟩,
    ⟨104, 141, 45, 44, 20, 1, 54191⟩,
    ⟨114, 155, 50, 49, 23, 2, 1771⟩,
    ⟨128, 174, 55, 55, 24, 3, 926⟩,
    ⟨145, 197, 64, 64, 28, 4, 568⟩,
    ⟨129, 175, 56, 55, 25, 5, 9711⟩,
    ⟨134, 182, 58, 58, 26, 6, 9824⟩,
    ⟨139, 189, 60, 60, 27, 7, 13788⟩,
    ⟨168, 228, 72, 70, 31, 12, 10468⟩
    ]
    h0 := ⟨52, 71, 22, 22, 9, 1, 84⟩
    h1 := ⟨132, 179, 58, 57, 26, 18, 151⟩ }

-- Window 0, o0
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462]
private theorem hMF_o0 : cFastB 42 41 18 175 41 42 = 474 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 474 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 42 41 18 175 (nmin (133 + 1) 41) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 474 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 133 42 41 18 = (53583, 4105450, 1438616) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 98 42 41 18 80 54 0 = 564302 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 98 42 41 18 54 0 564302 = 1539346 := by decide +kernel
private theorem hTR_o0 : triRankFastB 98 133 42 41 18 = 1539346 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 177 0 0 = (686657, 2768731) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 137 686657 2768731 = (2522558, 30961701) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 97 2522558 30961701 = (3679913, 88390227) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 57 3679913 88390227 = (4091613, 123731411) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 17 4091613 123731411 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 17 0 4104029 125173759 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 133 42 41 18 175 0 = (4104029, 125173759) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 42 + 175 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1609 1820 1 ⟨98, 133, 42, 41, 18, 0, 32785⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 0, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526]
private theorem hMF_o1 : cFastB 45 44 20 186 44 45 = 545 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 545 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 45 44 20 186 (nmin (141 + 1) 44) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 545 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 141 45 44 20 = (65150, 5299555, 1881400) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 104 45 44 20 80 62 0 = 616838 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 104 45 44 20 62 0 616838 = 1983887 := by decide +kernel
private theorem hTR_o1 : triRankFastB 104 141 45 44 20 = 1983887 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 141 45 44 20 186 1 23 cML_o1 rIL_o1 545 40 191 0 0 = (728651, 3662895) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 141 45 44 20 186 1 23 cML_o1 rIL_o1 545 40 151 728651 3662895 = (2958707, 38083638) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 141 45 44 20 186 1 23 cML_o1 rIL_o1 545 40 111 2958707 38083638 = (4449329, 111167441) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 141 45 44 20 186 1 23 cML_o1 rIL_o1 545 40 71 4449329 111167441 = (5073184, 164948247) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 141 45 44 20 186 1 23 cML_o1 rIL_o1 545 40 31 5073184 164948247 = (5119194, 170329349) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 141 45 44 20 186 1 23 cML_o1 rIL_o1 545 31 0 5119194 170329349 = (5119194, 170329349) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 141 45 44 20 186 1 = (5119194, 170329349) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 45 + 186 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1609 1820 1 ⟨104, 141, 45, 44, 20, 1, 54191⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 0, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 50 49 23 205 49 50 = 671 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 671 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 49 23 205 (nmin (155 + 1) 49) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 671 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 155 50 49 23 = (87926, 7873991, 2830520) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 114 50 49 23 80 76 0 = 684864 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 114 50 49 23 76 0 684864 = 2915402 := by decide +kernel
private theorem hTR_o2 : triRankFastB 114 155 50 49 23 = 2915402 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 155 50 49 23 205 2 25 cML_o2 rIL_o2 671 40 215 0 0 = (806001, 4853553) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 155 50 49 23 205 2 25 cML_o2 rIL_o2 671 40 175 806001 4853553 = (3784834, 48724130) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 155 50 49 23 205 2 25 cML_o2 rIL_o2 671 40 135 3784834 48724130 = (6016359, 151709190) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 155 50 49 23 205 2 25 cML_o2 rIL_o2 671 40 95 6016359 151709190 = (7175674, 249602910) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 155 50 49 23 205 2 25 cML_o2 rIL_o2 671 40 55 7175674 249602910 = (7402914, 276372022) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 155 50 49 23 205 2 25 cML_o2 rIL_o2 671 40 15 7402914 276372022 = (7402914, 276372022) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 155 50 49 23 205 2 25 cML_o2 rIL_o2 671 15 0 7402914 276372022 = (7402914, 276372022) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 155 50 49 23 205 2 = (7402914, 276372022) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 205 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1609 1820 1 ⟨114, 155, 50, 49, 23, 2, 1771⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 0, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794]
private theorem hMF_o3 : cFastB 55 55 24 229 55 55 = 800 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 55 55 24 229 (nmin (174 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 800 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 174 55 55 24 = (118000, 11833600, 4167700) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 128 55 55 24 80 95 0 = 714755 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 128 55 55 24 80 15 714755 = 4325441 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 128 55 55 24 15 0 4325441 = 4405341 := by decide +kernel
private theorem hTR_o3 : triRankFastB 128 174 55 55 24 = 4405341 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 40 244 0 0 = (913101, 6406356) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 40 204 913101 6406356 = (4808280, 62697515) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 40 164 4808280 62697515 = (8093953, 205576258) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 40 124 8093953 205576258 = (10105793, 371181818) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 40 84 10105793 371181818 = (10864288, 461494578) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 40 44 10864288 461494578 = (10905494, 467701117) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 40 4 10905494 467701117 = (10905494, 467701117) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 174 55 55 24 229 3 28 cML_o3 rIL_o3 800 4 0 10905494 467701117 = (10905494, 467701117) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 174 55 55 24 229 3 = (10905494, 467701117) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1609 1820 1 ⟨128, 174, 55, 55, 24, 3, 926⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 0, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070, 1072]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 28 261 64 64 = 1073 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1073 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 28 261 (nmin (197 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1073 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 197 64 64 28 = (178118, 20295795, 7322036) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 145 64 64 28 80 118 0 = 861062 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 145 64 64 28 80 38 861062 = 6355506 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 145 64 64 28 38 0 6355506 = 7495678 := by decide +kernel
private theorem hTR_o4 : triRankFastB 145 197 64 64 28 = 7495678 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 285 0 0 = (1044001, 8363115) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 245 1044001 8363115 = (6417836, 80720645) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 205 6417836 80720645 = (11922342, 283752159) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 165 11922342 283752159 = (15755922, 571373539) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 125 15755922 571373539 = (17872851, 812040926) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 85 17872851 812040926 = (18441911, 896923497) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 45 18441911 896923497 = (18447926, 898024125) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 40 5 18447926 898024125 = (18447926, 898024125) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 197 64 64 28 261 4 32 cML_o4 rIL_o4 1073 5 0 18447926 898024125 = (18447926, 898024125) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 197 64 64 28 261 4 = (18447926, 898024125) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 261 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1609 1820 1 ⟨145, 197, 64, 64, 28, 4, 568⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 0, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825]
private theorem hMF_o5 : cFastB 56 55 25 231 55 56 = 831 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 831 = 28 := by decide +kernel
private theorem hML_o5 : buildCMid 56 55 25 231 (nmin (175 + 1) 55) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 831 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 175 56 55 25 = (123016, 12425580, 4429660) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 129 56 55 25 80 96 0 = 751238 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 129 56 55 25 80 16 751238 = 4535708 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 129 56 55 25 16 0 4535708 = 4631792 := by decide +kernel
private theorem hTR_o5 : triRankFastB 129 175 56 55 25 = 4631792 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 40 247 0 0 = (907151, 8179169) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 40 207 907151 8179169 = (4857981, 73988397) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 40 167 4857981 73988397 = (8182011, 229196456) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 40 127 8182011 229196456 = (10180151, 400253476) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 40 87 10180151 400253476 = (10884366, 486263863) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 40 47 10884366 486263863 = (10911777, 490485361) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 40 7 10911777 490485361 = (10911777, 490485361) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 175 56 55 25 231 5 28 cML_o5 rIL_o5 831 7 0 10911777 490485361 = (10911777, 490485361) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 175 56 55 25 231 5 = (10911777, 490485361) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1609 1820 1 ⟨129, 175, 56, 55, 25, 5, 9711⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 0, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867]
private theorem hMF_o6 : cFastB 58 58 26 240 58 58 = 891 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o6 : buildCMid 58 58 26 240 (nmin (182 + 1) 58) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 891 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 182 58 58 26 = (137214, 14408658, 5123646) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 134 58 58 26 80 103 0 = 766173 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 134 58 58 26 80 23 766173 = 5088911 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 134 58 58 26 23 0 5088911 = 5359161 := by decide +kernel
private theorem hTR_o6 : triRankFastB 134 182 58 58 26 = 5359161 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 40 258 0 0 = (942851, 9442354) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 40 218 942851 9442354 = (5254735, 83722581) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 40 178 5254735 83722581 = (9039304, 260065827) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 40 138 9039304 260065827 = (11403564, 462488887) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 40 98 11403564 462488887 = (12359084, 579913923) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 40 58 12359084 579913923 = (12429498, 590828859) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 40 18 12429498 590828859 = (12429498, 590828859) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 182 58 58 26 240 6 29 cML_o6 rIL_o6 891 18 0 12429498 590828859 = (12429498, 590828859) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 182 58 58 26 240 6 = (12429498, 590828859) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1609 1820 1 ⟨134, 182, 58, 58, 26, 6, 9824⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 0, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940]
private theorem hMF_o7 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o7 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 952 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 139 60 60 27 80 110 0 = 779068 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 139 60 60 27 80 30 779068 = 5583340 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 139 60 60 27 30 0 5583340 = 6164459 := by decide +kernel
private theorem hTR_o7 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 269 0 0 = (978551, 10776939) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 229 978551 10776939 = (5654228, 94019389) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 189 5654228 94019389 = (9935256, 292968988) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 149 9935256 292968988 = (12700216, 529559228) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 109 12700216 529559228 = (13948042, 683582466) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 69 13948042 683582466 = (14093554, 706321643) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 29 14093554 706321643 = (14093554, 706321643) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 29 0 14093554 706321643 = (14093554, 706321643) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 189 60 60 27 249 7 = (14093554, 706321643) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1609 1820 1 ⟨139, 189, 60, 60, 27, 7, 13788⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 0, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 879, 909, 938, 966, 993, 1019, 1044, 1068, 1091, 1113, 1134, 1154, 1173, 1191, 1208, 1224, 1239, 1253, 1266, 1278, 1289, 1299, 1308, 1316, 1323, 1329, 1334, 1338]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326]
private theorem hMF_o8 : cFastB 72 70 31 300 70 72 = 1341 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1341 = 36 := by decide +kernel
private theorem hML_o8 : buildCMid 72 70 31 300 (nmin (228 + 1) 70) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 1341 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 228 72 70 31 = (258919, 34012936, 11959750) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 168 72 70 31 80 149 0 = 897064 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 168 72 70 31 80 69 897064 = 7399198 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 168 72 70 31 69 0 7399198 = 12701031 := by decide +kernel
private theorem hTR_o8 : triRankFastB 168 228 72 70 31 = 12701031 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 332 0 0 = (1180851, 18901020) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 292 1180851 18901020 = (7884562, 157409856) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 252 7884562 157409856 = (15868387, 505893637) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 212 15868387 505893637 = (21743127, 990707717) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 172 21743127 990707717 = (25472267, 1445406597) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 132 25472267 1445406597 = (27075828, 1701892761) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 92 27075828 1701892761 = (27243443, 1734404864) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 52 27243443 1734404864 = (27243443, 1734404864) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 40 12 27243443 1734404864 = (27243443, 1734404864) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 228 72 70 31 300 12 36 cML_o8 rIL_o8 1341 12 0 27243443 1734404864 = (27243443, 1734404864) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 228 72 70 31 300 12 = (27243443, 1734404864) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 72 + 300 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1609 1820 1 ⟨168, 228, 72, 70, 31, 12, 10468⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 0, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 140 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 52 22 22 9 72 0 0 = 130596 := by decide +kernel
private theorem hTR_h0 : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 71 22 22 9 93 1 11 cML_h0 rIL_h0 140 40 75 0 0 = (193628, 1485390) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 71 22 22 9 93 1 11 cML_h0 rIL_h0 140 40 35 193628 1485390 = (324243, 5666578) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 71 22 22 9 93 1 11 cML_h0 rIL_h0 140 35 0 324243 5666578 = (326533, 5805474) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1609 1820 2 ⟨52, 71, 22, 22, 9, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 0, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856]
private theorem hMF_h1 : cFastB 58 57 26 237 57 58 = 890 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 890 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 58 57 26 237 (nmin (179 + 1) 57) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 890 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 179 58 57 26 = (134419, 13910388, 5014132) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 132 58 57 26 80 100 0 = 794421 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 132 58 57 26 80 20 794421 = 4987881 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 132 58 57 26 20 0 4987881 = 5169216 := by decide +kernel
private theorem hTR_h1 : triRankFastB 132 179 58 57 26 = 5169216 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 40 255 0 0 = (853601, 18795481) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 40 215 853601 18795481 = (4637118, 135811391) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 40 175 4637118 135811391 = (7661878, 332109611) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 40 135 7661878 332109611 = (9262638, 498358220) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 40 95 9262638 498358220 = (9576670, 541872738) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 40 55 9576670 541872738 = (9576670, 541872738) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 40 15 9576670 541872738 = (9576670, 541872738) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 179 58 57 26 237 18 29 cML_h1 rIL_h1 890 15 0 9576670 541872738 = (9576670, 541872738) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 179 58 57 26 237 18 = (9576670, 541872738) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 58 + 237 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1609 1820 2 ⟨132, 179, 58, 57, 26, 18, 151⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
