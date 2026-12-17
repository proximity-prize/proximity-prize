import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win1 : WindowCert :=
  { lo := 1821, hi := 1970
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 36610⟩,
    ⟨105, 143, 45, 44, 20, 1, 19120⟩,
    ⟨116, 158, 50, 49, 23, 2, 1863⟩,
    ⟨134, 182, 58, 58, 24, 3, 906⟩,
    ⟨125, 170, 54, 54, 24, 4, 11881⟩,
    ⟨132, 179, 57, 57, 25, 5, 11334⟩,
    ⟨137, 186, 60, 59, 27, 6, 12551⟩,
    ⟨143, 194, 62, 62, 28, 7, 11377⟩,
    ⟨170, 231, 74, 73, 33, 12, 16086⟩
    ]
    h0 := ⟨48, 65, 20, 20, 8, 1, 86⟩
    h1 := ⟨133, 181, 58, 57, 26, 20, 167⟩ }

-- Window 1, o0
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
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 1821 1970 1 ⟨98, 133, 42, 41, 18, 0, 36610⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 1, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526]
private theorem hMF_o1 : cFastB 45 44 20 188 44 45 = 545 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 545 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 45 44 20 188 (nmin (143 + 1) 44) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 545 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 143 45 44 20 = (66240, 5454880, 1913720) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 105 45 44 20 80 64 0 = 593978 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 105 45 44 20 64 0 593978 = 2028908 := by decide +kernel
private theorem hTR_o1 : triRankFastB 105 143 45 44 20 = 2028908 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 193 0 0 = (740551, 3722073) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 153 740551 3722073 = (3013587, 38827424) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 113 3013587 38827424 = (4547809, 114141983) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 73 4547809 114141983 = (5213610, 171716951) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 33 5213610 171716951 = (5271499, 178513306) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 33 0 5271499 178513306 = (5271499, 178513306) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 143 45 44 20 188 1 = (5271499, 178513306) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 1821 1970 1 ⟨105, 143, 45, 44, 20, 1, 19120⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 1, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 50 49 23 208 49 50 = 671 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 671 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 49 23 208 (nmin (158 + 1) 49) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 671 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 158 50 49 23 = (89939, 8190032, 2897054) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 116 50 49 23 80 79 0 = 659267 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 116 50 49 23 79 0 659267 = 3036954 := by decide +kernel
private theorem hTR_o2 : triRankFastB 116 158 50 49 23 = 3036954 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 158 50 49 23 208 2 25 cML_o2 rIL_o2 671 40 218 0 0 = (823851, 4960170) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 158 50 49 23 208 2 25 cML_o2 rIL_o2 671 40 178 823851 4960170 = (3879340, 49980308) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 158 50 49 23 208 2 25 cML_o2 rIL_o2 671 40 138 3879340 49980308 = (6191385, 156821913) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 158 50 49 23 208 2 25 cML_o2 rIL_o2 671 40 98 6191385 156821913 = (7431101, 261776361) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 158 50 49 23 208 2 25 cML_o2 rIL_o2 671 40 58 7431101 261776361 = (7708031, 294625745) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 158 50 49 23 208 2 25 cML_o2 rIL_o2 671 40 18 7708031 294625745 = (7708158, 294645252) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 158 50 49 23 208 2 25 cML_o2 rIL_o2 671 18 0 7708158 294645252 = (7708158, 294645252) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 158 50 49 23 208 2 = (7708158, 294645252) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 1821 1970 1 ⟨116, 158, 50, 49, 23, 2, 1863⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 1, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 599, 622, 644, 665, 685, 704, 722, 739, 755, 770, 784, 797, 809, 820, 830, 839, 847, 854, 860, 865, 869, 872, 874]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 58 58 24 240 58 58 = 875 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 875 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 58 24 240 (nmin (182 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 875 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 58 58 24 = (134750, 14148750, 4989600) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 58 58 24 80 103 0 = 752680 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 58 58 24 80 23 752680 = 4994269 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 58 58 24 23 0 4994269 = 5264519 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 58 58 24 = 5264519 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 40 258 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 40 218 960701 6738268 = (5326365, 66671525) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 40 178 5326365 66671525 = (9251000, 226480941) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 40 138 9251000 226480941 = (11790340, 428218001) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 40 98 11790340 428218001 = (12937959, 562657972) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 40 58 12937959 562657972 = (13076407, 583378364) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 40 18 13076407 583378364 = (13076407, 583378364) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 58 58 24 240 3 29 cML_o3 rIL_o3 875 18 0 13076407 583378364 = (13076407, 583378364) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 58 58 24 240 3 = (13076407, 583378364) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 1821 1970 1 ⟨134, 182, 58, 58, 24, 3, 906⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 1, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754]
private theorem hMF_o4 : cFastB 54 54 24 224 54 54 = 775 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 54 54 24 224 (nmin (170 + 1) 54) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 775 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 170 54 54 24 = (111600, 10941450, 3875700) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 125 54 54 24 80 91 0 = 710740 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 125 54 54 24 80 11 710740 = 4029611 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 125 54 54 24 11 0 4029611 = 4063216 := by decide +kernel
private theorem hTR_o4 : triRankFastB 125 170 54 54 24 = 4063216 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 170 54 54 24 224 4 27 cML_o4 rIL_o4 775 40 238 0 0 = (883351, 7082262) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 170 54 54 24 224 4 27 cML_o4 rIL_o4 775 40 198 883351 7082262 = (4543761, 65852531) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 170 54 54 24 224 4 27 cML_o4 rIL_o4 775 40 158 4543761 65852531 = (7517399, 204551246) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 170 54 54 24 224 4 27 cML_o4 rIL_o4 775 40 118 7517399 204551246 = (9253819, 352943386) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 170 54 54 24 224 4 27 cML_o4 rIL_o4 775 40 78 9253819 352943386 = (9802295, 419512880) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 170 54 54 24 224 4 27 cML_o4 rIL_o4 775 40 38 9802295 419512880 = (9813817, 421280154) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 170 54 54 24 224 4 27 cML_o4 rIL_o4 775 38 0 9813817 421280154 = (9813817, 421280154) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 170 54 54 24 224 4 = (9813817, 421280154) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 1821 1970 1 ⟨125, 170, 54, 54, 24, 4, 11881⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 1, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855]
private theorem hMF_o5 : cFastB 57 57 25 236 57 57 = 858 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 57 57 25 236 (nmin (179 + 1) 57) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 858 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 179 57 57 25 = (129987, 13423124, 4760275) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 132 57 57 25 80 100 0 = 756616 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 132 57 57 25 80 20 756616 = 4832027 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 132 57 57 25 20 0 4832027 = 5013362 := by decide +kernel
private theorem hTR_o5 : triRankFastB 132 179 57 57 25 = 5013362 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 40 253 0 0 = (930951, 8392725) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 40 213 930951 8392725 = (5084956, 76339696) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 40 173 5084956 76339696 = (8672591, 240311597) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 40 133 8672591 240311597 = (10892911, 428285177) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 40 93 10892911 428285177 = (11761677, 534033627) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 40 53 11761677 534033627 = (11817439, 542600757) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 40 13 11817439 542600757 = (11817439, 542600757) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 179 57 57 25 236 5 29 cML_o5 rIL_o5 858 13 0 11817439 542600757 = (11817439, 542600757) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 179 57 57 25 236 5 = (11817439, 542600757) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 1821 1970 1 ⟨132, 179, 57, 57, 25, 5, 11334⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 1, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929]
private theorem hMF_o6 : cFastB 60 59 27 246 59 60 = 951 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 951 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 60 59 27 246 (nmin (186 + 1) 59) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 951 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 186 60 59 27 = (149337, 16049617, 5766638) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 137 60 59 27 80 107 0 = 807967 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 137 60 59 27 80 27 807967 = 5524516 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 137 60 59 27 27 0 5524516 = 5953861 := by decide +kernel
private theorem hTR_o6 : triRankFastB 137 186 60 59 27 = 5953861 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 40 266 0 0 = (966651, 9679710) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 40 226 966651 9679710 = (5581028, 86450465) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 40 186 5581028 86450465 = (9815009, 275258896) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 40 146 9815009 275258896 = (12537229, 502709296) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 40 106 12537229 502709296 = (13746484, 649366791) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 40 66 13746484 649366791 = (13881394, 670133166) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 40 26 13881394 670133166 = (13881394, 670133166) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 186 60 59 27 246 6 30 cML_o6 rIL_o6 951 26 0 13881394 670133166 = (13881394, 670133166) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 186 60 59 27 246 6 = (13881394, 670133166) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 1821 1970 1 ⟨137, 186, 60, 59, 27, 6, 12551⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 1, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem hMF_o7 : cFastB 62 62 28 256 62 62 = 1015 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o7 : buildCMid 62 62 28 256 (nmin (194 + 1) 62) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1015 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 194 62 62 28 = (166460, 18639460, 6650280) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 143 62 62 28 80 115 0 = 822226 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 143 62 62 28 80 35 822226 = 6035474 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 143 62 62 28 35 0 6035474 = 6942275 := by decide +kernel
private theorem hTR_o7 : triRankFastB 143 194 62 62 28 = 6942275 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 40 278 0 0 = (1008301, 11103384) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 40 238 1008301 11103384 = (6022126, 97576286) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 40 198 6022126 97576286 = (10833773, 311552272) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 40 158 10833773 311552272 = (14034433, 578715492) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 40 118 14034433 578715492 = (15612843, 770886259) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 40 78 15612843 770886259 = (15878520, 812215815) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 40 38 15878520 812215815 = (15878520, 812215815) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 194 62 62 28 256 7 31 cML_o7 rIL_o7 1015 38 0 15878520 812215815 = (15878520, 812215815) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 194 62 62 28 256 7 = (15878520, 812215815) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 62 + 256 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 1821 1970 1 ⟨143, 194, 62, 62, 28, 7, 11377⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 1, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406]
private theorem hMF_o8 : cFastB 74 73 33 305 73 74 = 1427 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1427 = 37 := by decide +kernel
private theorem hML_o8 : buildCMid 74 73 33 305 (nmin (231 + 1) 73) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 1427 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 231 74 73 33 = (278302, 37115924, 13262401) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 170 74 73 33 80 152 0 = 951905 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 170 74 73 33 80 72 951905 = 7778303 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 170 74 73 33 72 0 7778303 = 13749995 := by decide +kernel
private theorem hTR_o8 : triRankFastB 170 231 74 73 33 = 13749995 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 339 0 0 = (1198701, 19186137) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 299 1198701 19186137 = (8131739, 160328943) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 259 8131739 160328943 = (16856102, 523766979) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 219 16856102 523766979 = (23354282, 1044752159) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 179 23354282 1044752159 = (27569262, 1548980539) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 139 27569262 1548980539 = (29512987, 1855894408) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 99 29512987 1855894408 = (29784073, 1908055068) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 59 29784073 1908055068 = (29784073, 1908055068) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 40 19 29784073 1908055068 = (29784073, 1908055068) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 231 74 73 33 305 12 37 cML_o8 rIL_o8 1427 19 0 29784073 1908055068 = (29784073, 1908055068) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 231 74 73 33 305 12 = (29784073, 1908055068) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 1821 1970 1 ⟨170, 231, 74, 73, 33, 12, 16086⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 1, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 20 20 8 85 20 20 = 117 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 8 85 (nmin (65 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 117 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 65 20 20 8 = (6552, 244491, 82590) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 48 20 20 8 66 0 0 = 93758 := by decide +kernel
private theorem hTR_h0 : triRankFastB 48 65 20 20 8 = 93758 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 65 20 20 8 85 1 10 cML_h0 rIL_h0 117 40 65 0 0 = (151025, 1260484) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 65 20 20 8 85 1 10 cML_h0 rIL_h0 117 40 25 151025 1260484 = (227881, 3748492) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 65 20 20 8 85 1 10 cML_h0 rIL_h0 117 25 0 227881 3748492 = (227921, 3750982) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 65 20 20 8 85 1 = (227921, 3750982) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 85 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 1821 1970 2 ⟨48, 65, 20, 20, 8, 1, 86⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 1, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852]
private theorem hMF_h1 : cFastB 58 57 26 239 57 58 = 890 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 890 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 58 57 26 239 (nmin (181 + 1) 57) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 890 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 181 58 57 26 = (136199, 14231678, 5082308) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 133 58 57 26 80 102 0 = 764816 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 133 58 57 26 80 22 764816 = 5024581 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 133 58 57 26 22 0 5024581 = 5261895 := by decide +kernel
private theorem hTR_h1 : triRankFastB 133 181 58 57 26 = 5261895 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 40 257 0 0 = (853601, 20502683) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 40 217 853601 20502683 = (4632144, 145485101) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 40 177 4632144 145485101 = (7643984, 348149041) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 40 137 7643984 348149041 = (9231824, 516881770) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 40 97 9231824 516881770 = (9535367, 559659142) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 40 57 9535367 559659142 = (9535367, 559659142) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 40 17 9535367 559659142 = (9535367, 559659142) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 181 58 57 26 239 20 29 cML_h1 rIL_h1 890 17 0 9535367 559659142 = (9535367, 559659142) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 181 58 57 26 239 20 = (9535367, 559659142) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 1821 1970 2 ⟨133, 181, 58, 57, 26, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
