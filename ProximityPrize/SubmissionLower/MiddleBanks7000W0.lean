import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win0.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=29085
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600]
private theorem hMF_o0 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 621 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o0 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 207 0 0 = (794101, 3194273) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 167 794101 3194273 = (3572099, 37879709) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 127 3572099 37879709 = (5637963, 126850629) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 87 5637963 126850629 = (6712143, 214181529) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 47 6712143 214181529 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 7 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 7 0 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 151 48 48 22 199 0 = (6922323, 238245968) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1101 1200 1 ⟨111, 151, 48, 48, 22, 0, 29085⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win0.o1: S=117, D=159, w=50, t=50, u=24, g=1, A=101439
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 399, 422, 444, 465, 485, 504, 522, 539, 555, 570, 584, 597, 609, 620, 630, 639, 647, 654, 660, 665, 669, 672, 674]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 50 50 24 209 50 50 = 675 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 675 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 24 209 (nmin (159 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 675 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 159 50 50 24 = (91125, 8345475, 2944575) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 117 50 50 24 80 80 0 = 663625 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 117 50 50 24 80 0 663625 = 3115370 := by decide +kernel
private theorem hTR_o1 : triRankFastB 117 159 50 50 24 = 3115370 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 159 50 50 24 209 1 25 cML_o1 rIL_o1 675 40 219 0 0 = (835751, 4195497) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 159 50 50 24 209 1 25 cML_o1 rIL_o1 675 40 179 835751 4195497 = (3971277, 45648913) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 159 50 50 24 209 1 25 cML_o1 rIL_o1 675 40 139 3971277 45648913 = (6395375, 151309947) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 159 50 50 24 209 1 25 cML_o1 rIL_o1 675 40 99 6395375 151309947 = (7741836, 261877372) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 159 50 50 24 209 1 25 cML_o1 rIL_o1 675 40 59 7741836 261877372 = (8090846, 302626682) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 159 50 50 24 209 1 25 cML_o1 rIL_o1 675 40 19 8090846 302626682 = (8092312, 302846076) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 159 50 50 24 209 1 25 cML_o1 rIL_o1 675 19 0 8092312 302846076 = (8092312, 302846076) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 159 50 50 24 209 1 = (8092312, 302846076) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 209 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1101 1200 1 ⟨117, 159, 50, 50, 24, 1, 101439⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win0.o2: S=122, D=166, w=53, t=53, u=24, g=2, A=29085
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 750 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_o2 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 232 0 0 = (871451, 5244482) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 192 871451 5244482 = (4414385, 53716423) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 152 4414385 53716423 = (7293643, 177656386) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 112 7293643 177656386 = (8977603, 315268526) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 72 8977603 315268526 = (9514179, 378334894) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 32 9514179 378334894 = (9526198, 380128237) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 32 0 9526198 380128237 = (9526198, 380128237) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 166 53 53 24 219 2 = (9526198, 380128237) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1101 1200 1 ⟨122, 166, 53, 53, 24, 2, 29085⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win0.o3: S=126, D=171, w=55, t=55, u=26, g=3, A=21880
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794]
private theorem hMF_o3 : cFastB 55 55 26 226 55 55 = 810 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 55 55 26 226 (nmin (171 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 810 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 171 55 55 26 = (117045, 11561805, 4157118) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 126 55 55 26 80 92 0 = 751904 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 126 55 55 26 80 12 751904 = 4254822 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 126 55 55 26 12 0 4254822 = 4297683 := by decide +kernel
private theorem hTR_o3 : triRankFastB 126 171 55 55 26 = 4297683 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 40 241 0 0 = (895251, 6281889) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 40 201 895251 6281889 = (4742093, 61388937) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 40 161 4742093 61388937 = (7978989, 201232020) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 40 121 7978989 201232020 = (9926229, 360801560) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 40 81 9926229 360801560 = (10615600, 442385488) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 40 41 10615600 442385488 = (10643752, 446604748) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 40 1 10643752 446604748 = (10643752, 446604748) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 171 55 55 26 226 3 28 cML_o3 rIL_o3 810 1 0 10643752 446604748 = (10643752, 446604748) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 171 55 55 26 226 3 = (10643752, 446604748) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1101 1200 1 ⟨126, 171, 55, 55, 26, 3, 21880⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win0.o4: S=131, D=178, w=57, t=57, u=26, g=4, A=13714
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840]
private theorem hMF_o4 : cFastB 57 57 26 235 57 57 = 864 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o4 : buildCMid 57 57 26 235 (nmin (178 + 1) 57) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 864 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 178 57 57 26 = (130032, 13362768, 4777218) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 131 57 57 26 80 99 0 = 761925 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 131 57 57 26 80 19 761925 = 4802260 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 131 57 57 26 19 0 4802260 = 4958535 := by decide +kernel
private theorem hTR_o4 : triRankFastB 131 178 57 57 26 = 4958535 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 40 252 0 0 = (930951, 7461774) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 40 212 930951 7461774 = (5115977, 70410563) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 40 172 5115977 70410563 = (8771104, 229298118) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 40 132 8771104 229298118 = (11052024, 417059518) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 40 92 11052024 417059518 = (11970250, 526731877) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 40 52 11970250 526731877 = (12038364, 537035394) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 40 12 12038364 537035394 = (12038364, 537035394) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 178 57 57 26 235 4 29 cML_o4 rIL_o4 864 12 0 12038364 537035394 = (12038364, 537035394) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 178 57 57 26 235 4 = (12038364, 537035394) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1101 1200 1 ⟨131, 178, 57, 57, 26, 4, 13714⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win0.o5: S=140, D=190, w=61, t=61, u=29, g=5, A=1712
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979]
private theorem hMF_o5 : cFastB 61 61 29 251 61 61 = 990 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 61 61 29 251 (nmin (190 + 1) 61) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 990 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 190 61 61 29 = (158895, 17436210, 6264900) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 140 61 61 29 80 111 0 = 821700 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 140 61 61 29 80 31 821700 = 5838810 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 140 61 61 29 31 0 5838810 = 6479780 := by decide +kernel
private theorem hTR_o5 : triRankFastB 140 190 61 61 29 = 6479780 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 40 272 0 0 = (996401, 8980004) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 40 232 996401 8980004 = (5892033, 83058237) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 40 192 5892033 83058237 = (10563750, 276771221) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 40 152 10563750 276771221 = (13669870, 525985841) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 40 112 13669870 525985841 = (15194824, 706497486) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 40 72 15194824 706497486 = (15452103, 745581292) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 40 32 15452103 745581292 = (15452103, 745581292) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 190 61 61 29 251 5 31 cML_o5 rIL_o5 990 32 0 15452103 745581292 = (15452103, 745581292) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 190 61 61 29 251 5 = (15452103, 745581292) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1101 1200 1 ⟨140, 190, 61, 61, 29, 5, 1712⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win0.o6: S=140, D=191, w=60, t=60, u=28, g=6, A=47606
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929]
private theorem hMF_o6 : cFastB 60 60 28 251 60 60 = 957 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 60 60 28 251 (nmin (191 + 1) 60) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 957 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 191 60 60 28 = (155034, 17054378, 6010018) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 140 60 60 28 80 112 0 = 753621 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 140 60 60 28 80 32 753621 = 5604294 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 140 60 60 28 32 0 5604294 = 6301831 := by decide +kernel
private theorem hTR_o6 : triRankFastB 140 191 60 60 28 = 6301831 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 40 271 0 0 = (996401, 9976405) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 40 231 996401 9976405 = (5793171, 89504027) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 40 191 5793171 89504027 = (10249471, 287804877) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 40 151 10249471 287804877 = (13184811, 532970617) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 40 111 13184811 532970617 = (14591905, 704085119) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 40 71 14591905 704085119 = (14803141, 736796967) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 40 31 14803141 736796967 = (14803141, 736796967) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 191 60 60 28 251 6 30 cML_o6 rIL_o6 957 31 0 14803141 736796967 = (14803141, 736796967) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 191 60 60 28 251 6 = (14803141, 736796967) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 60 + 251 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1101 1200 1 ⟨140, 191, 60, 60, 28, 6, 47606⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win0.o7: S=147, D=200, w=64, t=64, u=27, g=7, A=7082
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038]
private theorem hMF_o7 : cFastB 64 64 27 264 64 64 = 1064 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 64 64 27 264 (nmin (200 + 1) 64) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1064 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 200 64 64 27 = (179816, 20759970, 7366730) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 147 64 64 27 80 121 0 = 822084 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 147 64 64 27 80 41 822084 = 6284909 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 147 64 64 27 41 0 6284909 = 7677681 := by decide +kernel
private theorem hTR_o7 : triRankFastB 147 200 64 64 27 = 7677681 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 288 0 0 = (1044001, 11495118) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 248 1044001 11495118 = (6374537, 101555274) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 208 6374537 101555274 = (11706104, 329904606) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 168 11706104 329904606 = (15356224, 628114886) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 128 15356224 628114886 = (17304094, 862554490) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 88 17304094 862554490 = (17752974, 932356117) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 48 17752974 932356117 = (17754020, 932556320) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 40 8 17754020 932556320 = (17754020, 932556320) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 200 64 64 27 264 7 32 cML_o7 rIL_o7 1064 8 0 17754020 932556320 = (17754020, 932556320) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 200 64 64 27 264 7 = (17754020, 932556320) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1101 1200 1 ⟨147, 200, 64, 64, 27, 7, 7082⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win0.o8: S=148, D=201, w=67, t=66, u=31, g=8, A=18616
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152]
private theorem hMF_o8 : cFastB 67 66 31 268 66 67 = 1183 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1183 = 34 := by decide +kernel
private theorem hML_o8 : buildCMid 67 66 31 268 (nmin (201 + 1) 66) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1183 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 201 67 66 31 = (199369, 23255798, 8611403) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 148 67 66 31 80 122 0 = 954721 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 148 67 66 31 80 42 954721 = 7003136 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 148 67 66 31 42 0 7003136 = 8528180 := by decide +kernel
private theorem hTR_o8 : triRankFastB 148 201 67 66 31 = 8528180 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 295 0 0 = (1044001, 12539119) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 255 1044001 12539119 = (6648207, 109035885) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 215 6648207 109035885 = (12624262, 356418228) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 175 12624262 356418228 = (16740842, 685788548) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 135 16740842 685788548 = (18964772, 949803972) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 95 18964772 949803972 = (19509192, 1033750929) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 55 19509192 1033750929 = (19511996, 1034282502) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 40 15 19511996 1034282502 = (19511996, 1034282502) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 201 67 66 31 268 8 34 cML_o8 rIL_o8 1183 15 0 19511996 1034282502 = (19511996, 1034282502) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 201 67 66 31 268 8 = (19511996, 1034282502) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 67 + 268 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1101 1200 1 ⟨148, 201, 67, 66, 31, 8, 18616⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win0.o9: S=125, D=170, w=55, t=55, u=25, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o9 : cFastB 55 55 25 225 55 55 = 806 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o9 : buildCMid 55 55 25 225 (nmin (170 + 1) 55) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 806 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 170 55 55 25 = (115661, 11366615, 4096885) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 125 55 55 25 80 91 0 = 748110 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 125 55 55 25 80 11 748110 = 4163669 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 125 55 55 25 11 0 4163669 = 4197274 := by decide +kernel
private theorem hTR_o9 : triRankFastB 125 170 55 55 25 = 4197274 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 170 55 55 25 225 1 28 cML_o9 rIL_o9 806 40 240 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 170 55 55 25 225 1 28 cML_o9 rIL_o9 806 40 200 901201 4520976 = (4781727, 50198936) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 170 55 55 25 225 1 28 cML_o9 rIL_o9 806 40 160 4781727 50198936 = (8123528, 178939512) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 170 55 55 25 225 1 28 cML_o9 rIL_o9 806 40 120 8123528 178939512 = (10188928, 338076532) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 170 55 55 25 225 1 28 cML_o9 rIL_o9 806 40 80 10188928 338076532 = (10990983, 429386307) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 170 55 55 25 225 1 28 cML_o9 rIL_o9 806 40 40 10990983 429386307 = (11042056, 436804554) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 170 55 55 25 225 1 28 cML_o9 rIL_o9 806 40 0 11042056 436804554 = (11042056, 436804554) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 170 55 55 25 225 1 = (11042056, 436804554) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win0.lo win0.hi 1 (win0.ones 9) = true := by
  change rowCheck 1101 1200 1 ⟨125, 170, 55, 55, 25, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win0.h0: S=70, D=95, w=30, t=30, u=14, g=1, A=89
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 125 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 125 (nmin (95 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 95 30 30 14 = (20655, 1130585, 398170) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 70 30 30 14 80 16 0 = 377314 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 70 30 30 14 16 0 377314 = 425199 := by decide +kernel
private theorem hTR_h0 : triRankFastB 70 95 30 30 14 = 425199 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 115 0 0 = (398441, 2282344) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 75 398441 2282344 = (933140, 16235746) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 35 933140 16235746 = (1075811, 24785911) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 35 0 1075811 24785911 = (1075886, 24792771) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 95 30 30 14 125 1 = (1075886, 24792771) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1101 1200 2 ⟨70, 95, 30, 30, 14, 1, 89⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win0.h1: S=139, D=189, w=60, t=60, u=28, g=20, A=167
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930]
private theorem hMF_h1 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 957 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 139 60 60 28 80 110 0 = 783291 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 139 60 60 28 80 30 783291 = 5615039 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 139 60 60 28 30 0 5615039 = 6196489 := by decide +kernel
private theorem hTR_h1 : triRankFastB 139 189 60 60 28 = 6196489 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 40 269 0 0 = (901201, 21643795) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 40 229 901201 21643795 = (5119344, 157479587) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 40 189 5119344 157479587 = (8702444, 391734367) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 40 149 8702444 391734367 = (10754344, 606397147) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 40 109 10754344 606397147 = (11332269, 687858433) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 40 69 11332269 687858433 = (11335185, 688375704) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 40 29 11335185 688375704 = (11335185, 688375704) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 189 60 60 28 249 20 30 cML_h1 rIL_h1 957 29 0 11335185 688375704 = (11335185, 688375704) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 189 60 60 28 249 20 = (11335185, 688375704) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1101 1200 2 ⟨139, 189, 60, 60, 28, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
