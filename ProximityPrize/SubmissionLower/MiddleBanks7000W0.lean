import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win0.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=35999
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 318, 338, 357, 375, 392, 408, 423, 437, 450, 462, 473, 483, 492, 500, 507, 513, 518, 522, 525, 527]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506]
private theorem hMF_o0 : cFastB 44 44 21 187 44 44 = 528 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 528 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 44 44 21 187 (nmin (143 + 1) 44) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 528 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 44 44 21 = (64416, 5291044, 1830906) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 44 44 21 80 64 0 = 570692 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 44 44 21 64 0 570692 = 1979972 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 44 44 21 = 1979972 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 191 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 151 746501 3005161 = (2994330, 34758810) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 111 2994330 34758810 = (4528480, 107369584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 71 4528480 107369584 = (5220120, 166090352) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 31 5220120 166090352 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 31 0 5291044 174314180 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 44 44 21 187 0 = (5291044, 174314180) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 44 + 187 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1251 1410 1 ⟨105, 143, 44, 44, 21, 0, 35999⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win0.o1: S=109, D=148, w=47, t=47, u=22, g=1, A=29518
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 47 47 22 195 47 47 = 598 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 47 22 195 (nmin (148 + 1) 47) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 598 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 148 47 47 22 = (75049, 6405477, 2275229) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 109 47 47 22 80 69 0 = 639436 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 109 47 47 22 69 0 639436 = 2390446 := by decide +kernel
private theorem hTR_o1 : triRankFastB 109 148 47 47 22 = 2390446 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 202 0 0 = (770301, 3870018) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 162 770301 3870018 = (3355249, 41124592) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 122 3355249 41124592 = (5192917, 127057124) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 82 5192917 127057124 = (6075347, 201770943) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 42 6075347 201770943 = (6197764, 216046795) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 2 6197764 216046795 = (6197764, 216046795) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 2 0 6197764 216046795 = (6197764, 216046795) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 148 47 47 22 195 1 = (6197764, 216046795) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1251 1410 1 ⟨109, 148, 47, 47, 22, 1, 29518⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win0.o2: S=116, D=158, w=49, t=49, u=23, g=2, A=28376
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641]
private theorem hMF_o2 : cFastB 49 49 23 207 49 49 = 648 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 49 49 23 207 (nmin (158 + 1) 49) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 648 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 158 49 49 23 = (87156, 7917804, 2757904) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 116 49 49 23 80 79 0 = 630257 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 116 49 49 23 79 0 630257 = 2952594 := by decide +kernel
private theorem hTR_o2 : triRankFastB 116 158 49 49 23 = 2952594 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 158 49 49 23 207 2 25 cML_o2 rIL_o2 648 40 216 0 0 = (823851, 4960170) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 158 49 49 23 207 2 25 cML_o2 rIL_o2 648 40 176 823851 4960170 = (3796034, 49846925) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 158 49 49 23 207 2 25 cML_o2 rIL_o2 648 40 136 3796034 49846925 = (6014048, 154607554) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 158 49 49 23 207 2 25 cML_o2 rIL_o2 648 40 96 6014048 154607554 = (7196104, 255886138) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 158 49 49 23 207 2 25 cML_o2 rIL_o2 648 40 56 7196104 255886138 = (7452174, 286474440) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 158 49 49 23 207 2 25 cML_o2 rIL_o2 648 40 16 7452174 286474440 = (7452220, 286481567) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 158 49 49 23 207 2 25 cML_o2 rIL_o2 648 16 0 7452220 286481567 = (7452220, 286481567) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 158 49 49 23 207 2 = (7452220, 286481567) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 49 + 207 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1251 1410 1 ⟨116, 158, 49, 49, 23, 2, 28376⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win0.o3: S=120, D=163, w=52, t=52, u=24, g=3, A=10016
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711]
private theorem hMF_o3 : cFastB 52 52 24 215 52 52 = 725 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 52 52 24 215 (nmin (163 + 1) 52) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 725 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 163 52 52 24 = (100050, 9410500, 3354650) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 120 52 52 24 80 84 0 = 701216 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 120 52 52 24 80 4 701216 = 3498636 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 120 52 52 24 4 0 3498636 = 3500991 := by decide +kernel
private theorem hTR_o3 : triRankFastB 120 163 52 52 24 = 3500991 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 163 52 52 24 215 3 26 cML_o3 rIL_o3 725 40 227 0 0 = (847651, 5949977) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 163 52 52 24 215 3 26 cML_o3 rIL_o3 725 40 187 847651 5949977 = (4185524, 57246848) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 163 52 52 24 215 3 26 cML_o3 rIL_o3 725 40 147 4185524 57246848 = (6796770, 178360458) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 163 52 52 24 215 3 26 cML_o3 rIL_o3 725 40 107 6796770 178360458 = (8250030, 301877518) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 163 52 52 24 215 3 26 cML_o3 rIL_o3 725 40 67 8250030 301877518 = (8629475, 347352484) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 163 52 52 24 215 3 26 cML_o3 rIL_o3 725 40 27 8629475 347352484 = (8631333, 347636734) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 163 52 52 24 215 3 26 cML_o3 rIL_o3 725 27 0 8631333 347636734 = (8631333, 347636734) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 163 52 52 24 215 3 = (8631333, 347636734) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1251 1410 1 ⟨120, 163, 52, 52, 24, 3, 10016⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win0.o4: S=136, D=185, w=58, t=58, u=28, g=4, A=907
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870]
private theorem hMF_o4 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o4 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 899 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 136 58 58 28 80 106 0 = 744126 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 136 58 58 28 80 26 744126 = 5214267 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 136 58 58 28 26 0 5214267 = 5598378 := by decide +kernel
private theorem hTR_o4 : triRankFastB 136 185 58 58 28 = 5598378 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 40 261 0 0 = (972601, 7793847) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 40 221 972601 7793847 = (5485001, 74129943) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 40 181 5485001 74129943 = (9564374, 247028421) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 40 141 9564374 247028421 = (12216474, 462567261) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 40 101 12216474 462567261 = (13436499, 607805208) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 40 61 13436499 607805208 = (13593731, 631642951) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 40 21 13593731 631642951 = (13593731, 631642951) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 185 58 58 28 243 4 29 cML_o4 rIL_o4 899 21 0 13593731 631642951 = (13593731, 631642951) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 185 58 58 28 243 4 = (13593731, 631642951) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 58 + 243 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1251 1410 1 ⟨136, 185, 58, 58, 28, 4, 907⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win0.o5: S=140, D=191, w=60, t=60, u=28, g=5, A=1000
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947]
private theorem hMF_o5 : cFastB 60 60 28 251 60 60 = 957 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 60 60 28 251 (nmin (191 + 1) 60) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 957 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 191 60 60 28 = (155034, 17054378, 6010018) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 140 60 60 28 80 112 0 = 753621 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 140 60 60 28 80 32 753621 = 5604294 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 140 60 60 28 32 0 5604294 = 6301831 := by decide +kernel
private theorem hTR_o5 : triRankFastB 140 191 60 60 28 = 6301831 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 40 271 0 0 = (1002351, 9033393) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 40 231 1002351 9033393 = (5838096, 83496333) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 40 191 5838096 83496333 = (10370425, 276225585) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 40 151 10370425 276225585 = (13385685, 521738925) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 40 111 13385685 521738925 = (14871936, 699481976) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 40 71 14871936 699481976 = (15123724, 738032544) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 40 31 15123724 738032544 = (15123724, 738032544) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 191 60 60 28 251 5 30 cML_o5 rIL_o5 957 31 0 15123724 738032544 = (15123724, 738032544) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 191 60 60 28 251 5 = (15123724, 738032544) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 60 + 251 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1251 1410 1 ⟨140, 191, 60, 60, 28, 5, 1000⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win0.o6: S=140, D=189, w=63, t=63, u=28, g=6, A=2116
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026]
private theorem hMF_o6 : cFastB 63 63 28 252 63 63 = 1044 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 63 63 28 252 (nmin (189 + 1) 63) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1044 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 189 63 63 28 = (165474, 18150636, 6699812) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 140 63 63 28 80 110 0 = 923899 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 140 63 63 28 80 30 923899 = 6166215 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 140 63 63 28 30 0 6166215 = 6752624 := by decide +kernel
private theorem hTR_o6 : triRankFastB 140 189 63 63 28 = 6752624 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 40 275 0 0 = (984501, 9857727) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 40 235 984501 9857727 = (5938527, 88613617) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 40 195 5938527 88613617 = (10776817, 290006411) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 40 155 10776817 290006411 = (13967057, 546165051) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 40 115 13967057 546165051 = (15491622, 726630873) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 40 75 15491622 726630873 = (15725136, 762098081) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 40 35 15725136 762098081 = (15725136, 762098081) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 189 63 63 28 252 6 32 cML_o6 rIL_o6 1044 35 0 15725136 762098081 = (15725136, 762098081) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 189 63 63 28 252 6 = (15725136, 762098081) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 63 + 252 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1251 1410 1 ⟨140, 189, 63, 63, 28, 6, 2116⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win0.o7: S=144, D=194, w=66, t=66, u=29, g=7, A=6691
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106]
private theorem hMF_o7 : cFastB 66 66 29 260 66 66 = 1140 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 66 66 29 260 (nmin (194 + 1) 66) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1140 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 194 66 66 29 = (184680, 20849935, 7821620) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 144 66 66 29 80 115 0 = 1012659 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 144 66 66 29 80 35 1012659 = 6827715 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 144 66 66 29 35 0 6827715 = 7744575 := by decide +kernel
private theorem hTR_o7 : triRankFastB 144 194 66 66 29 = 7744575 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 286 0 0 = (1008301, 11103384) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 246 1008301 11103384 = (6308098, 98014053) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 206 6308098 98014053 = (11799496, 321420881) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 166 11799496 321420881 = (15500816, 614455841) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 126 15500816 614455841 = (17379886, 835392148) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 86 17379886 835392148 = (17746246, 891125965) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 46 17746246 891125965 = (17746280, 891132460) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 40 6 17746280 891132460 = (17746280, 891132460) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 194 66 66 29 260 7 33 cML_o7 rIL_o7 1140 6 0 17746280 891132460 = (17746280, 891132460) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 194 66 66 29 260 7 = (17746280, 891132460) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 66 + 260 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1251 1410 1 ⟨144, 194, 66, 66, 29, 7, 6691⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win0.o8: S=149, D=203, w=63, t=62, u=26, g=8, A=46514
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014]
private theorem hMF_o8 : cFastB 63 62 26 266 62 63 = 1025 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1025 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 63 62 26 266 (nmin (203 + 1) 62) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1025 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 203 63 62 26 = (176844, 20639928, 7116219) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 149 63 62 26 80 124 0 = 750041 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 149 63 62 26 80 44 750041 = 6022589 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 149 63 62 26 44 0 6022589 = 7682258 := by decide +kernel
private theorem hTR_o8 : triRankFastB 149 203 63 62 26 = 7682258 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 289 0 0 = (1055901, 12681597) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 249 1055901 12681597 = (6343846, 109516564) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 209 6343846 109516564 = (11503550, 345708487) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 169 11503550 345708487 = (15034690, 645654907) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 129 15034690 645654907 = (16925869, 879547785) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 89 16925869 879547785 = (17359444, 948426227) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 49 17359444 948426227 = (17360265, 948586313) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 40 9 17360265 948586313 = (17360265, 948586313) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 203 63 62 26 266 8 32 cML_o8 rIL_o8 1025 9 0 17360265 948586313 = (17360265, 948586313) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 203 63 62 26 266 8 = (17360265, 948586313) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 63 + 266 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1251 1410 1 ⟨149, 203, 63, 62, 26, 8, 46514⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win0.o9: S=118, D=160, w=51, t=51, u=24, g=1, A=783
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o9 : cFastB 51 51 24 211 51 51 = 700 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o9 : buildCMid 51 51 24 211 (nmin (160 + 1) 51) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 700 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 160 51 51 24 = (94850, 8756300, 3122500) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 118 51 51 24 80 81 0 = 695611 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 118 51 51 24 80 1 695611 = 3272273 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 118 51 51 24 1 0 3272273 = 3272391 := by decide +kernel
private theorem hTR_o9 : triRankFastB 118 160 51 51 24 = 3272391 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 160 51 51 24 211 1 26 cML_o9 rIL_o9 700 40 222 0 0 = (841701, 4225086) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 160 51 51 24 211 1 26 cML_o9 rIL_o9 700 40 182 841701 4225086 = (4091311, 46121214) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 160 51 51 24 211 1 26 cML_o9 rIL_o9 700 40 142 4091311 46121214 = (6649775, 154948122) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 160 51 51 24 211 1 26 cML_o9 rIL_o9 700 40 102 6649775 154948122 = (8091775, 271854122) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 160 51 51 24 211 1 26 cML_o9 rIL_o9 700 40 62 8091775 271854122 = (8489115, 317967947) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 160 51 51 24 211 1 26 cML_o9 rIL_o9 700 40 22 8489115 317967947 = (8492200, 318425916) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 160 51 51 24 211 1 26 cML_o9 rIL_o9 700 22 0 8492200 318425916 = (8492200, 318425916) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 160 51 51 24 211 1 = (8492200, 318425916) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win0.lo win0.hi 1 (win0.ones 9) = true := by
  change rowCheck 1251 1410 1 ⟨118, 160, 51, 51, 24, 1, 783⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win0.h0: S=62, D=84, w=26, t=26, u=12, g=1, A=88
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_h0 : cFastB 26 26 12 110 26 26 = 195 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 26 26 12 110 (nmin (84 + 1) 26) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 195 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 26 26 12 = (14040, 677755, 234182) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 26 26 12 80 5 0 = 255819 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 26 26 12 5 0 255819 = 257884 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 26 26 12 = 257884 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 96 0 0 = (297844, 1932407) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 56 297844 1932407 = (602010, 10911337) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 16 602010 10911337 = (641228, 13272526) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 16 0 641228 13272526 = (641228, 13272526) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 26 26 12 110 1 = (641228, 13272526) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 26 + 110 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1251 1410 2 ⟨62, 84, 26, 26, 12, 1, 88⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win0.h1: S=117, D=159, w=51, t=51, u=23, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677]
private theorem hMF_h1 : cFastB 51 51 23 210 51 51 = 696 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 51 51 23 210 (nmin (159 + 1) 51) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 696 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 159 51 51 23 = (93612, 8594672, 3072224) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 117 51 51 23 80 80 0 = 691589 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 117 51 51 23 80 0 691589 = 3189501 := by decide +kernel
private theorem hTR_h1 : triRankFastB 117 159 51 51 23 = 3189501 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 159 51 51 23 210 18 26 cML_h1 rIL_h1 696 40 221 0 0 = (734601, 16180701) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 159 51 51 23 210 18 26 cML_h1 rIL_h1 696 40 181 734601 16180701 = (3369332, 106273404) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 159 51 51 23 210 18 26 cML_h1 rIL_h1 696 40 141 3369332 106273404 = (5090412, 228459924) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 159 51 51 23 210 18 26 cML_h1 rIL_h1 696 40 101 5090412 228459924 = (5706037, 295010250) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 159 51 51 23 210 18 26 cML_h1 rIL_h1 696 40 61 5706037 295010250 = (5719722, 296946148) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 159 51 51 23 210 18 26 cML_h1 rIL_h1 696 40 21 5719722 296946148 = (5719722, 296946148) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 159 51 51 23 210 18 26 cML_h1 rIL_h1 696 21 0 5719722 296946148 = (5719722, 296946148) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 159 51 51 23 210 18 = (5719722, 296946148) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 51 + 210 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1251 1410 2 ⟨117, 159, 51, 51, 23, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
