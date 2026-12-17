import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=443442
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441]
private theorem hMF_o0 : cFastB 41 40 18 172 40 41 = 455 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 41 40 18 172 (nmin (131 + 1) 40) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 455 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 131 41 40 18 = (50753, 3825842, 1333527) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 96 41 40 18 80 52 0 = 537561 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 96 41 40 18 52 0 537561 = 1420207 := by decide +kernel
private theorem hTR_o0 : triRankFastB 96 131 41 40 18 = 1420207 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 173 0 0 = (674763, 2721453) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 133 674763 2721453 = (2401884, 30139784) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 93 2401884 30139784 = (3465744, 83976584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 53 3465744 83976584 = (3818404, 114442940) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 13 3818404 114442940 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 13 0 3825082 115223018 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 131 41 40 18 172 0 = (3825082, 115223018) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 41 + 172 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 2401 2750 1 ⟨96, 131, 41, 40, 18, 0, 443442⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=107, D=145, w=46, t=45, u=20, g=1, A=60976
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 45 20 191 45 46 = 566 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 45 20 191 (nmin (145 + 1) 45) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 566 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 145 46 45 20 = (69641, 5821100, 2052245) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 107 46 45 20 80 66 0 = 622437 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 107 46 45 20 66 0 622437 = 2185025 := by decide +kernel
private theorem hTR_o1 : triRankFastB 107 145 46 45 20 = 2185025 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 197 0 0 = (752451, 3781251) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 157 752451 3781251 = (3146797, 39722931) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 117 3146797 39722931 = (4798676, 119142519) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 77 4798676 119142519 = (5547432, 183313577) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 37 5547432 183313577 = (5627365, 192668769) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 37 0 5627365 192668769 = (5627365, 192668769) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 145 46 45 20 191 1 = (5627365, 192668769) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 191 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 2401 2750 1 ⟨107, 145, 46, 45, 20, 1, 60976⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=119, D=162, w=51, t=50, u=23, g=2, A=4359
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 51 50 23 213 50 51 = 695 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 695 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 51 50 23 213 (nmin (162 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 695 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 162 51 50 23 = (95588, 8918912, 3136868) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 119 51 50 23 80 83 0 = 664330 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 119 51 50 23 80 3 664330 = 3314820 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 119 51 50 23 3 0 3314820 = 3315995 := by decide +kernel
private theorem hTR_o2 : triRankFastB 119 162 51 50 23 = 3315995 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 162 51 50 23 213 2 26 cML_o2 rIL_o2 695 40 224 0 0 = (847651, 5102326) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 162 51 50 23 213 2 26 cML_o2 rIL_o2 695 40 184 847651 5102326 = (4091336, 51777874) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 162 51 50 23 213 2 26 cML_o2 rIL_o2 695 40 144 4091336 51777874 = (6613285, 165842601) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 162 51 50 23 213 2 26 cML_o2 rIL_o2 695 40 104 6613285 165842601 = (8025225, 284223701) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 162 51 50 23 213 2 26 cML_o2 rIL_o2 695 40 64 8025225 284223701 = (8402914, 329068131) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 162 51 50 23 213 2 26 cML_o2 rIL_o2 695 40 24 8402914 329068131 = (8405124, 329402918) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 162 51 50 23 213 2 26 cML_o2 rIL_o2 695 24 0 8405124 329402918 = (8405124, 329402918) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 162 51 50 23 213 2 = (8405124, 329402918) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 2401 2750 1 ⟨119, 162, 51, 50, 23, 2, 4359⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=131, D=178, w=56, t=55, u=24, g=3, A=4103
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_o3 : cFastB 56 55 24 234 55 56 = 824 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 824 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 56 55 24 234 (nmin (178 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 824 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 178 56 55 24 = (124452, 12757984, 4465812) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 131 56 55 24 80 99 0 = 716986 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 131 56 55 24 80 19 716986 = 4606153 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 131 56 55 24 19 0 4606153 = 4762428 := by decide +kernel
private theorem hTR_o3 : triRankFastB 131 178 56 55 24 = 4762428 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 40 250 0 0 = (936901, 6572312) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 40 210 936901 6572312 = (5026317, 64644495) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 40 170 5026317 64644495 = (8558558, 215126039) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 40 130 8558558 215126039 = (10780518, 396122159) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 40 90 10780518 396122159 = (11699637, 505210412) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 40 50 11699637 505210412 = (11775349, 516605203) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 40 10 11775349 516605203 = (11775349, 516605203) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 178 56 55 24 234 3 28 cML_o3 rIL_o3 824 10 0 11775349 516605203 = (11775349, 516605203) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 178 56 55 24 234 3 = (11775349, 516605203) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 2401 2750 1 ⟨131, 178, 56, 55, 24, 3, 4103⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=139, D=189, w=60, t=59, u=26, g=4, A=4624
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931]
private theorem hMF_o4 : cFastB 60 59 26 249 59 60 = 944 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 944 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 60 59 26 249 (nmin (189 + 1) 59) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 944 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 189 60 59 26 = (151070, 16463355, 5815920) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 139 60 59 26 80 110 0 = 771969 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 139 60 59 26 80 30 771969 = 5535235 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 139 60 59 26 30 0 5535235 = 6115690 := by decide +kernel
private theorem hTR_o4 : triRankFastB 139 189 60 59 26 = 6115690 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 40 269 0 0 = (996401, 7983603) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 40 229 996401 7983603 = (5760298, 76287740) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 40 189 5760298 76287740 = (10224409, 258167062) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 40 149 10224409 258167062 = (13196329, 494394062) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 40 109 13196329 494394062 = (14660518, 666621209) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 40 69 14660518 666621209 = (14910140, 704349081) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 40 29 14910140 704349081 = (14910140, 704349081) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 189 60 59 26 249 4 30 cML_o4 rIL_o4 944 29 0 14910140 704349081 = (14910140, 704349081) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 189 60 59 26 249 4 = (14910140, 704349081) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 2401 2750 1 ⟨139, 189, 60, 59, 26, 4, 4624⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=147, D=200, w=63, t=62, u=27, g=5, A=9664
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_o5 : cFastB 63 62 27 263 62 63 = 1035 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1035 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 63 62 27 263 (nmin (200 + 1) 62) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1035 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 200 63 62 27 = (175464, 20214933, 7088340) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 147 63 62 27 80 121 0 = 787240 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 147 63 62 27 80 41 787240 = 6121859 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 147 63 62 27 41 0 6121859 = 7513551 := by decide +kernel
private theorem hTR_o5 : triRankFastB 147 200 63 62 27 = 7513551 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 286 0 0 = (1055901, 9513894) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 246 1055901 9513894 = (6394298, 88705486) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 206 6394298 88705486 = (11720533, 301608522) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 166 11720533 301608522 = (15418913, 592338822) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 126 15418913 592338822 = (17461332, 831962582) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 86 17461332 831962582 = (18002692, 914682113) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 46 18002692 914682113 = (18007532, 915586210) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 40 6 18007532 915586210 = (18007532, 915586210) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 200 63 62 27 263 5 32 cML_o5 rIL_o5 1035 6 0 18007532 915586210 = (18007532, 915586210) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 200 63 62 27 263 5 = (18007532, 915586210) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 2401 2750 1 ⟨147, 200, 63, 62, 27, 5, 9664⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=157, D=213, w=68, t=67, u=29, g=6, A=6294
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 794, 822, 849, 875, 900, 924, 947, 969, 990, 1010, 1029, 1047, 1064, 1080, 1095, 1109, 1122, 1134, 1145, 1155, 1164, 1172, 1179, 1185, 1190, 1194, 1197]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197]
private theorem hMF_o6 : cFastB 68 67 29 281 67 68 = 1199 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1199 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 68 67 29 281 (nmin (213 + 1) 67) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1199 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 213 68 67 29 = (215854, 26530587, 9407172) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 157 68 67 29 80 134 0 = 877345 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 157 68 67 29 80 54 877345 = 6977676 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 157 68 67 29 54 0 6977676 = 9882436 := by decide +kernel
private theorem hTR_o6 : triRankFastB 157 213 68 67 29 = 9882436 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 309 0 0 = (1127301, 11281863) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 269 1127301 11281863 = (7261437, 103403902) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 229 7261437 103403902 = (14071974, 357727470) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 189 14071974 357727470 = (19025834, 731165570) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 149 19025834 731165570 = (22061294, 1078810070) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 109 22061294 1078810070 = (23231999, 1256404384) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 69 23231999 1256404384 = (23316785, 1272054729) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 40 29 23316785 1272054729 = (23316785, 1272054729) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 213 68 67 29 281 6 34 cML_o6 rIL_o6 1199 29 0 23316785 1272054729 = (23316785, 1272054729) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 213 68 67 29 281 6 = (23316785, 1272054729) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 68 + 281 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 2401 2750 1 ⟨157, 213, 68, 67, 29, 6, 6294⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=165, D=224, w=71, t=70, u=31, g=7, A=6741
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 847, 877, 906, 934, 961, 987, 1012, 1036, 1059, 1081, 1102, 1122, 1141, 1159, 1176, 1192, 1207, 1221, 1234, 1246, 1257, 1267, 1276, 1284, 1291, 1297, 1302, 1306, 1309]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285]
private theorem hMF_o7 : cFastB 71 70 31 295 70 71 = 1311 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1311 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 71 70 31 295 (nmin (224 + 1) 70) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1311 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 224 71 70 31 = (248470, 32088485, 11339450) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 165 71 70 31 80 145 0 = 897682 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 165 71 70 31 80 65 897682 = 7341326 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 165 71 70 31 65 0 7341326 = 11955256 := by decide +kernel
private theorem hTR_o7 : triRankFastB 165 224 71 70 31 = 11955256 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 326 0 0 = (1186801, 13062054) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 286 1186801 13062054 = (7893282, 117734315) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 246 7893282 117734315 = (15892446, 409129906) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 206 15892446 409129906 = (21880944, 853014286) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 166 21880944 853014286 = (25771844, 1294522466) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 126 25771844 1294522466 = (27580254, 1568449932) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 86 27580254 1568449932 = (27850176, 1618512518) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 46 27850176 1618512518 = (27850176, 1618512518) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 40 6 27850176 1618512518 = (27850176, 1618512518) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 224 71 70 31 295 7 36 cML_o7 rIL_o7 1311 6 0 27850176 1618512518 = (27850176, 1618512518) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 224 71 70 31 295 7 = (27850176, 1618512518) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 71 + 295 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 2401 2750 1 ⟨165, 224, 71, 70, 31, 7, 6741⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=199, D=271, w=85, t=85, u=35, g=11, A=34997
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1206, 1241, 1275, 1308, 1340, 1371, 1401, 1430, 1458, 1485, 1511, 1536, 1560, 1583, 1605, 1626, 1646, 1665, 1683, 1700, 1716, 1731, 1745, 1758, 1770, 1781, 1791, 1800, 1808, 1815, 1821, 1826, 1830, 1833, 1835]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827]
private theorem hMF_o8 : cFastB 85 85 35 356 85 85 = 1836 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1836 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 85 85 35 356 (nmin (271 + 1) 85) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 1836 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 271 85 85 35 = (421362, 65750526, 22902570) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 199 85 85 35 80 192 0 = 982164 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 199 85 85 35 80 112 982164 = 8475893 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 199 85 85 35 80 32 8475893 = 23321517 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 199 85 85 35 32 0 23321517 = 24373205 := by decide +kernel
private theorem hTR_o8 : triRankFastB 199 271 85 85 35 = 24373205 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 401 0 0 = (1442651, 21640085) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 361 1442651 21640085 = (10092272, 186130218) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 321 10092272 186130218 = (24461013, 653278101) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 281 24461013 653278101 = (36319227, 1451661031) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 241 36319227 1451661031 = (45246387, 2406591151) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 201 45246387 2406591151 = (51235947, 3284010871) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 161 51235947 3284010871 = (54297697, 3850906007) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 121 54297697 3850906007 = (54981967, 4002505253) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 81 54981967 4002505253 = (54984693, 4003212709) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 41 54984693 4003212709 = (54984693, 4003212709) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 40 1 54984693 4003212709 = (54984693, 4003212709) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 271 85 85 35 356 11 42 cML_o8 rIL_o8 1836 1 0 54984693 4003212709 = (54984693, 4003212709) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 271 85 85 35 356 11 = (54984693, 4003212709) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 85 + 356 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 401 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 2401 2750 1 ⟨199, 271, 85, 85, 35, 11, 34997⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.h0: S=42, D=57, w=17, t=17, u=7, g=1, A=74
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 88 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_h0 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 40 51 0 0 = (100644, 942206) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 40 11 100644 942206 = (131336, 1938424) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 11 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 2401 2750 2 ⟨42, 57, 17, 17, 7, 1, 74⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=104, D=141, w=45, t=45, u=20, g=13, A=139
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539]
private theorem hMF_h1 : cFastB 45 45 20 186 45 45 = 546 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 20 186 (nmin (141 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 546 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 141 45 45 20 = (65247, 5308576, 1885765) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 104 45 45 20 80 62 0 = 618264 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 104 45 45 20 62 0 618264 = 1986180 := by decide +kernel
private theorem hTR_h1 : triRankFastB 104 141 45 45 20 = 1986180 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 141 45 45 20 186 13 23 cML_h1 rIL_h1 546 40 191 0 0 = (657251, 11194839) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 141 45 45 20 186 13 23 cML_h1 rIL_h1 546 40 151 657251 11194839 = (2517215, 70956618) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 141 45 45 20 186 13 23 cML_h1 rIL_h1 546 40 111 2517215 70956618 = (3543695, 142896878) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 141 45 45 20 186 13 23 cML_h1 rIL_h1 546 40 71 3543695 142896878 = (3757244, 165110360) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 141 45 45 20 186 13 23 cML_h1 rIL_h1 546 40 31 3757244 165110360 = (3757244, 165110360) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 141 45 45 20 186 13 23 cML_h1 rIL_h1 546 31 0 3757244 165110360 = (3757244, 165110360) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 141 45 45 20 186 13 = (3757244, 165110360) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 186 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 2401 2750 2 ⟨104, 141, 45, 45, 20, 13, 139⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
