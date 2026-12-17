import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=51062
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1801 2000 1 ⟨105, 143, 44, 44, 21, 0, 51062⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=112, D=152, w=48, t=48, u=22, g=1, A=47695
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 48 22 200 48 48 = 621 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 22 200 (nmin (152 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 621 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 152 48 48 22 = (80109, 7017093, 2477721) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 112 48 48 22 80 73 0 = 645484 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 112 48 48 22 73 0 645484 = 2625598 := by decide +kernel
private theorem hTR_o1 : triRankFastB 112 152 48 48 22 = 2625598 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 152 48 48 22 200 1 24 cML_o1 rIL_o1 621 40 208 0 0 = (794101, 3988374) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 152 48 48 22 200 1 24 cML_o1 rIL_o1 621 40 168 794101 3988374 = (3557373, 42747284) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 152 48 48 22 200 1 24 cML_o1 rIL_o1 621 40 128 3557373 42747284 = (5580038, 135328995) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 152 48 48 22 200 1 24 cML_o1 rIL_o1 621 40 88 5580038 135328995 = (6610262, 221835828) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 152 48 48 22 200 1 24 cML_o1 rIL_o1 621 40 48 6610262 221835828 = (6794714, 243384173) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 152 48 48 22 200 1 24 cML_o1 rIL_o1 621 40 8 6794714 243384173 = (6794714, 243384173) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 152 48 48 22 200 1 24 cML_o1 rIL_o1 621 8 0 6794714 243384173 = (6794714, 243384173) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 152 48 48 22 200 1 = (6794714, 243384173) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1801 2000 1 ⟨112, 152, 48, 48, 22, 1, 47695⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=120, D=163, w=52, t=52, u=23, g=2, A=23847
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 52 23 215 52 52 = 720 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 52 23 215 (nmin (163 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 720 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 163 52 52 23 = (99360, 9345300, 3320160) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 120 52 52 23 80 84 0 = 696366 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 120 52 52 23 80 4 696366 = 3474786 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 120 52 52 23 4 0 3474786 = 3477141 := by decide +kernel
private theorem hTR_o2 : triRankFastB 120 163 52 52 23 = 3477141 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 227 0 0 = (853601, 5137865) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 187 853601 5137865 = (4209746, 52309950) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 147 4209746 52309950 = (6867813, 169695377) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 107 6867813 169695377 = (8377053, 294636017) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 67 8377053 294636017 = (8805068, 345148073) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 27 8805068 345148073 = (8809323, 345787865) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 27 0 8809323 345787865 = (8809323, 345787865) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 163 52 52 23 215 2 = (8809323, 345787865) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1801 2000 1 ⟨120, 163, 52, 52, 23, 2, 23847⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=135, D=184, w=58, t=58, u=27, g=3, A=1657
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 896 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 135 58 58 27 80 105 0 = 741509 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 135 58 58 27 80 25 741509 = 5141724 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 135 58 58 27 25 0 5141724 = 5483949 := by decide +kernel
private theorem hTR_o3 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 40 260 0 0 = (972601, 6821246) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 40 220 972601 6821246 = (5482004, 67725230) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 40 180 5482004 67725230 = (9588702, 233050737) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 40 140 9588702 233050737 = (12277142, 445424257) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 40 100 12277142 445424257 = (13537747, 592693800) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 40 60 13537747 592693800 = (13714683, 619149834) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 40 20 13714683 619149834 = (13714683, 619149834) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 184 58 58 27 242 3 29 cML_o3 rIL_o3 896 20 0 13714683 619149834 = (13714683, 619149834) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 184 58 58 27 242 3 = (13714683, 619149834) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1801 2000 1 ⟨135, 184, 58, 58, 27, 3, 1657⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=144, D=196, w=62, t=62, u=29, g=4, A=1514
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994]
private theorem hMF_o4 : cFastB 62 62 29 258 62 62 = 1020 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 62 62 29 258 (nmin (196 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1020 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 196 62 62 29 = (169320, 19130525, 6783300) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 144 62 62 29 80 117 0 = 795399 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 144 62 62 29 80 37 795399 = 6032489 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 144 62 62 29 37 0 6032489 = 7091469 := by decide +kernel
private theorem hTR_o4 : triRankFastB 144 196 62 62 29 = 7091469 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 280 0 0 = (1038051, 8315676) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 240 1038051 8315676 = (6252714, 80094269) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 200 6252714 80094269 = (11414579, 278958002) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 160 11414579 278958002 = (14974899, 553233682) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 120 14974899 553233682 = (16903470, 776177830) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 80 16903470 776177830 = (17382320, 848304133) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 40 17382320 848304133 = (17384794, 848761921) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 196 62 62 29 258 4 31 cML_o4 rIL_o4 1020 40 0 17384794 848761921 = (17384794, 848761921) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 196 62 62 29 258 4 = (17384794, 848761921) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1801 2000 1 ⟨144, 196, 62, 62, 29, 4, 1514⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=151, D=205, w=65, t=65, u=31, g=5, A=1679
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111]
private theorem hMF_o5 : cFastB 65 65 31 270 65 65 = 1120 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 65 65 31 270 (nmin (205 + 1) 65) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1120 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 205 65 65 31 = (194320, 22970640, 8171024) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 151 65 65 31 80 126 0 = 845818 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 151 65 65 31 80 46 845818 = 6621914 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 151 65 65 31 46 0 6621914 = 8557659 := by decide +kernel
private theorem hTR_o5 : triRankFastB 151 205 65 65 31 = 8557659 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 295 0 0 = (1085651, 9780839) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 255 1085651 9780839 = (6819887, 91721328) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 215 6819887 91721328 = (12866520, 319706680) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 175 12866520 319706680 = (17166320, 646478280) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 135 17166320 646478280 = (19674120, 934641880) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 95 19674120 934641880 = (20491015, 1058155717) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 55 20491015 1058155717 = (20518420, 1063195955) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 40 15 20518420 1063195955 = (20518420, 1063195955) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 205 65 65 31 270 5 33 cML_o5 rIL_o5 1120 15 0 20518420 1063195955 = (20518420, 1063195955) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 205 65 65 31 270 5 = (20518420, 1063195955) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 65 + 270 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1801 2000 1 ⟨151, 205, 65, 65, 31, 5, 1679⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=164, D=224, w=66, t=66, u=29, g=6, A=22086
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127]
private theorem hMF_o6 : cFastB 66 66 29 290 66 66 = 1140 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_o6 : buildCMid 66 66 29 290 (nmin (224 + 1) 66) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1140 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 224 66 66 29 = (218880, 28014835, 9311270) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 164 66 66 29 80 145 0 = 689490 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 164 66 66 29 80 65 689490 = 6191227 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 164 66 66 29 65 0 6191227 = 10516011 := by decide +kernel
private theorem hTR_o6 : triRankFastB 164 224 66 66 29 = 10516011 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 316 0 0 = (1192751, 11934592) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 276 1192751 11934592 = (7599419, 109878416) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 236 7599419 109878416 = (14542765, 380912191) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 196 14542765 380912191 = (19705205, 781279951) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 156 19705205 781279951 = (23043645, 1171474911) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 116 23043645 1171474911 = (24570346, 1407737087) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 76 24570346 1407737087 = (24775995, 1446426602) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 40 36 24775995 1446426602 = (24775995, 1446426602) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 224 66 66 29 290 6 33 cML_o6 rIL_o6 1140 36 0 24775995 1446426602 = (24775995, 1446426602) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 224 66 66 29 290 6 = (24775995, 1446426602) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 66 + 290 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1801 2000 1 ⟨164, 224, 66, 66, 29, 6, 22086⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=160, D=216, w=72, t=72, u=32, g=7, A=4072
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350, 1352]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322]
private theorem hMF_o7 : cFastB 72 72 32 288 72 72 = 1353 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1353 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 32 288 (nmin (216 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1353 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 216 72 72 32 = (244893, 30700472, 11339240) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 160 72 72 32 80 137 0 = 1053805 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 160 72 72 32 80 57 1053805 = 7948525 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 160 72 72 32 57 0 7948525 = 11411313 := by decide +kernel
private theorem hTR_o7 : triRankFastB 160 216 72 72 32 = 11411313 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 320 0 0 = (1139201, 12539742) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 280 1139201 12539742 = (7607314, 112638735) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 240 7607314 112638735 = (15453997, 390871754) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 200 15453997 390871754 = (21240062, 812021741) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 160 21240062 812021741 = (24861362, 1217635701) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 120 24861362 1217635701 = (26362932, 1442172675) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 80 26362932 1442172675 = (26513897, 1469787997) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 40 26513897 1469787997 = (26513897, 1469787997) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 0 26513897 1469787997 = (26513897, 1469787997) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 216 72 72 32 288 7 = (26513897, 1469787997) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 288 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1801 2000 1 ⟨160, 216, 72, 72, 32, 7, 4072⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=166, D=224, w=75, t=75, u=34, g=8, A=4663
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452]
private theorem hMF_o8 : cFastB 75 75 34 299 75 75 = 1470 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 75 34 299 (nmin (224 + 1) 75) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1470 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 224 75 75 34 = (275625, 35855015, 13316905) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 166 75 75 34 80 145 0 = 1115040 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 166 75 75 34 80 65 1115040 = 8455394 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 166 75 75 34 65 0 8455394 = 13319054 := by decide +kernel
private theorem hTR_o8 : triRankFastB 166 224 75 75 34 = 13319054 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 334 0 0 = (1180851, 14177616) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 294 1180851 14177616 = (8043106, 125386707) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 254 8043106 125386707 = (17006383, 435680908) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 214 17006383 435680908 = (23757724, 918358710) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 174 23757724 918358710 = (28157364, 1406057970) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 134 28157364 1406057970 = (30223360, 1713756123) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 94 30223360 1713756123 = (30554188, 1774420428) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 54 30554188 1774420428 = (30554188, 1774420428) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 40 14 30554188 1774420428 = (30554188, 1774420428) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 224 75 75 34 299 8 38 cML_o8 rIL_o8 1470 14 0 30554188 1774420428 = (30554188, 1774420428) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 224 75 75 34 299 8 = (30554188, 1774420428) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 299 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1801 2000 1 ⟨166, 224, 75, 75, 34, 8, 4663⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=137, D=186, w=60, t=60, u=29, g=1, A=515
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958]
private theorem hMF_o9 : cFastB 60 60 29 246 60 60 = 960 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 60 60 29 246 (nmin (186 + 1) 60) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 960 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 186 60 60 29 = (150720, 16200880, 5847565) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 137 60 60 29 80 107 0 = 816425 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 137 60 60 29 80 27 816425 = 5578025 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 137 60 60 29 27 0 5578025 = 6007370 := by decide +kernel
private theorem hTR_o9 : triRankFastB 137 186 60 60 29 = 6007370 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 40 266 0 0 = (996401, 4994400) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 40 226 996401 4994400 = (5835746, 56518001) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 40 186 5835746 56518001 = (10534075, 214717234) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 40 146 10534075 214717234 = (13740635, 444316714) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 40 106 13740635 444316714 = (15412994, 628088135) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 40 66 15412994 628088135 = (15776614, 680476672) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 40 26 15776614 680476672 = (15776940, 680535328) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 186 60 60 29 246 1 30 cML_o9 rIL_o9 960 26 0 15776940 680535328 = (15776940, 680535328) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 186 60 60 29 246 1 = (15776940, 680535328) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1801 2000 1 ⟨137, 186, 60, 60, 29, 1, 515⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=52, D=71, w=22, t=22, u=10, g=1, A=78
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_h0 : cFastB 22 22 10 93 22 22 = 143 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 22 22 10 93 (nmin (71 + 1) 22) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 143 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 71 22 22 10 = (8723, 355927, 122716) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 52 22 22 10 72 0 0 = 133349 := by decide +kernel
private theorem hTR_h0 : triRankFastB 52 71 22 22 10 = 133349 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 71 22 22 10 93 1 11 cML_h0 rIL_h0 143 40 75 0 0 = (196933, 1496150) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 71 22 22 10 93 1 11 cML_h0 rIL_h0 143 40 35 196933 1496150 = (331287, 5776871) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 71 22 22 10 93 1 11 cML_h0 rIL_h0 143 35 0 331287 5776871 = (333764, 5926512) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 71 22 22 10 93 1 = (333764, 5926512) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1801 2000 2 ⟨52, 71, 22, 22, 10, 1, 78⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=111, D=151, w=48, t=48, u=22, g=14, A=149
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615]
private theorem hMF_h1 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_h1 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 207 0 0 = (710801, 12814541) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 167 710801 12814541 = (3019074, 85305170) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 127 3019074 85305170 = (4440854, 183150350) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 87 4440854 183150350 = (4886314, 229931474) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 47 4886314 229931474 = (4890104, 230457121) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 7 4890104 230457121 = (4890104, 230457121) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 7 0 4890104 230457121 = (4890104, 230457121) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 151 48 48 22 199 14 = (4890104, 230457121) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1801 2000 2 ⟨111, 151, 48, 48, 22, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
