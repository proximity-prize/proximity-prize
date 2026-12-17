import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=45956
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1581 1800 1 ⟨105, 143, 44, 44, 21, 0, 45956⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=111, D=151, w=48, t=48, u=22, g=1, A=11703
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 621 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o1 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 207 0 0 = (788151, 3958785) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 167 788151 3958785 = (3527404, 42373658) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 127 3527404 42373658 = (5525229, 133773674) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 87 5525229 133773674 = (6530744, 218120122) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 47 6530744 218120122 = (6702047, 238085579) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 7 6702047 238085579 = (6702047, 238085579) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 7 0 6702047 238085579 = (6702047, 238085579) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 151 48 48 22 199 1 = (6702047, 238085579) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1581 1800 1 ⟨111, 151, 48, 48, 22, 1, 11703⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=120, D=163, w=52, t=52, u=23, g=2, A=5851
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
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1581 1800 1 ⟨120, 163, 52, 52, 23, 2, 5851⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=134, D=182, w=58, t=58, u=27, g=3, A=1189
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 896 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 58 58 27 = (137984, 14489888, 5166756) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 58 58 27 80 103 0 = 770563 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 58 58 27 80 23 770563 = 5118651 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 58 58 27 23 0 5118651 = 5388901 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 58 58 27 = 5388901 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 40 258 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 40 218 960701 6738268 = (5407496, 66796294) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 40 178 5407496 66796294 = (9442514, 229153117) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 40 138 9442514 229153117 = (12059274, 435721437) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 40 98 12059274 435721437 = (13250713, 574667214) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 40 58 13250713 574667214 = (13400025, 596923640) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 40 18 13400025 596923640 = (13400025, 596923640) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 58 58 27 240 3 29 cML_o3 rIL_o3 896 18 0 13400025 596923640 = (13400025, 596923640) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 58 58 27 240 3 = (13400025, 596923640) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1581 1800 1 ⟨134, 182, 58, 58, 27, 3, 1189⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=141, D=191, w=61, t=61, u=29, g=4, A=1290
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962]
private theorem hMF_o4 : cFastB 61 61 29 252 61 61 = 990 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 61 61 29 252 (nmin (191 + 1) 61) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 990 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 191 61 61 29 = (159885, 17625300, 6304955) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 141 61 61 29 80 112 0 = 821700 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 141 61 61 29 80 32 821700 = 5885000 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 141 61 61 29 32 0 5885000 = 6589175 := by decide +kernel
private theorem hTR_o4 : triRankFastB 141 191 61 61 29 = 6589175 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 40 273 0 0 = (1008301, 8078481) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 40 233 1008301 8078481 = (5976259, 77469279) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 40 193 5976259 77469279 = (10769494, 266447450) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 40 153 10769494 266447450 = (14002974, 518771030) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 40 113 14002974 518771030 = (15654029, 710816718) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 40 73 15654029 710816718 = (15980789, 759945759) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 40 33 15980789 759945759 = (15980817, 759951030) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 191 61 61 29 252 4 31 cML_o4 rIL_o4 990 33 0 15980817 759951030 = (15980817, 759951030) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 191 61 61 29 252 4 = (15980817, 759951030) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 61 + 252 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1581 1800 1 ⟨141, 191, 61, 61, 29, 4, 1290⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=147, D=200, w=63, t=63, u=30, g=5, A=1480
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044]
private theorem hMF_o5 : cFastB 63 63 30 263 63 63 = 1054 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 63 63 30 263 (nmin (200 + 1) 63) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1054 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 200 63 63 30 = (178653, 20586201, 7280877) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 147 63 63 30 80 121 0 = 802667 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 147 63 63 30 80 41 802667 = 6236380 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 147 63 63 30 41 0 6236380 = 7647128 := by decide +kernel
private theorem hTR_o5 : triRankFastB 147 200 63 63 30 = 7647128 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 286 0 0 = (1055901, 9513894) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 246 1055901 9513894 = (6456677, 88790524) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 206 6456677 88790524 = (11895516, 304016013) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 166 11895516 304016013 = (15677516, 599686513) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 126 15677516 599686513 = (17773155, 844621672) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 86 17773155 844621672 = (18337335, 930567751) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 46 18337335 930567751 = (18343130, 931646342) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 40 6 18343130 931646342 = (18343130, 931646342) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 200 63 63 30 263 5 32 cML_o5 rIL_o5 1054 6 0 18343130 931646342 = (18343130, 931646342) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 200 63 63 30 263 5 = (18343130, 931646342) := by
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
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1581 1800 1 ⟨147, 200, 63, 63, 30, 5, 1480⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=153, D=208, w=66, t=66, u=30, g=6, A=1557
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127]
private theorem hMF_o6 : cFastB 66 66 30 274 66 66 = 1147 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o6 : buildCMid 66 66 30 274 (nmin (208 + 1) 66) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1147 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 208 66 66 30 = (201872, 24214317, 8594378) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 153 66 66 30 80 129 0 = 846136 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 153 66 66 30 80 49 846136 = 6717071 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 153 66 66 30 49 0 6717071 = 8989830 := by decide +kernel
private theorem hTR_o6 : triRankFastB 153 208 66 66 30 = 8989830 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 300 0 0 = (1097551, 10985168) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 260 1097551 10985168 = (6955614, 100310164) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 220 6955614 100310164 = (13213244, 343229991) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 180 13213244 343229991 = (17679264, 688049371) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 140 17679264 688049371 = (20310084, 993747151) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 100 20310084 993747151 = (21195105, 1128924272) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 60 21195105 1128924272 = (21229755, 1135353768) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 40 20 21229755 1135353768 = (21229755, 1135353768) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 208 66 66 30 274 6 33 cML_o6 rIL_o6 1147 20 0 21229755 1135353768 = (21229755, 1135353768) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 208 66 66 30 274 6 = (21229755, 1135353768) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1581 1800 1 ⟨153, 208, 66, 66, 30, 6, 1557⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=159, D=216, w=68, t=68, u=32, g=7, A=1770
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212]
private theorem hMF_o7 : cFastB 68 68 32 284 68 68 = 1221 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 68 68 32 284 (nmin (216 + 1) 68) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1221 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 216 68 68 32 = (223443, 27805426, 9827180) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 159 68 68 32 80 137 0 = 861009 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 159 68 68 32 80 57 861009 = 7007599 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 159 68 68 32 57 0 7007599 = 10362467 := by decide +kernel
private theorem hTR_o7 : triRankFastB 159 216 68 68 32 = 10362467 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 312 0 0 = (1139201, 12539742) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 272 1139201 12539742 = (7403374, 112424141) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 232 7403374 112424141 = (14414744, 384008495) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 192 14414744 384008495 = (19524764, 777733775) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 152 19524764 777733775 = (22681184, 1144607855) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 112 22681184 1144607855 = (23929074, 1336163819) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 72 23929074 1336163819 = (24028069, 1354617383) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 40 32 24028069 1354617383 = (24028069, 1354617383) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 216 68 68 32 284 7 34 cML_o7 rIL_o7 1221 32 0 24028069 1354617383 = (24028069, 1354617383) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 216 68 68 32 284 7 = (24028069, 1354617383) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 68 + 284 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1581 1800 1 ⟨159, 216, 68, 68, 32, 7, 1770⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=159, D=215, w=72, t=71, u=32, g=8, A=5150
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336]
private theorem hMF_o8 : cFastB 72 71 32 287 71 72 = 1352 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1352 = 36 := by decide +kernel
private theorem hML_o8 : buildCMid 72 71 32 287 (nmin (215 + 1) 71) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1352 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 215 72 71 32 = (243396, 30387560, 11264500) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 159 72 71 32 80 136 0 = 1052298 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 159 72 71 32 80 56 1052298 = 7930066 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 159 72 71 32 56 0 7930066 = 11238410 := by decide +kernel
private theorem hTR_o8 : triRankFastB 159 215 72 71 32 = 11238410 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 319 0 0 = (1127301, 13536465) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 279 1127301 13536465 = (7517212, 119039156) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 239 7517212 119039156 = (15213057, 404832770) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 199 15213057 404832770 = (20831575, 825340228) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 159 20831575 825340228 = (24286895, 1219367508) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 119 24286895 1219367508 = (25638185, 1423953524) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 79 25638185 1423953524 = (25745487, 1443776679) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 40 39 25745487 1443776679 = (25745487, 1443776679) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 215 72 71 32 287 8 36 cML_o8 rIL_o8 1352 39 0 25745487 1443776679 = (25745487, 1443776679) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 215 72 71 32 287 8 = (25745487, 1443776679) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 72 + 287 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1581 1800 1 ⟨159, 215, 72, 71, 32, 8, 5150⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.o9: S=139, D=189, w=58, t=58, u=29, g=1, A=522
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 494, 522, 549, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897]
private theorem hMF_o9 : cFastB 58 58 29 247 58 58 = 900 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 900 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 58 58 29 247 (nmin (189 + 1) 58) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 900 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 189 58 58 29 = (144900, 15726675, 5444605) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 139 58 58 29 80 110 0 = 716585 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 139 58 58 29 80 30 716585 = 5317385 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 139 58 58 29 30 0 5317385 = 5898945 := by decide +kernel
private theorem hTR_o9 : triRankFastB 139 189 58 58 29 = 5898945 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 40 265 0 0 = (1014251, 5083167) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 40 225 1014251 5083167 = (5773106, 57529635) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 40 185 5773106 57529635 = (10251710, 216799210) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 40 145 10251710 216799210 = (13318870, 443652970) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 40 105 13318870 443652970 = (14946831, 626548445) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 40 65 14946831 626548445 = (15319441, 681199722) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 40 25 15319441 681199722 = (15320075, 681314862) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 189 58 58 29 247 1 30 cML_o9 rIL_o9 900 25 0 15320075 681314862 = (15320075, 681314862) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 189 58 58 29 247 1 = (15320075, 681314862) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 58 + 247 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1581 1800 1 ⟨139, 189, 58, 58, 29, 1, 522⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win2.h0: S=56, D=76, w=23, t=23, u=11, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_h0 : cFastB 23 23 11 99 23 23 = 156 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 23 23 11 99 (nmin (76 + 1) 23) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 156 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 76 23 23 11 = (10218, 445016, 150930) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 56 23 23 11 77 0 0 = 170036 := by decide +kernel
private theorem hTR_h0 : triRankFastB 56 76 23 23 11 = 170036 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 76 23 23 11 99 1 12 cML_h0 rIL_h0 156 40 82 0 0 = (228345, 1662943) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 76 23 23 11 99 1 12 cML_h0 rIL_h0 156 40 42 228345 1662943 = (410008, 7424870) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 76 23 23 11 99 1 12 cML_h0 rIL_h0 156 40 2 410008 7424870 = (418915, 7964835) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 76 23 23 11 99 1 12 cML_h0 rIL_h0 156 2 0 418915 7964835 = (418915, 7964835) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 76 23 23 11 99 1 = (418915, 7964835) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 23 + 99 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1581 1800 2 ⟨56, 76, 23, 23, 11, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=122, D=166, w=53, t=53, u=24, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem hMF_h1 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 750 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 232 0 0 = (776251, 17095874) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 192 776251 17095874 = (3766177, 116313220) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 152 3766177 116313220 = (5857657, 261273800) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 112 5857657 261273800 = (6750433, 357107001) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 72 6750433 357107001 = (6809092, 365330029) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 32 6809092 365330029 = (6809092, 365330029) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 32 0 6809092 365330029 = (6809092, 365330029) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 53 53 24 219 18 = (6809092, 365330029) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1581 1800 2 ⟨122, 166, 53, 53, 24, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
