import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=21543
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1801 2000 1 ⟨108, 147, 47, 47, 21, 0, 21543⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=117, D=159, w=50, t=50, u=24, g=1, A=167176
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
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1801 2000 1 ⟨117, 159, 50, 50, 24, 1, 167176⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=125, D=170, w=54, t=54, u=26, g=2, A=21543
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 54 54 26 224 54 54 = 783 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 26 224 (nmin (170 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 783 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 170 54 54 26 = (112752, 11054916, 3936024) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 125 54 54 26 80 91 0 = 718202 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 125 54 54 26 80 11 718202 = 4071127 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 125 54 54 26 11 0 4071127 = 4104732 := by decide +kernel
private theorem hTR_o2 : triRankFastB 125 170 54 54 26 = 4104732 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 170 54 54 26 224 2 27 cML_o2 rIL_o2 783 40 238 0 0 = (895251, 5386638) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 170 54 54 26 224 2 27 cML_o2 rIL_o2 783 40 198 895251 5386638 = (4664776, 55535311) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 170 54 54 26 224 2 27 cML_o2 rIL_o2 783 40 158 4664776 55535311 = (7818742, 187664347) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 170 54 54 26 224 2 27 cML_o2 rIL_o2 783 40 118 7818742 187664347 = (9726642, 341464887) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 170 54 54 26 224 2 27 cML_o2 rIL_o2 783 40 78 9726642 341464887 = (10415813, 422131569) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 170 54 54 26 224 2 27 cML_o2 rIL_o2 783 40 38 10415813 422131569 = (10446568, 426695041) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 170 54 54 26 224 2 27 cML_o2 rIL_o2 783 38 0 10446568 426695041 = (10446568, 426695041) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 170 54 54 26 224 2 = (10446568, 426695041) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1801 2000 1 ⟨125, 170, 54, 54, 26, 2, 21543⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=134, D=182, w=57, t=57, u=27, g=3, A=63653
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 27 239 57 57 = 868 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 27 239 (nmin (182 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 868 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 57 57 27 = (134106, 14051618, 4941832) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 57 57 27 80 103 0 = 736766 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 57 57 27 80 23 736766 = 4983217 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 57 57 27 23 0 4983217 = 5253467 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 57 57 27 = 5253467 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 40 256 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 40 216 960701 6738268 = (5322181, 66709944) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 40 176 5322181 66709944 = (9213009, 227120647) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 40 136 9213009 227120647 = (11726729, 428323207) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 40 96 11726729 428323207 = (12859928, 561665476) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 40 56 12859928 561665476 = (12994904, 581903292) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 40 16 12994904 581903292 = (12994904, 581903292) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 57 57 27 239 3 29 cML_o3 rIL_o3 868 16 0 12994904 581903292 = (12994904, 581903292) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 57 57 27 239 3 = (12994904, 581903292) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 239 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1801 2000 1 ⟨134, 182, 57, 57, 27, 3, 63653⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=145, D=198, w=61, t=61, u=29, g=4, A=8704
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
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1801 2000 1 ⟨145, 198, 61, 61, 29, 4, 8704⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=157, D=214, w=66, t=66, u=32, g=5, A=3147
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
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1801 2000 1 ⟨157, 214, 66, 66, 32, 5, 3147⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=169, D=230, w=72, t=72, u=35, g=6, A=1727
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
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1801 2000 1 ⟨169, 230, 72, 72, 35, 6, 1727⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=181, D=246, w=77, t=77, u=37, g=7, A=1473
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
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1801 2000 1 ⟨181, 246, 77, 77, 37, 7, 1473⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=167, D=227, w=73, t=73, u=35, g=8, A=56503
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374]
private theorem hMF_o8 : cFastB 73 73 35 300 73 73 = 1404 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_o8 : buildCMid 73 73 35 300 (nmin (227 + 1) 73) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1404 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 227 73 73 35 = (268866, 35258418, 12701454) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 167 73 73 35 80 148 0 = 958140 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 167 73 73 35 80 68 958140 = 7767655 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 167 73 73 35 68 0 7767655 = 13032809 := by decide +kernel
private theorem hTR_o8 : triRankFastB 167 227 73 73 35 = 13032809 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 333 0 0 = (1198701, 14391333) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 293 1198701 14391333 = (8117837, 127395057) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 253 8117837 127395057 = (16816881, 441296849) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 213 16816881 441296849 = (23373606, 923712951) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 173 23373606 923712951 = (27683966, 1410624711) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 133 27683966 1410624711 = (29759080, 1724241468) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 93 29759080 1724241468 = (30114600, 1790227926) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 53 30114600 1790227926 = (30114600, 1790227926) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 40 13 30114600 1790227926 = (30114600, 1790227926) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 227 73 73 35 300 8 37 cML_o8 rIL_o8 1404 13 0 30114600 1790227926 = (30114600, 1790227926) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 227 73 73 35 300 8 = (30114600, 1790227926) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1801 2000 1 ⟨167, 227, 73, 73, 35, 8, 56503⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=133, D=181, w=58, t=58, u=27, g=1, A=782
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867]
private theorem hMF_o9 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_o9 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 896 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 181 58 58 27 = (137088, 14326816, 5132330) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 133 58 58 27 80 102 0 = 770563 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 133 58 58 27 80 22 770563 = 5057507 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 133 58 58 27 22 0 5057507 = 5294821 := by decide +kernel
private theorem hTR_o9 : triRankFastB 133 181 58 58 27 = 5294821 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 40 257 0 0 = (966651, 4846455) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 40 217 966651 4846455 = (5460421, 54527066) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 40 177 5460421 54527066 = (9629194, 202883066) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 40 137 9629194 202883066 = (12392794, 407027146) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 40 97 12392794 407027146 = (13727949, 556271772) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 40 57 13727949 556271772 = (13941432, 587169245) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 40 17 13941432 587169245 = (13941432, 587169245) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 181 58 58 27 239 1 29 cML_o9 rIL_o9 896 17 0 13941432 587169245 = (13941432, 587169245) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 181 58 58 27 239 1 = (13941432, 587169245) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1801 2000 1 ⟨133, 181, 58, 58, 27, 1, 782⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=52, D=70, w=22, t=22, u=11, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 89, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_h0 : cFastB 22 22 11 92 22 22 = 144 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 22 22 11 92 (nmin (70 + 1) 22) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 144 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 70 22 22 11 = (8640, 348204, 121968) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 52 22 22 11 71 0 0 = 134270 := by decide +kernel
private theorem hTR_h0 : triRankFastB 52 70 22 22 11 = 134270 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 70 22 22 11 92 1 12 cML_h0 rIL_h0 144 40 74 0 0 = (194307, 1470205) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 70 22 22 11 92 1 12 cML_h0 rIL_h0 144 40 34 194307 1470205 = (324331, 5577476) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 70 22 22 11 92 1 12 cML_h0 rIL_h0 144 34 0 324331 5577476 = (326276, 5694447) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 70 22 22 11 92 1 = (326276, 5694447) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 22 + 92 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1801 2000 2 ⟨52, 70, 22, 22, 11, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=136, D=185, w=60, t=60, u=28, g=17, A=161
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947]
private theorem hMF_h1 : cFastB 60 60 28 245 60 60 = 957 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 28 245 (nmin (185 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 957 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 185 60 60 28 = (149292, 15972011, 5781730) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 136 60 60 28 80 106 0 = 813721 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 136 60 60 28 80 26 813721 = 5502216 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 136 60 60 28 26 0 5502216 = 5886327 := by decide +kernel
private theorem hTR_h1 : triRankFastB 136 185 60 60 28 = 5886327 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 265 0 0 = (895251, 18815403) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 225 895251 18815403 = (5088529, 140342139) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 185 5088529 140342139 = (8658464, 360475896) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 145 8658464 360475896 = (10697204, 566089236) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 105 10697204 566089236 = (11268460, 644400803) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 65 11268460 644400803 = (11271882, 644992495) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 25 11271882 644992495 = (11271882, 644992495) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 25 0 11271882 644992495 = (11271882, 644992495) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 185 60 60 28 245 17 = (11271882, 644992495) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1801 2000 2 ⟨136, 185, 60, 60, 28, 17, 161⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
