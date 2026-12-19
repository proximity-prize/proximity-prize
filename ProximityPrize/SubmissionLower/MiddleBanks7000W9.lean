import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=31504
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 2751 2820 1 ⟨108, 147, 47, 47, 21, 0, 31504⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=120, D=163, w=52, t=52, u=24, g=1, A=83380
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 215 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 215 (nmin (163 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 52 52 24 = (100050, 9410500, 3354650) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 52 52 24 80 84 0 = 701216 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 52 52 24 80 4 701216 = 3498636 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 52 52 24 4 0 3498636 = 3500991 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 52 52 24 = 3500991 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 227 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 187 859551 4313853 = (4275144, 47332208) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 147 4275144 47332208 = (7028533, 161712989) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 107 7028533 161712989 = (8627033, 289811489) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 67 8627033 289811489 = (9122039, 347104350) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 27 9122039 347104350 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 27 0 9131208 348455880 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 52 52 24 215 1 = (9131208, 348455880) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 2751 2820 1 ⟨120, 163, 52, 52, 24, 1, 83380⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=132, D=179, w=57, t=57, u=27, g=2, A=125186
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 27 236 57 57 = 868 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 27 236 (nmin (179 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 868 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 57 57 27 = (131502, 13580294, 4843426) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 57 57 27 80 100 0 = 765559 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 57 57 27 80 20 765559 = 4889780 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 57 57 27 20 0 4889780 = 5071115 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 57 57 27 = 5071115 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 40 253 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 40 213 948801 5706489 = (5257348, 59570839) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 40 173 5257348 59570839 = (9124926, 210012964) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 40 133 9124926 210012964 = (11619926, 403416564) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 40 93 11619926 403416564 = (12736301, 531869690) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 40 53 12736301 531869690 = (12866813, 551084694) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 40 13 12866813 551084694 = (12866813, 551084694) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 57 57 27 236 2 29 cML_o2 rIL_o2 868 13 0 12866813 551084694 = (12866813, 551084694) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 57 57 27 236 2 = (12866813, 551084694) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 2751 2820 1 ⟨132, 179, 57, 57, 27, 2, 125186⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=143, D=194, w=62, t=62, u=30, g=3, A=87238
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 588, 617, 645, 672, 698, 723, 747, 770, 792, 813, 833, 852, 870, 887, 903, 918, 932, 945, 957, 968, 978, 987, 995, 1002, 1008, 1013, 1017, 1020, 1022]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 30 256 62 62 = 1023 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1023 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 30 256 (nmin (194 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1023 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 194 62 62 30 = (167772, 18787054, 6729480) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 143 62 62 30 80 115 0 = 829055 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 143 62 62 30 80 35 829055 = 6086156 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 143 62 62 30 35 0 6086156 = 6996499 := by decide +kernel
private theorem hTR_o3 : triRankFastB 143 194 62 62 30 = 6996499 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 40 278 0 0 = (1032101, 7236136) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 40 238 1032101 7236136 = (6227791, 72690245) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 40 198 6227791 72690245 = (11413002, 261120578) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 40 158 11413002 261120578 = (15000982, 528674118) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 40 118 15000982 528674118 = (16952537, 749409852) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 40 78 16952537 749409852 = (17448477, 822878849) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 40 38 17448477 822878849 = (17451697, 823465563) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 194 62 62 30 256 3 31 cML_o3 rIL_o3 1023 38 0 17451697 823465563 = (17451697, 823465563) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 194 62 62 30 256 3 = (17451697, 823465563) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 256 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 2751 2820 1 ⟨143, 194, 62, 62, 30, 3, 87238⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=153, D=208, w=67, t=67, u=32, g=4, A=91954
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 32 275 67 67 = 1188 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 32 275 (nmin (208 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1188 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 208 67 67 32 = (208494, 25057692, 9034344) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 67 67 32 80 129 0 = 890369 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 67 67 32 80 49 890369 = 6960842 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 67 67 32 49 0 6960842 = 9259487 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 208 67 67 32 = 9259487 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 302 0 0 = (1109451, 8884944) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 262 1109451 8884944 = (7135587, 86539147) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 222 7135587 86539147 = (13826750, 313950228) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 182 13826750 313950228 = (18698785, 662213715) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 142 18698785 662213715 = (21670025, 990617555) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 102 21670025 990617555 = (22804521, 1157892406) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 62 22804521 1157892406 = (22885335, 1172435820) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 40 22 22885335 1172435820 = (22885335, 1172435820) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 208 67 67 32 275 4 34 cML_o4 rIL_o4 1188 22 0 22885335 1172435820 = (22885335, 1172435820) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 208 67 67 32 275 4 = (22885335, 1172435820) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 275 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 2751 2820 1 ⟨153, 208, 67, 67, 32, 4, 91954⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=165, D=224, w=71, t=71, u=34, g=5, A=142299
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 769, 802, 834, 865, 895, 924, 952, 979, 1005, 1030, 1054, 1077, 1099, 1120, 1140, 1159, 1177, 1194, 1210, 1225, 1239, 1252, 1264, 1275, 1285, 1294, 1302, 1309, 1315, 1320, 1324, 1327, 1329]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 71 71 34 295 71 71 = 1330 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1330 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 34 295 (nmin (224 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1330 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 224 71 71 34 = (252035, 32553745, 11583215) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 165 71 71 34 80 145 0 = 912162 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 165 71 71 34 80 65 912162 = 7448080 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 165 71 71 34 65 0 7448080 = 12123240 := by decide +kernel
private theorem hTR_o5 : triRankFastB 165 224 71 71 34 = 12123240 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 326 0 0 = (1198701, 10795230) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 286 1198701 10795230 = (8024896, 102591704) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 246 8024896 102591704 = (16344200, 373792285) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 206 16344200 373792285 = (22664674, 812565575) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 166 22664674 812565575 = (26857394, 1268594595) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 126 26857394 1268594595 = (28931889, 1573318611) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 86 28931889 1573318611 = (29329189, 1645370377) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 46 29329189 1645370377 = (29329244, 1645382509) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 40 6 29329244 1645382509 = (29329244, 1645382509) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 224 71 71 34 295 5 36 cML_o5 rIL_o5 1330 6 0 29329244 1645382509 = (29329244, 1645382509) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 224 71 71 34 295 5 = (29329244, 1645382509) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 295 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 2751 2820 1 ⟨165, 224, 71, 71, 34, 5, 142299⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=174, D=237, w=76, t=76, u=37, g=6, A=71257
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 854, 890, 925, 959, 992, 1024, 1055, 1085, 1114, 1142, 1169, 1195, 1220, 1244, 1267, 1289, 1310, 1330, 1349, 1367, 1384, 1400, 1415, 1429, 1442, 1454, 1465, 1475, 1484, 1492, 1499, 1505, 1510, 1514, 1517, 1519]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497]
private theorem hMF_o6 : cFastB 76 76 37 313 76 76 = 1520 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1520 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 76 76 37 313 (nmin (237 + 1) 76) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1520 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 237 76 76 37 = (304000, 41607340, 14962880) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 174 76 76 37 80 158 0 = 973974 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 174 76 76 37 80 78 973974 = 8039084 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 174 76 76 37 78 0 8039084 = 15314944 := by decide +kernel
private theorem hTR_o6 : triRankFastB 174 237 76 76 37 = 15314944 := by
  apply triRankFastB_of_chunk
  rw [show 237 + 1 = 80 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 158 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 349 0 0 = (1270101, 12705999) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 309 1270101 12705999 = (8757331, 118182101) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 269 8757331 118182101 = (19041202, 432040660) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 229 19041202 432040660 = (27113450, 965711116) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 189 27113450 965711116 = (32756090, 1561386876) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 149 32756090 1561386876 = (35967139, 2024862083) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 109 35967139 2024862083 = (36969919, 2206131147) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 69 36969919 2206131147 = (37003918, 2213426117) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 40 29 37003918 2213426117 = (37003918, 2213426117) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 237 76 76 37 313 6 38 cML_o6 rIL_o6 1520 29 0 37003918 2213426117 = (37003918, 2213426117) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 237 76 76 37 313 6 = (37003918, 2213426117) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 76 + 313 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 2751 2820 1 ⟨174, 237, 76, 76, 37, 6, 71257⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=185, D=251, w=80, t=80, u=39, g=7, A=404570
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 939, 977, 1014, 1050, 1085, 1119, 1152, 1184, 1215, 1245, 1274, 1302, 1329, 1355, 1380, 1404, 1427, 1449, 1470, 1490, 1509, 1527, 1544, 1560, 1575, 1589, 1602, 1614, 1625, 1635, 1644, 1652, 1659, 1665, 1670, 1674, 1677, 1679]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638]
private theorem hMF_o7 : cFastB 80 80 39 331 80 80 = 1680 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1680 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 80 80 39 331 (nmin (251 + 1) 80) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1680 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 251 80 80 39 = (356160, 51585940, 18460920) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 185 80 80 39 80 172 0 = 1030666 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 185 80 80 39 80 92 1030666 = 8518380 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 185 80 80 39 80 12 8518380 = 19128903 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 185 80 80 39 12 0 19128903 = 19193240 := by decide +kernel
private theorem hTR_o7 : triRankFastB 185 251 80 80 39 = 19193240 := by
  apply triRankFastB_of_chunk
  rw [show 251 + 1 = 80 + 172 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 172 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 371 0 0 = (1347451, 14824857) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 331 1347451 14824857 = (9386991, 135396687) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 291 9386991 135396687 = (21649051, 494981841) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 251 21649051 494981841 = (31532589, 1127011534) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 211 31532589 1127011534 = (38735029, 1871981214) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 171 38735029 1871981214 = (43249469, 2515770094) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 131 43249469 2515770094 = (45153480, 2858851327) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 91 45153480 2858851327 = (45380192, 2907409831) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 51 45380192 2907409831 = (45380192, 2907409831) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 40 11 45380192 2907409831 = (45380192, 2907409831) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 251 80 80 39 331 7 40 cML_o7 rIL_o7 1680 11 0 45380192 2907409831 = (45380192, 2907409831) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 251 80 80 39 331 7 = (45380192, 2907409831) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 80 + 331 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 2751 2820 1 ⟨185, 251, 80, 80, 39, 7, 404570⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=194, D=263, w=85, t=85, u=41, g=8, A=193346
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1070, 1110, 1149, 1187, 1224, 1260, 1295, 1329, 1362, 1394, 1425, 1455, 1484, 1512, 1539, 1565, 1590, 1614, 1637, 1659, 1680, 1700, 1719, 1737, 1754, 1770, 1785, 1799, 1812, 1824, 1835, 1845, 1854, 1862, 1869, 1875, 1880, 1884, 1887, 1889]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872]
private theorem hMF_o8 : cFastB 85 85 41 348 85 85 = 1890 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1890 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 85 85 41 348 (nmin (263 + 1) 85) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1890 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 263 85 85 41 = (418635, 63648270, 23044021) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 194 85 85 41 80 184 0 = 1133567 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 194 85 85 41 80 104 1133567 = 9227364 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 194 85 85 41 80 24 9227364 = 23159534 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 194 85 85 41 24 0 23159534 = 23619084 := by decide +kernel
private theorem hTR_o8 : triRankFastB 194 263 85 85 41 = 23619084 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 393 0 0 = (1412901, 16955937) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 353 1412901 16955937 = (9883091, 152373557) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 313 9883091 152373557 = (24410275, 556958059) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 273 24410275 556958059 = (36500570, 1291288774) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 233 36500570 1291288774 = (45587810, 2200694794) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 193 45587810 2200694794 = (51651050, 3046304014) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 153 51651050 3046304014 = (54711644, 3590435458) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 113 54711644 3590435458 = (55396924, 3736850932) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 73 55396924 3736850932 = (55399868, 3737590706) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 40 33 55399868 3737590706 = (55399868, 3737590706) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 263 85 85 41 348 8 43 cML_o8 rIL_o8 1890 33 0 55399868 3737590706 = (55399868, 3737590706) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 263 85 85 41 348 8 = (55399868, 3737590706) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 85 + 348 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 2751 2820 1 ⟨194, 263, 85, 85, 41, 8, 193346⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=150, D=204, w=65, t=65, u=31, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1120 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 150 65 65 31 80 125 0 = 845818 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 150 65 65 31 80 45 845818 = 6601194 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 150 65 65 31 45 0 6601194 = 8424939 := by decide +kernel
private theorem hTR_o9 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 294 0 0 = (1103501, 5527002) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 254 1103501 5527002 = (6958991, 63475358) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 214 6958991 63475358 = (13335594, 251695613) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 174 13335594 251695613 = (18030528, 562286960) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 134 18030528 562286960 = (20933568, 867671600) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 94 20933568 867671600 = (22095698, 1032893213) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 54 22095698 1032893213 = (22194720, 1050167122) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 40 14 22194720 1050167122 = (22194720, 1050167122) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 204 65 65 31 269 1 33 cML_o9 rIL_o9 1120 14 0 22194720 1050167122 = (22194720, 1050167122) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 204 65 65 31 269 1 = (22194720, 1050167122) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 2751 2820 1 ⟨150, 204, 65, 65, 31, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=39, D=53, w=16, t=16, u=8, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 53, 60, 66, 71, 75, 78, 80]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 8 69 16 16 = 81 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 81 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 8 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 81 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 8 = (3726, 113103, 38112) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 8 54 0 0 = 43415 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 8 = 43415 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 8 69 1 9 cML_h0 rIL_h0 81 40 45 0 0 = (84618, 810549) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 8 69 1 9 cML_h0 rIL_h0 81 40 5 84618 810549 = (104156, 1434773) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 8 69 1 9 cML_h0 rIL_h0 81 5 0 104156 1434773 = (104156, 1434773) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 8 69 1 = (104156, 1434773) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 2751 2820 2 ⟨39, 53, 16, 16, 8, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=122, D=166, w=54, t=54, u=26, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762]
private theorem hMF_h1 : cFastB 54 54 26 220 54 54 = 783 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 26 220 (nmin (166 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 783 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 54 54 26 = (109620, 10527174, 3823848) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 54 54 26 80 87 0 = 746046 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 54 54 26 80 7 746046 = 3866937 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 54 54 26 7 0 3866937 = 3876807 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 54 54 26 = 3876807 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 54 54 26 220 15 27 cML_h1 rIL_h1 783 40 234 0 0 = (794101, 15105788) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 54 54 26 220 15 27 cML_h1 rIL_h1 783 40 194 794101 15105788 = (3980116, 108525722) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 54 54 26 220 15 27 cML_h1 rIL_h1 783 40 154 3980116 108525722 = (6295856, 258138462) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 54 54 26 220 15 27 cML_h1 rIL_h1 783 40 114 6295856 258138462 = (7359206, 367553694) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 54 54 26 220 15 27 cML_h1 rIL_h1 783 40 74 7359206 367553694 = (7465718, 382019828) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 54 54 26 220 15 27 cML_h1 rIL_h1 783 40 34 7465718 382019828 = (7465718, 382019828) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 54 54 26 220 15 27 cML_h1 rIL_h1 783 34 0 7465718 382019828 = (7465718, 382019828) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 54 54 26 220 15 = (7465718, 382019828) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 220 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 2751 2820 2 ⟨122, 166, 54, 54, 26, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
