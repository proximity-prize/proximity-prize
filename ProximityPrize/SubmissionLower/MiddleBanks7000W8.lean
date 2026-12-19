import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=28759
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
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 2401 2600 1 ⟨108, 147, 47, 47, 21, 0, 28759⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=119, D=162, w=52, t=52, u=24, g=1, A=25171
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 214 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 214 (nmin (162 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 52 52 24 = (99325, 9292325, 3329700) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 52 52 24 80 83 0 = 701216 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 52 52 24 80 3 701216 = 3431666 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 52 52 24 3 0 3431666 = 3432841 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 52 52 24 = 3432841 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 226 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 186 853601 4284264 = (4242094, 46958002) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 146 4242094 46958002 = (6966483, 160090172) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 106 6966483 160090172 = (8535983, 285785172) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 66 8535983 285785172 = (9007822, 340302245) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 26 9007822 340302245 = (9015058, 341368663) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 26 0 9015058 341368663 = (9015058, 341368663) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 52 52 24 214 1 = (9015058, 341368663) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 2401 2600 1 ⟨119, 162, 52, 52, 24, 1, 25171⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=132, D=180, w=56, t=56, u=25, g=2, A=157899
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 25 236 56 56 = 832 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 25 236 (nmin (180 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 832 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 180 56 56 25 = (127296, 13179920, 4590235) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 56 56 25 80 101 0 = 696812 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 56 56 25 80 21 696812 = 4685303 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 56 56 25 21 0 4685303 = 4892510 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 180 56 56 25 = 4892510 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 40 252 0 0 = (954751, 5742028) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 40 212 954751 5742028 = (5174134, 59878246) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 40 172 5174134 59878246 = (8890858, 208928283) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 40 132 8890858 208928283 = (11288538, 398023563) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 40 92 11288538 398023563 = (12363674, 523219394) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 40 52 12363674 523219394 = (12488354, 541745317) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 40 12 12488354 541745317 = (12488354, 541745317) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 180 56 56 25 236 2 28 cML_o2 rIL_o2 832 12 0 12488354 541745317 = (12488354, 541745317) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 180 56 56 25 236 2 = (12488354, 541745317) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 2401 2600 1 ⟨132, 180, 56, 56, 25, 2, 157899⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=149, D=203, w=63, t=63, u=29, g=3, A=3532
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 266 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 266 (nmin (203 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 63 63 29 = (181125, 21144025, 7370600) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 63 63 29 80 124 0 = 768926 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 63 63 29 80 44 768926 = 6170851 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 63 63 29 44 0 6170851 = 7864116 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 203 63 63 29 = 7864116 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 289 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 249 1085651 7609537 = (6654911, 76924009) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 209 6654911 76924009 = (12370221, 280285631) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 169 12370221 280285631 = (16453861, 581232971) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 129 16453861 581232971 = (18857501, 851871511) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 89 18857501 851871511 = (19667326, 972441725) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 49 19667326 972441725 = (19698670, 978120759) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 40 9 19698670 978120759 = (19698670, 978120759) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 63 63 29 266 3 32 cML_o3 rIL_o3 1050 9 0 19698670 978120759 = (19698670, 978120759) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 63 63 29 266 3 = (19698670, 978120759) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 266 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 2401 2600 1 ⟨149, 203, 63, 63, 29, 3, 3532⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=173, D=239, w=80, t=78, u=39, g=4, A=2301
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 939, 977, 1014, 1050, 1085, 1119, 1152, 1184, 1215, 1245, 1274, 1302, 1329, 1355, 1380, 1404, 1427, 1449, 1470, 1490, 1509, 1527, 1544, 1560, 1575, 1589, 1602, 1614, 1625, 1635, 1644, 1652, 1659, 1665, 1670, 1674]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651]
private theorem hMF_o4 : cFastB 80 78 39 319 78 80 = 1677 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1677 = 40 := by decide +kernel
private theorem hML_o4 : buildCMid 80 78 39 319 (nmin (239 + 1) 78) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1677 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 239 80 78 39 = (335518, 46559942, 17350921) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 173 80 78 39 80 160 0 = 1026359 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 173 80 78 39 80 80 1026359 = 8500518 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 173 80 78 39 80 0 8500518 = 16362870 := by decide +kernel
private theorem hTR_o4 : triRankFastB 173 239 80 78 39 = 16362870 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 359 0 0 = (1293901, 10355553) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 319 1293901 10355553 = (8980930, 102649322) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 279 8980930 102649322 = (20725423, 394565598) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 239 20725423 394565598 = (30229303, 939141806) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 199 30229303 939141806 = (37067843, 1598982346) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 159 37067843 1598982346 = (41223222, 2161755448) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 119 41223222 2161755448 = (42839682, 2440622170) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 79 42839682 2440622170 = (42987312, 2471044133) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 40 39 42987312 2471044133 = (42987312, 2471044133) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 239 80 78 39 319 4 40 cML_o4 rIL_o4 1677 39 0 42987312 2471044133 = (42987312, 2471044133) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 239 80 78 39 319 4 = (42987312, 2471044133) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 80 + 319 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 2401 2600 1 ⟨173, 239, 80, 78, 39, 4, 2301⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=184, D=250, w=83, t=81, u=34, g=5, A=1941
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1015, 1050, 1085, 1120, 1155, 1189, 1222, 1254, 1285, 1315, 1344, 1372, 1399, 1425, 1450, 1474, 1497, 1519, 1540, 1560, 1579, 1597, 1614, 1630, 1645, 1659, 1672, 1684, 1695, 1705, 1714, 1722, 1729, 1735, 1740, 1744]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 83 81 34 333 81 83 = 1747 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1747 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 83 81 34 333 (nmin (250 + 1) 81) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1747 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 250 83 81 34 = (366119, 53080045, 19366966) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 184 83 81 34 80 171 0 = 1126922 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 184 83 81 34 80 91 1126922 = 8947229 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 184 83 81 34 80 11 8947229 = 19409081 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 184 83 81 34 11 0 19409081 = 19459560 := by decide +kernel
private theorem hTR_o5 : triRankFastB 184 250 83 81 34 = 19459560 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 376 0 0 = (1353401, 12183344) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 336 1353401 12183344 = (9405506, 117164525) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 296 9405506 117164525 = (22238022, 443765781) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 256 22238022 443765781 = (32810613, 1050289094) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 216 32810613 1050289094 = (40613913, 1803497774) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 176 40613913 1803497774 = (45622013, 2483372054) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 136 45622013 2483372054 = (47897237, 2878400106) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 96 47897237 2878400106 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 56 48258503 2953685986 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 40 16 48258503 2953685986 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 250 83 81 34 333 5 41 cML_o5 rIL_o5 1747 16 0 48258503 2953685986 = (48258503, 2953685986) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 250 83 81 34 333 5 = (48258503, 2953685986) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 83 + 333 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 2401 2600 1 ⟨184, 250, 83, 81, 34, 5, 1941⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=171, D=233, w=73, t=73, u=33, g=6, A=310029
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381]
private theorem hMF_o6 : cFastB 73 73 33 306 73 73 = 1394 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 73 73 33 306 (nmin (233 + 1) 73) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1394 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 233 73 73 33 = (275315, 36934030, 12969725) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 171 73 73 33 80 154 0 = 880348 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 171 73 73 33 80 74 880348 = 7441102 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 171 73 73 33 74 0 7441102 = 13682737 := by decide +kernel
private theorem hTR_o6 : triRankFastB 171 233 73 73 33 = 13682737 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 339 0 0 = (1246301, 12468643) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 299 1246301 12468643 = (8455686, 115692908) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 259 8455686 115692908 = (17606072, 417243462) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 219 17606072 417243462 = (24671141, 909290660) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 179 24671141 909290660 = (29506221, 1436809960) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 139 29506221 1436809960 = (32112616, 1821707638) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 99 32112616 1821707638 = (32783756, 1944802017) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 59 32783756 1944802017 = (32790541, 1946283985) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 40 19 32790541 1946283985 = (32790541, 1946283985) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 233 73 73 33 306 6 37 cML_o6 rIL_o6 1394 19 0 32790541 1946283985 = (32790541, 1946283985) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 233 73 73 33 306 6 = (32790541, 1946283985) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 73 + 306 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 2401 2600 1 ⟨171, 233, 73, 73, 33, 6, 310029⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=192, D=260, w=81, t=81, u=33, g=7, A=27990
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 935, 969, 1003, 1037, 1071, 1105, 1138, 1170, 1201, 1231, 1260, 1288, 1315, 1341, 1366, 1390, 1413, 1435, 1456, 1476, 1495, 1513, 1530, 1546, 1561, 1575, 1588, 1600, 1611, 1621, 1630, 1638, 1645, 1651, 1656, 1660, 1663, 1665]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638]
private theorem hMF_o7 : cFastB 81 81 33 341 81 81 = 1666 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1666 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 81 81 33 341 (nmin (260 + 1) 81) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1666 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 260 81 81 33 = (367353, 54948012, 19002396) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 192 81 81 33 80 181 0 = 963909 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 192 81 81 33 80 101 963909 = 8169826 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 192 81 81 33 80 21 8169826 = 20374683 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 192 81 81 33 21 0 20374683 = 20688150 := by decide +kernel
private theorem hTR_o7 : triRankFastB 192 260 81 81 33 = 20688150 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 382 0 0 = (1401001, 15412458) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 342 1401001 15412458 = (9747636, 141173698) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 302 9747636 141173698 = (22463830, 516023015) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 262 22463830 516023015 = (32849291, 1178634290) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 222 32849291 1178634290 = (40577291, 1977193310) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 182 40577291 1977193310 = (45639691, 2699603530) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 142 45639691 2699603530 = (48063721, 3138092375) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 102 48063721 3138092375 = (48505281, 3233519028) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 62 48505281 3233519028 = (48505309, 3233526231) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 40 22 48505309 3233526231 = (48505309, 3233526231) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 260 81 81 33 341 7 40 cML_o7 rIL_o7 1666 22 0 48505309 3233526231 = (48505309, 3233526231) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 260 81 81 33 341 7 = (48505309, 3233526231) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 81 + 341 = 40 + 382 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 382 = 40 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 342 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 2401 2600 1 ⟨192, 260, 81, 81, 33, 7, 27990⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=191, D=260, w=83, t=83, u=35, g=8, A=135765
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1169, 1203, 1236, 1268, 1299, 1329, 1358, 1386, 1413, 1439, 1464, 1488, 1511, 1533, 1554, 1574, 1593, 1611, 1628, 1644, 1659, 1673, 1686, 1698, 1709, 1719, 1728, 1736, 1743, 1749, 1754, 1758, 1761, 1763]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 83 83 35 343 83 83 = 1764 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1764 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 35 343 (nmin (260 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1764 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 260 83 83 35 = (387198, 58098516, 20596002) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 191 83 83 35 80 181 0 = 1018970 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 191 83 83 35 80 101 1018970 = 8550000 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 191 83 83 35 80 21 8550000 = 21131086 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 191 83 83 35 21 0 21131086 = 21442782 := by decide +kernel
private theorem hTR_o8 : triRankFastB 191 260 83 83 35 = 21442782 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 386 0 0 = (1395051, 16742220) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 346 1395051 16742220 = (9732221, 150292999) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 306 9732221 150292999 = (23097872, 544328476) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 266 23097872 544328476 = (34049102, 1239272251) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 226 34049102 1239272251 = (42188942, 2077233411) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 186 42188942 2077233411 = (47506382, 2833968971) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 146 47506382 2833968971 = (50033853, 3290184092) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 106 50033853 3290184092 = (50488543, 3388310894) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 66 50488543 3388310894 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 26 50488566 3388316817 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 26 0 50488566 3388316817 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 260 83 83 35 343 8 = (50488566, 3388316817) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 343 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 2401 2600 1 ⟨191, 260, 83, 83, 35, 8, 135765⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=145, D=197, w=63, t=63, u=29, g=1, A=791
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021]
private theorem hMF_o9 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1050 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o9 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 283 0 0 = (1061851, 5319879) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 243 1061851 5319879 = (6503941, 60770482) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 203 6503941 60770482 = (12153996, 237107712) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 163 12153996 237107712 = (16202351, 514229319) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 123 16202351 514229319 = (18570726, 768301249) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 83 18570726 768301249 = (19357576, 881148830) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 43 19357576 881148830 = (19386409, 886213761) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 3 19386409 886213761 = (19386409, 886213761) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 3 0 19386409 886213761 = (19386409, 886213761) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 197 63 63 29 260 1 = (19386409, 886213761) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 2401 2600 1 ⟨145, 197, 63, 63, 29, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 56 0 0 = (119148, 1069640) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 16 119148 1069640 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 16 0 164126 2528889 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 8 78 1 = (164126, 2528889) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 2401 2600 2 ⟨44, 60, 18, 18, 8, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=121, D=164, w=53, t=53, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729]
private theorem hMF_h1 : cFastB 53 53 25 217 53 53 = 754 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 25 217 (nmin (164 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 754 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 164 53 53 25 = (104429, 9899266, 3572426) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 121 53 53 25 80 85 0 = 737522 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 121 53 53 25 80 5 737522 = 3682751 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 121 53 53 25 5 0 3682751 = 3686881 := by decide +kernel
private theorem hTR_h1 : triRankFastB 121 164 53 53 25 = 3686881 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 230 0 0 = (782201, 14880010) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 190 782201 14880010 = (3823092, 105567431) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 150 3823092 105567431 = (5977332, 246807891) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 110 5977332 246807891 = (6926087, 345152697) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 70 6926087 345152697 = (7002608, 355586513) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 30 7002608 355586513 = (7002608, 355586513) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 30 0 7002608 355586513 = (7002608, 355586513) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 164 53 53 25 217 15 = (7002608, 355586513) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 217 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 2401 2600 2 ⟨121, 164, 53, 53, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
