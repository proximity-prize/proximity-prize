import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=113, D=154, w=49, t=49, u=22, g=0, A=36337
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 203 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 203 (nmin (154 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 154 49 49 22 = (84042, 7465570, 2649002) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 113 49 49 22 80 75 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 113 49 49 22 75 0 650884 = 2759665 := by decide +kernel
private theorem hTR_o0 : triRankFastB 113 154 49 49 22 = 2759665 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 212 0 0 = (811951, 3265190) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 172 811951 3265190 = (3745393, 38952240) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 132 3745393 38952240 = (5979868, 132976098) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 92 5979868 132976098 = (7186674, 230061522) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 52 7186674 230061522 = (7464464, 261857759) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 12 7464464 261857759 = (7464677, 261889448) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 12 0 7464677 261889448 = (7464677, 261889448) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 154 49 49 22 203 0 = (7464677, 261889448) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 1481 1560 1 ⟨113, 154, 49, 49, 22, 0, 36337⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=120, D=163, w=52, t=52, u=24, g=1, A=35027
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
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 1481 1560 1 ⟨120, 163, 52, 52, 24, 1, 35027⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=128, D=174, w=55, t=54, u=25, g=2, A=38540
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 54 25 229 54 55 = 805 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 805 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 54 25 229 (nmin (174 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 805 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 55 54 25 = (118765, 11909015, 4207545) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 55 54 25 80 95 0 = 718770 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 55 54 25 80 15 718770 = 4354561 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 55 54 25 15 0 4354561 = 4434461 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 55 54 25 = 4434461 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 40 244 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 40 204 919051 5528794 = (4874345, 57279011) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 40 164 4874345 57279011 = (8260265, 196294773) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 40 124 8260265 196294773 = (10367005, 364427453) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 40 84 10367005 364427453 = (11206611, 462464594) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 40 44 11206611 462464594 = (11265825, 471243361) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 40 4 11265825 471243361 = (11265825, 471243361) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 55 54 25 229 2 28 cML_o2 rIL_o2 805 4 0 11265825 471243361 = (11265825, 471243361) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 55 54 25 229 2 = (11265825, 471243361) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 1481 1560 1 ⟨128, 174, 55, 54, 25, 2, 38540⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=137, D=187, w=59, t=58, u=26, g=3, A=5183
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 59 58 26 246 58 59 = 917 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 917 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 58 26 246 (nmin (187 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 917 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 187 59 58 26 = (145374, 15662808, 5512971) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 137 59 58 26 80 108 0 = 739518 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 137 59 58 26 80 28 739518 = 5302911 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 137 59 58 26 28 0 5302911 = 5776806 := by decide +kernel
private theorem hTR_o3 : triRankFastB 137 187 59 58 26 = 5776806 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 40 265 0 0 = (990451, 6945713) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 40 225 990451 6945713 = (5652538, 69170136) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 40 185 5652538 69170136 = (9978648, 240041520) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 40 145 9978648 240041520 = (12856708, 465020260) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 40 105 12856708 465020260 = (14270663, 629388918) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 40 65 14270663 629388918 = (14509607, 665130499) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 40 25 14509607 665130499 = (14509607, 665130499) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 187 59 58 26 246 3 30 cML_o3 rIL_o3 917 25 0 14509607 665130499 = (14509607, 665130499) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 187 59 58 26 246 3 = (14509607, 665130499) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 246 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 1481 1560 1 ⟨137, 187, 59, 58, 26, 3, 5183⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=144, D=195, w=62, t=62, u=27, g=4, A=5139
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994]
private theorem hMF_o4 : cFastB 62 62 27 257 62 62 = 1008 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 62 62 27 257 (nmin (195 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1008 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 195 62 62 27 = (166320, 18706884, 6623778) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 144 62 62 27 80 116 0 = 816500 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 144 62 62 27 80 36 816500 = 6028922 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 144 62 62 27 36 0 6028922 = 7008971 := by decide +kernel
private theorem hTR_o4 : triRankFastB 144 195 62 62 27 = 7008971 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 40 279 0 0 = (1032101, 8268237) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 40 239 1032101 8268237 = (6172311, 79541506) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 40 199 6172311 79541506 = (11223530, 275389853) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 40 159 11223530 275389853 = (14691930, 543424933) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 40 119 14691930 543424933 = (16547925, 758362862) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 40 79 16547925 758362862 = (16987445, 824595631) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 40 39 16987445 824595631 = (16988835, 824853751) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 195 62 62 27 257 4 31 cML_o4 rIL_o4 1008 39 0 16988835 824853751 = (16988835, 824853751) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 195 62 62 27 257 4 = (16988835, 824853751) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 1481 1560 1 ⟨144, 195, 62, 62, 27, 4, 5139⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=145, D=197, w=63, t=63, u=29, g=5, A=35829
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044]
private theorem hMF_o5 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1050 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o5 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 283 0 0 = (1038051, 9353727) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 243 1038051 9353727 = (6323562, 87112817) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 203 6323562 87112817 = (11612525, 296727200) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 163 11612525 296727200 = (15250845, 581276500) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 123 15250845 581276500 = (17209420, 810007044) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 83 17209420 810007044 = (17683510, 881986150) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 43 17683510 881986150 = (17685480, 882353963) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 40 3 17685480 882353963 = (17685480, 882353963) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 197 63 63 29 260 5 32 cML_o5 rIL_o5 1050 3 0 17685480 882353963 = (17685480, 882353963) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 197 63 63 29 260 5 = (17685480, 882353963) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 1481 1560 1 ⟨145, 197, 63, 63, 29, 5, 35829⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=155, D=211, w=67, t=67, u=29, g=6, A=5673
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 764, 792, 819, 845, 870, 894, 917, 939, 960, 980, 999, 1017, 1034, 1050, 1065, 1079, 1092, 1104, 1115, 1125, 1134, 1142, 1149, 1155, 1160, 1164, 1167, 1169]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162]
private theorem hMF_o6 : cFastB 67 67 29 278 67 67 = 1170 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1170 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 67 67 29 278 (nmin (211 + 1) 67) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1170 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 211 67 67 29 = (208845, 25413375, 8986350) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 155 67 67 29 80 132 0 = 843428 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 155 67 67 29 80 52 843428 = 6778120 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 155 67 67 29 52 0 6778120 = 9404180 := by decide +kernel
private theorem hTR_o6 : triRankFastB 155 211 67 67 29 = 9404180 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 305 0 0 = (1115401, 11163185) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 265 1115401 11163185 = (7121539, 102147521) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 225 7121539 102147521 = (13657139, 351311119) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 185 13657139 351311119 = (18372899, 711357379) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 145 18372899 711357379 = (21216659, 1039632439) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 105 21216659 1039632439 = (22254803, 1197808706) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 65 22254803 1197808706 = (22313972, 1208764078) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 40 25 22313972 1208764078 = (22313972, 1208764078) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 211 67 67 29 278 6 34 cML_o6 rIL_o6 1170 25 0 22313972 1208764078 = (22313972, 1208764078) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 211 67 67 29 278 6 = (22313972, 1208764078) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 1481 1560 1 ⟨155, 211, 67, 67, 29, 6, 5673⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=159, D=216, w=69, t=69, u=31, g=7, A=5981
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 783, 813, 842, 870, 897, 923, 948, 972, 995, 1017, 1038, 1058, 1077, 1095, 1112, 1128, 1143, 1157, 1170, 1182, 1193, 1203, 1212, 1220, 1227, 1233, 1238, 1242, 1245, 1247]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212]
private theorem hMF_o7 : cFastB 69 69 31 285 69 69 = 1248 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1248 = 35 := by decide +kernel
private theorem hML_o7 : buildCMid 69 69 31 285 (nmin (216 + 1) 69) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1248 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 216 69 69 31 = (227760, 28394704, 10127808) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 159 69 69 31 80 137 0 = 893851 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 159 69 69 31 80 57 893851 = 7173604 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 159 69 69 31 57 0 7173604 = 10536067 := by decide +kernel
private theorem hTR_o7 : triRankFastB 159 216 69 69 31 = 10536067 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 314 0 0 = (1139201, 12539742) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 274 1139201 12539742 = (7448124, 112472048) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 234 7448124 112472048 = (14629324, 385219368) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 194 14629324 385219368 = (19875964, 784441128) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 154 19875964 784441128 = (23125804, 1159106088) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 114 23125804 1159106088 = (24423914, 1357246262) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 74 24423914 1357246262 = (24532386, 1377387537) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 40 34 24532386 1377387537 = (24532386, 1377387537) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 216 69 69 31 285 7 35 cML_o7 rIL_o7 1248 34 0 24532386 1377387537 = (24532386, 1377387537) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 216 69 69 31 285 7 = (24532386, 1377387537) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 1481 1560 1 ⟨159, 216, 69, 69, 31, 7, 5981⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=162, D=220, w=70, t=70, u=32, g=8, A=51811
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261]
private theorem hMF_o8 : cFastB 70 70 32 290 70 70 = 1287 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 70 70 32 290 (nmin (220 + 1) 70) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1287 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 220 70 70 32 = (239382, 30381351, 10815750) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 162 70 70 32 80 141 0 = 901770 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 162 70 70 32 80 61 901770 = 7306613 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 162 70 70 32 61 0 7306613 = 11294201 := by decide +kernel
private theorem hTR_o8 : triRankFastB 162 220 70 70 32 = 11294201 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 320 0 0 = (1157051, 13892660) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 280 1157051 13892660 = (7644842, 122384715) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 240 7644842 122384715 = (15191991, 414911150) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 200 15191991 414911150 = (20741411, 842005010) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 160 20741411 842005010 = (24231631, 1247673270) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 120 24231631 1247673270 = (25695082, 1472810142) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 80 25695082 1472810142 = (25841947, 1500299250) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 40 25841947 1500299250 = (25841947, 1500299250) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 220 70 70 32 290 8 35 cML_o8 rIL_o8 1287 40 0 25841947 1500299250 = (25841947, 1500299250) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 220 70 70 32 290 8 = (25841947, 1500299250) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 70 + 290 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 1481 1560 1 ⟨162, 220, 70, 70, 32, 8, 51811⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=137, D=185, w=60, t=60, u=28, g=1, A=697
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927]
private theorem hMF_o9 : cFastB 60 60 28 245 60 60 = 957 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 60 60 28 245 (nmin (185 + 1) 60) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 957 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 185 60 60 28 = (149292, 15972011, 5781730) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 137 60 60 28 80 106 0 = 844918 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 137 60 60 28 80 26 844918 = 5601219 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 137 60 60 28 26 0 5601219 = 5988606 := by decide +kernel
private theorem hTR_o9 : triRankFastB 137 185 60 60 28 = 5988606 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 265 0 0 = (990451, 4964811) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 225 990451 4964811 = (5787341, 56138475) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 185 5787341 56138475 = (10430235, 212755525) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 145 10430235 212755525 = (13586015, 438867945) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 105 13586015 438867945 = (15212871, 617630658) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 65 15212871 617630658 = (15551341, 666336897) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 25 15551341 666336897 = (15551461, 666358562) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 25 0 15551461 666358562 = (15551461, 666358562) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 185 60 60 28 245 1 = (15551461, 666358562) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 1481 1560 1 ⟨137, 185, 60, 60, 28, 1, 697⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=62, D=84, w=27, t=27, u=13, g=1, A=82
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 132, 144, 155, 165, 174, 182, 189, 195, 200, 204, 207, 209]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 27 27 13 111 27 27 = 210 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 210 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 27 27 13 111 (nmin (84 + 1) 27) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 210 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 27 27 13 = (15015, 728315, 260435) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 27 27 13 80 5 0 = 271964 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 27 27 13 5 0 271964 = 274029 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 27 27 13 = 274029 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 27 27 13 111 1 14 cML_h0 rIL_h0 210 40 98 0 0 = (310577, 1940624) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 27 27 13 111 1 14 cML_h0 rIL_h0 210 40 58 310577 1940624 = (643706, 11411614) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 27 27 13 111 1 14 cML_h0 rIL_h0 210 40 18 643706 11411614 = (689101, 14101991) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 27 27 13 111 1 14 cML_h0 rIL_h0 210 18 0 689101 14101991 = (689101, 14101991) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 27 27 13 111 1 = (689101, 14101991) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 27 + 111 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 1481 1560 2 ⟨62, 84, 27, 27, 13, 1, 82⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=136, D=185, w=60, t=60, u=27, g=17, A=161
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947]
private theorem hMF_h1 : cFastB 60 60 27 245 60 60 = 952 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 27 245 (nmin (185 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 952 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 185 60 60 27 = (148512, 15888166, 5736500) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 136 60 60 27 80 106 0 = 809347 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 136 60 60 27 80 26 809347 = 5471806 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 136 60 60 27 26 0 5471806 = 5855917 := by decide +kernel
private theorem hTR_h1 : triRankFastB 136 185 60 60 27 = 5855917 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 40 265 0 0 = (895251, 18815403) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 40 225 895251 18815403 = (5073305, 140064901) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 40 185 5073305 140064901 = (8621540, 359170358) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 40 145 8621540 359170358 = (10646580, 563587398) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 40 105 10646580 563587398 = (11212136, 641172590) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 40 65 11212136 641172590 = (11215378, 641733726) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 40 25 11215378 641733726 = (11215378, 641733726) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 185 60 60 27 245 17 30 cML_h1 rIL_h1 952 25 0 11215378 641733726 = (11215378, 641733726) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 185 60 60 27 245 17 = (11215378, 641733726) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 1481 1560 2 ⟨136, 185, 60, 60, 27, 17, 161⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
