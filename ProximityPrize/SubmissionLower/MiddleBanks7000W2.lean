import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=113, D=154, w=49, t=49, u=22, g=0, A=32201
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1276 1400 1 ⟨113, 154, 49, 49, 22, 0, 32201⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=119, D=162, w=52, t=52, u=24, g=1, A=18957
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
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1276 1400 1 ⟨119, 162, 52, 52, 24, 1, 18957⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=126, D=172, w=54, t=54, u=26, g=2, A=32063
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 54 54 26 226 54 54 = 783 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 26 226 (nmin (172 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 783 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 172 54 54 26 = (114318, 11323485, 3992112) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 126 54 54 26 80 93 0 = 691046 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 126 54 54 26 80 13 691046 = 4129068 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 126 54 54 26 13 0 4129068 = 4182303 := by decide +kernel
private theorem hTR_o2 : triRankFastB 126 172 54 54 26 = 4182303 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 172 54 54 26 226 2 27 cML_o2 rIL_o2 783 40 240 0 0 = (907151, 5457716) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 172 54 54 26 226 2 27 cML_o2 rIL_o2 783 40 200 907151 5457716 = (4733968, 56374031) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 172 54 54 26 226 2 27 cML_o2 rIL_o2 783 40 160 4733968 56374031 = (7950574, 191215295) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 172 54 54 26 226 2 27 cML_o2 rIL_o2 783 40 120 7950574 191215295 = (9921114, 350220195) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 172 54 54 26 226 2 27 cML_o2 rIL_o2 783 40 80 9921114 350220195 = (10665728, 437606449) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 172 54 54 26 226 2 27 cML_o2 rIL_o2 783 40 40 10665728 437606449 = (10706681, 443694896) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 172 54 54 26 226 2 27 cML_o2 rIL_o2 783 40 0 10706681 443694896 = (10706681, 443694896) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 172 54 54 26 226 2 = (10706681, 443694896) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 226 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1276 1400 1 ⟨126, 172, 54, 54, 26, 2, 32063⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=131, D=178, w=57, t=57, u=26, g=3, A=24669
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 26 235 57 57 = 864 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 26 235 (nmin (178 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 864 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 178 57 57 26 = (130032, 13362768, 4777218) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 131 57 57 26 80 99 0 = 761925 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 131 57 57 26 80 19 761925 = 4802260 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 131 57 57 26 19 0 4802260 = 4958535 := by decide +kernel
private theorem hTR_o3 : triRankFastB 131 178 57 57 26 = 4958535 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 252 0 0 = (936901, 6572312) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 212 936901 6572312 = (5160932, 64831567) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 172 5160932 64831567 = (8892559, 218862294) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 132 8892559 218862294 = (11253399, 407773134) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 92 11253399 407773134 = (12247398, 524378974) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 52 12247398 524378974 = (12337474, 537818918) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 12 12337474 537818918 = (12337474, 537818918) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 12 0 12337474 537818918 = (12337474, 537818918) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 178 57 57 26 235 3 = (12337474, 537818918) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1276 1400 1 ⟨131, 178, 57, 57, 26, 3, 24669⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=137, D=186, w=59, t=59, u=27, g=4, A=55904
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900]
private theorem hMF_o4 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 924 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 186 59 59 27 = (145530, 15608824, 5538218) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 137 59 59 27 80 107 0 = 775054 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 137 59 59 27 80 27 775054 = 5388670 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 137 59 59 27 27 0 5388670 = 5818015 := by decide +kernel
private theorem hTR_o4 : triRankFastB 137 186 59 59 27 = 5818015 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 40 264 0 0 = (978551, 7841286) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 40 224 978551 7841286 = (5594672, 74715981) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 40 184 5594672 74715981 = (9840999, 250849955) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 40 144 9840999 250849955 = (12623519, 474232795) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 40 104 12623519 474232795 = (13932835, 628964879) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 40 64 13932835 628964879 = (14118849, 657063999) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 40 24 14118849 657063999 = (14118849, 657063999) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 186 59 59 27 245 4 30 cML_o4 rIL_o4 924 24 0 14118849 657063999 = (14118849, 657063999) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 186 59 59 27 245 4 = (14118849, 657063999) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1276 1400 1 ⟨137, 186, 59, 59, 27, 4, 55904⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=142, D=193, w=62, t=62, u=28, g=5, A=14324
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_o5 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1015 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 193 62 62 28 = (165445, 18442550, 6608665) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 142 62 62 28 80 114 0 = 822226 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 142 62 62 28 80 34 822226 = 5995280 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 142 62 62 28 34 0 5995280 = 6828595 := by decide +kernel
private theorem hTR_o5 : triRankFastB 142 193 62 62 28 = 6828595 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 277 0 0 = (1014251, 9140171) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 237 1014251 9140171 = (6072324, 84788533) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 197 6072324 84788533 = (10999735, 285023682) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 157 10999735 285023682 = (14326315, 548889762) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 117 14326315 548889762 = (16030121, 749382316) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 77 16030121 749382316 = (16369871, 800992193) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 37 16369871 800992193 = (16369915, 801000548) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 37 0 16369915 801000548 = (16369915, 801000548) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 193 62 62 28 255 5 = (16369915, 801000548) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1276 1400 1 ⟨142, 193, 62, 62, 28, 5, 14324⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=147, D=200, w=64, t=64, u=29, g=6, A=15777
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 64 64 29 264 64 64 = 1080 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 64 64 29 264 (nmin (200 + 1) 64) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1080 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 200 64 64 29 = (182520, 21073590, 7530065) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 147 64 64 29 80 121 0 = 834480 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 147 64 64 29 80 41 834480 = 6382520 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 147 64 64 29 41 0 6382520 = 7791320 := by decide +kernel
private theorem hTR_o6 : triRankFastB 147 200 64 64 29 = 7791320 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 288 0 0 = (1049951, 10510456) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 248 1049951 10510456 = (6471824, 95334402) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 208 6471824 95334402 = (11976656, 319218753) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 168 11976656 319218753 = (15781896, 621089473) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 128 15781896 621089473 = (17859217, 866238793) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 88 17859217 866238793 = (18386947, 947182314) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 48 18386947 947182314 = (18390429, 947836662) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 40 8 18390429 947836662 = (18390429, 947836662) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 200 64 64 29 264 6 32 cML_o6 rIL_o6 1080 8 0 18390429 947836662 = (18390429, 947836662) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 200 64 64 29 264 6 = (18390429, 947836662) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1276 1400 1 ⟨147, 200, 64, 64, 29, 6, 15777⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=152, D=207, w=66, t=66, u=30, g=7, A=15797
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141]
private theorem hMF_o7 : cFastB 66 66 30 273 66 66 = 1147 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 66 66 30 273 (nmin (207 + 1) 66) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1147 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 207 66 66 30 = (200725, 23975741, 8544282) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 152 66 66 30 80 128 0 = 846136 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 152 66 66 30 80 48 846136 = 6700256 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 152 66 66 30 48 0 6700256 = 8852190 := by decide +kernel
private theorem hTR_o7 : triRankFastB 152 207 66 66 30 = 8852190 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 299 0 0 = (1085651, 11952141) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 259 1085651 11952141 = (6868907, 106435357) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 219 6868907 106435357 = (12996063, 355442649) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 179 12996063 355442649 = (17322483, 698347569) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 139 17322483 698347569 = (19813703, 992798089) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 99 19813703 992798089 = (20583347, 1111688278) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 59 20583347 1111688278 = (20602631, 1115309290) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 40 19 20602631 1115309290 = (20602631, 1115309290) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 207 66 66 30 273 7 33 cML_o7 rIL_o7 1147 19 0 20602631 1115309290 = (20602631, 1115309290) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 207 66 66 30 273 7 = (20602631, 1115309290) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 66 + 273 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1276 1400 1 ⟨152, 207, 66, 66, 30, 7, 15797⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=156, D=212, w=68, t=68, u=31, g=8, A=37234
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188]
private theorem hMF_o8 : cFastB 68 68 31 280 68 68 = 1216 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o8 : buildCMid 68 68 31 280 (nmin (212 + 1) 68) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1216 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 212 68 68 31 = (217664, 26647728, 9547856) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 156 68 68 31 80 133 0 = 890687 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 156 68 68 31 80 53 890687 = 7064599 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 156 68 68 31 53 0 7064599 = 9867955 := by decide +kernel
private theorem hTR_o8 : triRankFastB 156 212 68 68 31 = 9867955 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 308 0 0 = (1109451, 13322748) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 268 1109451 13322748 = (7175353, 116706541) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 228 7175353 116706541 = (13873979, 388292314) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 188 13873979 388292314 = (18668619, 767468154) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 148 18668619 767468154 = (21517659, 1104128794) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 108 21517659 1104128794 = (22502324, 1256744798) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 68 22502324 1256744798 = (22545999, 1264960533) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 40 28 22545999 1264960533 = (22545999, 1264960533) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 212 68 68 31 280 8 34 cML_o8 rIL_o8 1216 28 0 22545999 1264960533 = (22545999, 1264960533) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 212 68 68 31 280 8 = (22545999, 1264960533) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 68 + 280 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1276 1400 1 ⟨156, 212, 68, 68, 31, 8, 37234⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.o9: S=134, D=182, w=59, t=59, u=26, g=1, A=678
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897]
private theorem hMF_o9 : cFastB 59 59 26 241 59 59 = 918 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 59 59 26 241 (nmin (182 + 1) 59) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 918 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 182 59 59 26 = (140913, 14829525, 5341887) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 134 59 59 26 80 103 0 = 799820 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 134 59 59 26 80 23 799820 = 5217067 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 134 59 59 26 23 0 5217067 = 5487317 := by decide +kernel
private theorem hTR_o9 : triRankFastB 134 182 59 59 26 = 5487317 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 260 0 0 = (972601, 4876044) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 220 972601 4876044 = (5556867, 54943734) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 180 5556867 54943734 = (9876354, 205403226) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 140 9876354 205403226 = (12762434, 415881006) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 100 12762434 415881006 = (14183983, 573606298) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 60 14183983 573606298 = (14430394, 609155692) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 20 14430394 609155692 = (14430394, 609155692) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 20 0 14430394 609155692 = (14430394, 609155692) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 182 59 59 26 241 1 = (14430394, 609155692) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 59 + 241 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1276 1400 1 ⟨134, 182, 59, 59, 26, 1, 678⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win2.h0: S=65, D=88, w=28, t=28, u=13, g=1, A=89
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222]
private theorem hMF_h0 : cFastB 28 28 13 116 28 28 = 224 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 28 28 13 116 (nmin (88 + 1) 28) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 224 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 88 28 28 13 = (16800, 852600, 301875) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 65 28 28 13 80 9 0 = 312363 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 65 28 28 13 9 0 312363 = 322098 := by decide +kernel
private theorem hTR_h0 : triRankFastB 65 88 28 28 13 = 322098 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 40 104 0 0 = (340537, 2064858) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 40 64 340537 2064858 = (736917, 13057413) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 40 24 736917 13057413 = (808478, 17322208) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 24 0 808478 17322208 = (808478, 17322208) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 88 28 28 13 116 1 = (808478, 17322208) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 28 + 116 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1276 1400 2 ⟨65, 88, 28, 28, 13, 1, 89⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=148, D=201, w=65, t=65, u=30, g=21, A=175
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947, 988, 1029, 1071, 1113]
private theorem hMF_h1 : cFastB 65 65 30 266 65 65 = 1116 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_h1 : buildCMid 65 65 30 266 (nmin (201 + 1) 65) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 21 1116 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 201 65 65 30 = (189162, 21979806, 7934760) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 148 65 65 30 80 122 0 = 875242 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 148 65 65 30 80 42 875242 = 6618351 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 148 65 65 30 42 0 6618351 = 8133831 := by decide +kernel
private theorem hTR_h1 : triRankFastB 148 201 65 65 30 = 8133831 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 291 0 0 = (966651, 24179475) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 251 966651 24179475 = (5939373, 180796358) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 211 5939373 180796358 = (10701565, 475946880) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 171 10701565 475946880 = (13678205, 777988840) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 131 13678205 777988840 = (14879245, 945587063) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 91 14879245 945587063 = (14950371, 957943613) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 51 14950371 957943613 = (14950371, 957943613) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 40 11 14950371 957943613 = (14950371, 957943613) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 201 65 65 30 266 21 33 cML_h1 rIL_h1 1116 11 0 14950371 957943613 = (14950371, 957943613) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 201 65 65 30 266 21 = (14950371, 957943613) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 65 + 266 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  exact hPK_h1_8
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1276 1400 2 ⟨148, 201, 65, 65, 30, 21, 175⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
