import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=105, D=143, w=45, t=45, u=20, g=0, A=133178
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 45 45 20 80 64 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 45 45 20 64 0 595365 = 2031264 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 193 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 153 746501 3005161 = (3060967, 34841203) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 113 3060967 34841203 = (4658632, 108876328) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 73 4658632 108876328 = (5385152, 169872716) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 33 5385152 169872716 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 33 0 5463356 178882071 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 45 45 20 188 0 = (5463356, 178882071) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 976 1080 1 ⟨105, 143, 45, 45, 20, 0, 133178⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=110, D=150, w=47, t=47, u=21, g=1, A=19077
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_o1 : cFastB 47 47 21 197 47 47 = 594 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 47 21 197 (nmin (150 + 1) 47) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 594 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 150 47 47 21 = (75735, 6540039, 2289243) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 110 47 47 21 80 71 0 = 611374 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 110 47 47 21 71 0 611374 = 2426050 := by decide +kernel
private theorem hTR_o1 : triRankFastB 110 150 47 47 21 = 2426050 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 150 47 47 21 197 1 24 cML_o1 rIL_o1 594 40 204 0 0 = (782201, 3929196) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 150 47 47 21 197 1 24 cML_o1 rIL_o1 594 40 164 782201 3929196 = (3396479, 41815119) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 150 47 47 21 197 1 24 cML_o1 rIL_o1 594 40 124 3396479 41815119 = (5266838, 129579050) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 150 47 47 21 197 1 24 cML_o1 rIL_o1 594 40 84 5266838 129579050 = (6187863, 207844539) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 150 47 47 21 197 1 24 cML_o1 rIL_o1 594 40 44 6187863 207844539 = (6329694, 224476677) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 150 47 47 21 197 1 24 cML_o1 rIL_o1 594 40 4 6329694 224476677 = (6329694, 224476677) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 150 47 47 21 197 1 24 cML_o1 rIL_o1 594 4 0 6329694 224476677 = (6329694, 224476677) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 150 47 47 21 197 1 = (6329694, 224476677) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 197 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 976 1080 1 ⟨110, 150, 47, 47, 21, 1, 19077⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=118, D=160, w=52, t=52, u=21, g=2, A=9663
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 52 21 212 52 52 = 704 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 52 21 212 (nmin (160 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 704 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 160 52 52 21 = (95040, 8794544, 3141523) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 118 52 52 21 80 81 0 = 707571 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 118 52 52 21 80 1 707571 = 3269434 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 118 52 52 21 1 0 3269434 = 3269552 := by decide +kernel
private theorem hTR_o2 : triRankFastB 118 160 52 52 21 = 3269552 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 160 52 52 21 212 2 26 cML_o2 rIL_o2 704 40 224 0 0 = (835751, 5031248) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 160 52 52 21 212 2 26 cML_o2 rIL_o2 704 40 184 835751 5031248 = (4043852, 50866093) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 160 52 52 21 212 2 26 cML_o2 rIL_o2 704 40 144 4043852 50866093 = (6547477, 162334471) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 160 52 52 21 212 2 26 cML_o2 rIL_o2 704 40 104 6547477 162334471 = (7927758, 276949977) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 160 52 52 21 212 2 26 cML_o2 rIL_o2 704 40 64 7927758 276949977 = (8274848, 317823804) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 160 52 52 21 212 2 26 cML_o2 rIL_o2 704 40 24 8274848 317823804 = (8275978, 317994809) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 160 52 52 21 212 2 26 cML_o2 rIL_o2 704 24 0 8275978 317994809 = (8275978, 317994809) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 160 52 52 21 212 2 = (8275978, 317994809) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 212 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 976 1080 1 ⟨118, 160, 52, 52, 21, 2, 9663⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=129, D=175, w=57, t=56, u=27, g=3, A=548
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 56 27 232 56 57 = 867 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 867 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 56 27 232 (nmin (175 + 1) 56) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 867 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 175 57 56 27 = (127911, 12950210, 4705435) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 129 57 56 27 80 96 0 = 793699 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 129 57 56 27 80 16 793699 = 4704578 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 129 57 56 27 16 0 4704578 = 4800662 := by decide +kernel
private theorem hTR_o3 : triRankFastB 129 175 57 56 27 = 4800662 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 40 249 0 0 = (919051, 6447845) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 40 209 919051 6447845 = (5062978, 63455429) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 40 169 5062978 63455429 = (8706111, 213507906) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 40 129 8706111 213507906 = (10973411, 394600426) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 40 89 10973411 394600426 = (11876977, 500197827) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 40 49 11876977 500197827 = (11942391, 509915343) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 40 9 11942391 509915343 = (11942391, 509915343) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 175 57 56 27 232 3 29 cML_o3 rIL_o3 867 9 0 11942391 509915343 = (11942391, 509915343) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 175 57 56 27 232 3 = (11942391, 509915343) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 232 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 976 1080 1 ⟨129, 175, 57, 56, 27, 3, 548⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=146, D=200, w=65, t=65, u=32, g=4, A=344
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 626, 657, 687, 716, 744, 771, 797, 822, 846, 869, 891, 912, 932, 951, 969, 986, 1002, 1017, 1031, 1044, 1056, 1067, 1077, 1086, 1094, 1101, 1107, 1112, 1116, 1119, 1121]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 32 265 65 65 = 1122 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1122 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 32 265 (nmin (200 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1122 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 200 65 65 32 = (189057, 21873016, 7951240) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 146 65 65 32 80 121 0 = 847500 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 146 65 65 32 80 41 847500 = 6509716 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 146 65 65 32 41 0 6509716 = 7919312 := by decide +kernel
private theorem hTR_o4 : triRankFastB 146 200 65 65 32 = 7919312 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 290 0 0 = (1061851, 8505432) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 250 1061851 8505432 = (6663731, 82352124) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 210 6663731 82352124 = (12588162, 293639224) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 170 12588162 293639224 = (16774162, 601745444) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 130 16774162 601745444 = (19164978, 870434624) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 90 19164978 870434624 = (19893548, 978499376) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 50 19893548 978499376 = (19911132, 981686700) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 40 10 19911132 981686700 = (19911132, 981686700) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 200 65 65 32 265 4 33 cML_o4 rIL_o4 1122 10 0 19911132 981686700 = (19911132, 981686700) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 200 65 65 32 265 4 = (19911132, 981686700) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 65 + 265 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 976 1080 1 ⟨146, 200, 65, 65, 32, 4, 344⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=179, D=243, w=79, t=78, u=37, g=5, A=230
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 968, 1004, 1039, 1073, 1106, 1138, 1169, 1199, 1228, 1256, 1283, 1309, 1334, 1358, 1381, 1403, 1424, 1444, 1463, 1481, 1498, 1514, 1529, 1543, 1556, 1568, 1579, 1589, 1598, 1606, 1613, 1619, 1624, 1628, 1631]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595]
private theorem hMF_o5 : cFastB 79 78 37 322 78 79 = 1633 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1633 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 79 78 37 322 (nmin (243 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1633 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 243 79 78 37 = (333988, 46948484, 17050789) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 179 79 78 37 80 164 0 = 1060155 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 179 79 78 37 80 84 1060155 = 8559494 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 179 79 78 37 80 4 8559494 = 17341487 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 179 79 78 37 4 0 17341487 = 17345022 := by decide +kernel
private theorem hTR_o5 : triRankFastB 179 243 79 78 37 = 17345022 := by
  apply triRankFastB_of_chunk
  rw [show 243 + 1 = 80 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 164 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 361 0 0 = (1311751, 11809621) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 321 1311751 11809621 = (9113562, 113293101) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 281 9113562 113293101 = (20694821, 426390178) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 241 20694821 426390178 = (30017282, 992690010) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 201 30017282 992690010 = (36737102, 1665387070) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 161 36737102 1665387070 = (40844123, 2236777092) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 121 40844123 2236777092 = (42459008, 2521525859) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 81 42459008 2521525859 = (42609585, 2553132479) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 41 42609585 2553132479 = (42609585, 2553132479) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 40 1 42609585 2553132479 = (42609585, 2553132479) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 243 79 78 37 322 5 40 cML_o5 rIL_o5 1633 1 0 42609585 2553132479 = (42609585, 2553132479) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 243 79 78 37 322 5 = (42609585, 2553132479) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 79 + 322 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 976 1080 1 ⟨179, 243, 79, 78, 37, 5, 230⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=189, D=254, w=84, t=84, u=40, g=6, A=240
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1065, 1104, 1142, 1179, 1215, 1250, 1284, 1317, 1349, 1380, 1410, 1439, 1467, 1494, 1520, 1545, 1569, 1592, 1614, 1635, 1655, 1674, 1692, 1709, 1725, 1740, 1754, 1767, 1779, 1790, 1800, 1809, 1817, 1824, 1830, 1835, 1839, 1842, 1844]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829]
private theorem hMF_o6 : cFastB 84 84 40 338 84 84 = 1845 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1845 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 84 84 40 338 (nmin (254 + 1) 84) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1845 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 254 84 84 40 = (392985, 57877035, 21350340) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 189 84 84 40 80 175 0 = 1258858 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 189 84 84 40 80 95 1258858 = 9655750 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 189 84 84 40 80 15 9655750 = 21651100 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 189 84 84 40 15 0 21651100 = 21772480 := by decide +kernel
private theorem hTR_o6 : triRankFastB 189 254 84 84 40 = 21772480 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 382 0 0 = (1371251, 13714762) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 342 1371251 13714762 = (9567391, 128408852) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 302 9567391 128408852 = (23323387, 481091524) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 262 23323387 481091524 = (34724150, 1137832618) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 222 34724150 1137832618 = (43201290, 1958043658) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 182 43201290 1958043658 = (48726430, 2709569898) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 142 48726430 2709569898 = (51347556, 3165605900) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 102 51347556 3165605900 = (51833846, 3267282249) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 62 51833846 3267282249 = (51833937, 3267304990) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 40 22 51833937 3267304990 = (51833937, 3267304990) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 254 84 84 40 338 6 42 cML_o6 rIL_o6 1845 22 0 51833937 3267304990 = (51833937, 3267304990) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 254 84 84 40 338 6 = (51833937, 3267304990) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 84 + 338 = 40 + 382 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 382 = 40 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 342 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 976 1080 1 ⟨189, 254, 84, 84, 40, 6, 240⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=137, D=188, w=61, t=60, u=25, g=7, A=24216
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 662, 686, 709, 731, 752, 772, 791, 809, 826, 842, 857, 871, 884, 896, 907, 917, 926, 934, 941, 947, 952, 956, 959]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940]
private theorem hMF_o7 : cFastB 61 60 25 249 60 61 = 961 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 961 = 31 := by decide +kernel
private theorem hML_o7 : buildCMid 61 60 25 249 (nmin (188 + 1) 60) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 961 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 188 61 60 25 = (152349, 16560286, 5921310) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 137 61 60 25 80 109 0 = 767220 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 137 61 60 25 80 29 767220 = 5462045 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 137 61 60 25 29 0 5462045 = 5982370 := by decide +kernel
private theorem hTR_o7 : triRankFastB 137 188 61 60 25 = 5982370 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 40 270 0 0 = (972601, 10711650) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 40 230 972601 10711650 = (5624285, 93207185) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 40 190 5624285 93207185 = (9912613, 290041410) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 40 150 9912613 290041410 = (12672073, 524439370) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 40 110 12672073 524439370 = (13901363, 675398740) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 40 70 13901363 675398740 = (14038168, 696708255) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 40 30 14038168 696708255 = (14038168, 696708255) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 188 61 60 25 249 7 31 cML_o7 rIL_o7 961 30 0 14038168 696708255 = (14038168, 696708255) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 188 61 60 25 249 7 = (14038168, 696708255) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 61 + 249 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 976 1080 1 ⟨137, 188, 61, 60, 25, 7, 24216⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=136, D=185, w=58, t=58, u=26, g=8, A=22966
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_o8 : cFastB 58 58 26 243 58 58 = 891 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o8 : buildCMid 58 58 26 243 (nmin (185 + 1) 58) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 891 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 185 58 58 26 = (139887, 14900490, 5226084) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 136 58 58 26 80 106 0 = 737274 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 136 58 58 26 80 26 737274 = 5164905 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 136 58 58 26 26 0 5164905 = 5549016 := by decide +kernel
private theorem hTR_o8 : triRankFastB 136 185 58 58 26 = 5549016 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 40 261 0 0 = (948801, 11399295) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 40 221 948801 11399295 = (5278356, 96365453) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 40 181 5278356 96365453 = (9037734, 285611559) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 40 141 9037734 285611559 = (11373674, 494720199) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 40 101 11373674 494720199 = (12299684, 612161229) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 40 61 12299684 612161229 = (12359520, 621683510) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 40 21 12359520 621683510 = (12359520, 621683510) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 185 58 58 26 243 8 29 cML_o8 rIL_o8 891 21 0 12359520 621683510 = (12359520, 621683510) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 185 58 58 26 243 8 = (12359520, 621683510) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 58 + 243 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 976 1080 1 ⟨136, 185, 58, 58, 26, 8, 22966⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.o9: S=116, D=158, w=50, t=50, u=23, g=1, A=763
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o9 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o9 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 672 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 158 50 50 23 = (90048, 8201368, 2902504) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 116 50 50 23 80 79 0 = 660612 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 116 50 50 23 79 0 660612 = 3039807 := by decide +kernel
private theorem hTR_o9 : triRankFastB 116 158 50 50 23 = 3039807 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  exact hTR_o9_1
private theorem hPK_o9_0 : pluckerChunk 158 50 50 23 208 1 25 cML_o9 rIL_o9 672 40 218 0 0 = (829801, 4165908) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 158 50 50 23 208 1 25 cML_o9 rIL_o9 672 40 178 829801 4165908 = (3927305, 45250282) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 158 50 50 23 208 1 25 cML_o9 rIL_o9 672 40 138 3927305 45250282 = (6311696, 149331099) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 158 50 50 23 208 1 25 cML_o9 rIL_o9 672 40 98 6311696 149331099 = (7623221, 257060104) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 158 50 50 23 208 1 25 cML_o9 rIL_o9 672 40 58 7623221 257060104 = (7949801, 295137539) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 158 50 50 23 208 1 25 cML_o9 rIL_o9 672 40 18 7949801 295137539 = (7950672, 295268150) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 158 50 50 23 208 1 25 cML_o9 rIL_o9 672 18 0 7950672 295268150 = (7950672, 295268150) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 158 50 50 23 208 1 = (7950672, 295268150) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 976 1080 1 ⟨116, 158, 50, 50, 23, 1, 763⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win1.h0: S=72, D=97, w=30, t=30, u=14, g=1, A=91
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 127 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 127 (nmin (97 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 97 30 30 14 = (21165, 1179800, 408270) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 72 30 30 14 80 18 0 = 387079 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 72 30 30 14 18 0 387079 = 454014 := by decide +kernel
private theorem hTR_h0 : triRankFastB 72 97 30 30 14 = 454014 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 97 30 30 14 127 1 15 cML_h0 rIL_h0 255 40 117 0 0 = (408741, 2341522) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 97 30 30 14 127 1 15 cML_h0 rIL_h0 255 40 77 408741 2341522 = (963840, 16877926) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 97 30 30 14 127 1 15 cML_h0 rIL_h0 255 40 37 963840 16877926 = (1123410, 26533539) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 97 30 30 14 127 1 15 cML_h0 rIL_h0 255 37 0 1123410 26533539 = (1123749, 26564435) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 97 30 30 14 127 1 = (1123749, 26564435) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 127 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 976 1080 2 ⟨72, 97, 30, 30, 14, 1, 91⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=137, D=186, w=59, t=59, u=28, g=25, A=181
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917]
private theorem hMF_h1 : cFastB 59 59 28 245 59 59 = 928 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 59 59 28 245 (nmin (186 + 1) 59) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 25 928 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 186 59 59 28 = (146160, 15676704, 5574438) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 137 59 59 28 80 107 0 = 778548 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 137 59 59 28 80 27 778548 = 5413634 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 137 59 59 28 27 0 5413634 = 5842979 := by decide +kernel
private theorem hTR_h1 : triRankFastB 137 186 59 59 28 = 5842979 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 40 264 0 0 = (853601, 24770688) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 40 224 853601 24770688 = (4729368, 171332822) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 40 184 4729368 171332822 = (7871008, 396834222) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 40 144 7871008 396834222 = (9527848, 580418766) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 40 104 9527848 580418766 = (9842970, 626288455) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 40 64 9842970 626288455 = (9842970, 626288455) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 40 24 9842970 626288455 = (9842970, 626288455) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 186 59 59 28 245 25 30 cML_h1 rIL_h1 928 24 0 9842970 626288455 = (9842970, 626288455) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 186 59 59 28 245 25 = (9842970, 626288455) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 976 1080 2 ⟨137, 186, 59, 59, 28, 25, 181⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
