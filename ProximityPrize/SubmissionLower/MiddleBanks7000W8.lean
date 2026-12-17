import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=52995
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600]
private theorem hMF_o0 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 621 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o0 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 207 0 0 = (794101, 3194273) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 167 794101 3194273 = (3572099, 37879709) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 127 3572099 37879709 = (5637963, 126850629) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 87 5637963 126850629 = (6712143, 214181529) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 47 6712143 214181529 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 7 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 7 0 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 151 48 48 22 199 0 = (6922323, 238245968) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 1941 2110 1 ⟨111, 151, 48, 48, 22, 0, 52995⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=121, D=165, w=52, t=52, u=24, g=1, A=45242
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 217 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 217 (nmin (165 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 165 52 52 24 = (101500, 9649025, 3404550) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 52 52 24 80 86 0 = 674849 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 52 52 24 80 6 674849 = 3563354 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 52 52 24 6 0 3563354 = 3569920 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 165 52 52 24 = 3569920 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 229 0 0 = (871451, 4373031) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 189 871451 4373031 = (4341244, 48080620) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 149 4341244 48080620 = (7152633, 164958623) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 109 7152633 164958623 = (8809133, 297864123) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 69 8809133 297864123 = (9351704, 360869039) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 29 9351704 360869039 = (9365683, 362931189) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 29 0 9365683 362931189 = (9365683, 362931189) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 165 52 52 24 217 1 = (9365683, 362931189) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 217 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 1941 2110 1 ⟨121, 165, 52, 52, 24, 1, 45242⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=130, D=177, w=56, t=56, u=26, g=2, A=29319
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 837 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 249 0 0 = (936901, 5635411) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 209 936901 5635411 = (5086220, 58642690) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 169 5086220 58642690 = (8728665, 204147088) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 129 8728665 204147088 = (11044205, 386259988) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 89 11044205 386259988 = (12034333, 501082619) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 49 12034333 501082619 = (12129589, 515160184) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 9 12129589 515160184 = (12129589, 515160184) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 9 0 12129589 515160184 = (12129589, 515160184) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 177 56 56 26 233 2 = (12129589, 515160184) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 1941 2110 1 ⟨130, 177, 56, 56, 26, 2, 29319⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=147, D=200, w=63, t=63, u=29, g=3, A=2225
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 263 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 263 (nmin (200 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 200 63 63 29 = (177975, 20507725, 7239185) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 147 63 63 29 80 121 0 = 799413 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 147 63 63 29 80 41 799413 = 6211826 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 147 63 63 29 41 0 6211826 = 7618344 := by decide +kernel
private theorem hTR_o3 : triRankFastB 147 200 63 63 29 = 7618344 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 286 0 0 = (1067801, 7485070) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 246 1067801 7485070 = (6534326, 75530542) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 206 6534326 75530542 = (12123636, 274303094) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 166 12123636 274303094 = (16081276, 565766354) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 126 16081276 565766354 = (18358921, 821881489) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 86 18358921 821881489 = (19068961, 927253010) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 46 19068961 927253010 = (19087537, 930615582) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 6 19087537 930615582 = (19087537, 930615582) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 6 0 19087537 930615582 = (19087537, 930615582) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 200 63 63 29 263 3 = (19087537, 930615582) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 1941 2110 1 ⟨147, 200, 63, 63, 29, 3, 2225⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=156, D=212, w=68, t=68, u=32, g=4, A=1957
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 32 280 68 68 = 1221 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 32 280 (nmin (212 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1221 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 212 68 68 32 = (218559, 26757808, 9606916) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 68 68 32 80 133 0 = 894617 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 68 68 32 80 53 894617 = 7094039 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 68 68 32 53 0 7094039 = 9908135 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 212 68 68 32 = 9908135 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 308 0 0 = (1133251, 9074700) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 268 1133251 9074700 = (7368215, 88624675) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 228 7368215 88624675 = (14457905, 323948847) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 188 14457905 323948847 = (19690650, 692475504) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 148 19690650 692475504 = (22969830, 1051782864) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 108 22969830 1051782864 = (24337195, 1252622324) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 68 24337195 1252622324 = (24475940, 1277553457) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 40 28 24475940 1277553457 = (24475940, 1277553457) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 212 68 68 32 280 4 34 cML_o4 rIL_o4 1221 28 0 24475940 1277553457 = (24475940, 1277553457) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 212 68 68 32 280 4 = (24475940, 1277553457) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 280 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 1941 2110 1 ⟨156, 212, 68, 68, 32, 4, 1957⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=164, D=223, w=71, t=71, u=33, g=5, A=2296
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 71 71 33 294 71 71 = 1326 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 33 294 (nmin (223 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1326 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 223 71 71 33 = (249951, 32158373, 11468132) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 164 71 71 33 80 144 0 = 909132 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 164 71 71 33 80 64 909132 = 7422746 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 164 71 71 33 64 0 7422746 = 11915331 := by decide +kernel
private theorem hTR_o5 : triRankFastB 164 223 71 71 33 = 11915331 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 325 0 0 = (1192751, 10741841) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 285 1192751 10741841 = (7973259, 102031993) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 245 7973259 102031993 = (16210893, 371142486) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 205 16210893 371142486 = (22455552, 805063337) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 165 22455552 805063337 = (26578832, 1253765957) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 125 26578832 1253765957 = (28592093, 1549503086) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 85 28592093 1549503086 = (28959843, 1616145766) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 45 28959843 1616145766 = (28959845, 1616146211) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 40 5 28959845 1616146211 = (28959845, 1616146211) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 223 71 71 33 294 5 36 cML_o5 rIL_o5 1326 5 0 28959845 1616146211 = (28959845, 1616146211) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 223 71 71 33 294 5 = (28959845, 1616146211) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 1941 2110 1 ⟨164, 223, 71, 71, 33, 5, 2296⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=172, D=234, w=74, t=74, u=35, g=6, A=2636
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419]
private theorem hMF_o6 : cFastB 74 74 35 308 74 74 = 1440 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 74 35 308 (nmin (234 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1440 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 234 74 74 35 = (285120, 38460120, 13653300) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 172 74 74 35 80 155 0 = 925807 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 172 74 74 35 80 75 925807 = 7709375 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 172 74 74 35 75 0 7709375 = 14257895 := by decide +kernel
private theorem hTR_o6 : triRankFastB 172 234 74 74 35 = 14257895 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 342 0 0 = (1252251, 12527982) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 302 1252251 12527982 = (8556511, 116334064) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 262 8556511 116334064 = (18091879, 421870047) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 222 18091879 421870047 = (25491871, 927870554) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 182 25491871 927870554 = (30588711, 1477489274) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 142 30588711 1477489274 = (33382812, 1886716009) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 102 33382812 1886716009 = (34149002, 2026474943) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 62 34149002 2026474943 = (34161213, 2029123616) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 40 22 34161213 2029123616 = (34161213, 2029123616) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 234 74 74 35 308 6 37 cML_o6 rIL_o6 1440 22 0 34161213 2029123616 = (34161213, 2029123616) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 234 74 74 35 308 6 = (34161213, 2029123616) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 308 = 40 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 342 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 1941 2110 1 ⟨172, 234, 74, 74, 35, 6, 2636⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=169, D=230, w=74, t=74, u=34, g=7, A=47889
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398]
private theorem hMF_o7 : cFastB 74 74 34 304 74 74 = 1435 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 74 74 34 304 (nmin (230 + 1) 74) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1435 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 230 74 74 34 = (278390, 36991430, 13300630) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 169 74 74 34 80 151 0 = 958274 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 169 74 74 34 80 71 958274 = 7821945 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 169 74 74 34 71 0 7821945 = 13631800 := by decide +kernel
private theorem hTR_o7 : triRankFastB 169 230 74 74 34 = 13631800 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 338 0 0 = (1222501, 13453788) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 298 1222501 13453788 = (8325681, 121758546) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 258 8325681 121758546 = (17497566, 431466293) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 218 17497566 431466293 = (24516180, 926740361) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 178 24516180 926740361 = (29239120, 1446230501) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 138 29239120 1446230501 = (31670950, 1807124115) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 98 31670950 1807124115 = (32206850, 1905572479) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 58 32206850 1905572479 = (32208161, 1905861853) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 40 18 32208161 1905861853 = (32208161, 1905861853) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 230 74 74 34 304 7 37 cML_o7 rIL_o7 1435 18 0 32208161 1905861853 = (32208161, 1905861853) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 230 74 74 34 304 7 = (32208161, 1905861853) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 1941 2110 1 ⟨169, 230, 74, 74, 34, 7, 47889⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=177, D=240, w=78, t=77, u=35, g=8, A=222733
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573]
private theorem hMF_o8 : cFastB 78 77 35 318 77 78 = 1583 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1583 = 39 := by decide +kernel
private theorem hML_o8 : buildCMid 78 77 35 318 (nmin (240 + 1) 77) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1583 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 240 78 77 35 = (319805, 44396439, 16069578) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 177 78 77 35 80 161 0 = 1048194 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 177 78 77 35 80 81 1048194 = 8422647 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 177 78 77 35 80 1 8422647 = 16452396 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 177 78 77 35 1 0 16452396 = 16452573 := by decide +kernel
private theorem hTR_o8 : triRankFastB 177 240 78 77 35 = 16452573 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 356 0 0 = (1276051, 15317440) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 316 1276051 15317440 = (8824833, 136487190) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 276 8824833 136487190 = (19543441, 484283426) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 236 19543441 484283426 = (27938573, 1058580255) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 196 27938573 1058580255 = (33802633, 1691421735) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 156 33802633 1691421735 = (37134149, 2180431188) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 116 37134149 2180431188 = (38162859, 2369141468) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 76 38162859 2369141468 = (38196129, 2376383134) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 40 36 38196129 2376383134 = (38196129, 2376383134) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 240 78 77 35 318 8 39 cML_o8 rIL_o8 1583 36 0 38196129 2376383134 = (38196129, 2376383134) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 240 78 77 35 318 8 = (38196129, 2376383134) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 78 + 318 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 1941 2110 1 ⟨177, 240, 78, 77, 35, 8, 222733⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=154, D=209, w=67, t=67, u=32, g=1, A=574
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187]
private theorem hMF_o9 : cFastB 67 67 32 276 67 67 = 1188 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 67 67 32 276 (nmin (209 + 1) 67) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1188 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 209 67 67 32 = (209682, 25305984, 9087166) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 154 67 67 32 80 130 0 = 890369 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 154 67 67 32 80 50 890369 = 6977657 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 154 67 67 32 50 0 6977657 = 9402641 := by decide +kernel
private theorem hTR_o9 : triRankFastB 154 209 67 67 32 = 9402641 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 303 0 0 = (1133251, 5674947) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 263 1133251 5674947 = (7313105, 65414218) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 223 7313105 65414218 = (14344217, 262270159) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 183 14344217 262270159 = (19624605, 599730131) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 143 19624605 599730131 = (23004685, 948087811) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 103 23004685 948087811 = (24513541, 1160153213) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 63 24513541 1160153213 = (24712050, 1194596412) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 40 23 24712050 1194596412 = (24712050, 1194596412) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 209 67 67 32 276 1 34 cML_o9 rIL_o9 1188 23 0 24712050 1194596412 = (24712050, 1194596412) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 209 67 67 32 276 1 = (24712050, 1194596412) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 1941 2110 1 ⟨154, 209, 67, 67, 32, 1, 574⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=50, D=68, w=21, t=21, u=9, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 130 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 68 21 21 9 = (7605, 297050, 101530) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 50 21 21 9 69 0 0 = 112531 := by decide +kernel
private theorem hTR_h0 : triRankFastB 50 68 21 21 9 = 112531 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 68 21 21 9 89 1 11 cML_h0 rIL_h0 130 40 70 0 0 = (173705, 1382047) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 68 21 21 9 89 1 11 cML_h0 rIL_h0 130 40 30 173705 1382047 = (277175, 4713436) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 68 21 21 9 89 1 11 cML_h0 rIL_h0 130 30 0 277175 4713436 = (277795, 4751273) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 68 21 21 9 89 1 = (277795, 4751273) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 1941 2110 2 ⟨50, 68, 21, 21, 9, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=140, D=190, w=61, t=61, u=28, g=20, A=188
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970]
private theorem hMF_h1 : cFastB 61 61 28 251 61 61 = 986 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_h1 : buildCMid 61 61 28 251 (nmin (190 + 1) 61) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 986 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 190 61 61 28 = (158253, 17365432, 6226706) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 140 61 61 28 80 111 0 = 818212 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 140 61 61 28 80 31 818212 = 5813189 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 140 61 61 28 31 0 5813189 = 6453828 := by decide +kernel
private theorem hTR_h1 : triRankFastB 140 190 61 61 28 = 6453828 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 40 272 0 0 = (907151, 21786434) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 40 232 907151 21786434 = (5233029, 159485897) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 40 192 5233029 159485897 = (8980909, 401147237) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 40 152 8980909 401147237 = (11151189, 626330177) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 40 112 11151189 626330177 = (11794164, 716587313) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 40 72 11794164 716587313 = (11799554, 717537386) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 40 32 11799554 717537386 = (11799554, 717537386) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 190 61 61 28 251 20 31 cML_h1 rIL_h1 986 32 0 11799554 717537386 = (11799554, 717537386) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 190 61 61 28 251 20 = (11799554, 717537386) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 1941 2110 2 ⟨140, 190, 61, 61, 28, 20, 188⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
