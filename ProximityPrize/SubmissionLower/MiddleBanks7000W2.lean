import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=50732
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 43 20 179 43 43 = 504 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 43 20 179 (nmin (136 + 1) 43) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 504 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 136 43 43 20 = (58212, 4562880, 1613178) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 100 43 43 20 80 57 0 = 582768 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 100 43 43 20 57 0 582768 = 1699968 := by decide +kernel
private theorem hTR_o0 : triRankFastB 100 136 43 43 20 = 1699968 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 182 0 0 = (704851, 2839688) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 142 704851 2839688 = (2716451, 32273455) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 102 2716451 32273455 = (4025645, 95506565) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 62 4025645 95506565 = (4536571, 138959116) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 22 4536571 138959116 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 22 0 4562766 141981402 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 136 43 43 20 179 0 = (4562766, 141981402) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1251 1500 1 ⟨100, 136, 43, 43, 20, 0, 50732⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=107, D=145, w=46, t=46, u=21, g=1, A=11570
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 46 21 191 46 46 = 572 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 46 21 191 (nmin (145 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 572 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 145 46 46 21 = (70356, 5882305, 2083895) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 107 46 46 21 80 66 0 = 629327 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 107 46 46 21 66 0 629327 = 2206495 := by decide +kernel
private theorem hTR_o1 : triRankFastB 107 145 46 46 21 = 2206495 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 145 46 46 21 191 1 23 cML_o1 rIL_o1 572 40 197 0 0 = (752451, 3781251) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 145 46 46 21 191 1 23 cML_o1 rIL_o1 572 40 157 752451 3781251 = (3171765, 39810803) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 145 46 46 21 191 1 23 cML_o1 rIL_o1 572 40 117 3171765 39810803 = (4844848, 119906131) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 145 46 46 21 191 1 23 cML_o1 rIL_o1 572 40 77 4844848 119906131 = (5605244, 184921230) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 145 46 46 21 191 1 23 cML_o1 rIL_o1 572 40 37 5605244 184921230 = (5687613, 194544712) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 145 46 46 21 191 1 23 cML_o1 rIL_o1 572 37 0 5687613 194544712 = (5687613, 194544712) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 145 46 46 21 191 1 = (5687613, 194544712) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 191 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1251 1500 1 ⟨107, 145, 46, 46, 21, 1, 11570⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=112, D=152, w=49, t=48, u=23, g=2, A=21509
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641]
private theorem hMF_o2 : cFastB 49 48 23 201 48 49 = 647 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 647 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 49 48 23 201 (nmin (152 + 1) 48) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 647 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 152 49 48 23 = (83164, 7302768, 2626640) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 112 49 48 23 80 73 0 = 678882 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 112 49 48 23 73 0 678882 = 2716593 := by decide +kernel
private theorem hTR_o2 : triRankFastB 112 152 49 48 23 = 2716593 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 152 49 48 23 201 2 25 cML_o2 rIL_o2 647 40 210 0 0 = (788151, 4746936) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 152 49 48 23 201 2 25 cML_o2 rIL_o2 647 40 170 788151 4746936 = (3607938, 47330474) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 152 49 48 23 201 2 25 cML_o2 rIL_o2 647 40 130 3607938 47330474 = (5666650, 144417837) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 152 49 48 23 201 2 25 cML_o2 rIL_o2 647 40 90 5666650 144417837 = (6691409, 231787372) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 152 49 48 23 201 2 25 cML_o2 rIL_o2 647 40 50 6691409 231787372 = (6858494, 251478502) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 152 49 48 23 201 2 25 cML_o2 rIL_o2 647 40 10 6858494 251478502 = (6858494, 251478502) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 152 49 48 23 201 2 25 cML_o2 rIL_o2 647 10 0 6858494 251478502 = (6858494, 251478502) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 152 49 48 23 201 2 = (6858494, 251478502) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 49 + 201 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1251 1500 1 ⟨112, 152, 49, 48, 23, 2, 21509⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=121, D=164, w=52, t=52, u=23, g=3, A=2690
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711]
private theorem hMF_o3 : cFastB 52 52 23 216 52 52 = 720 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 52 52 23 216 (nmin (164 + 1) 52) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 720 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 164 52 52 23 = (100080, 9463380, 3344860) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 121 52 52 23 80 85 0 = 696366 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 121 52 52 23 80 5 696366 = 3541411 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 121 52 52 23 5 0 3541411 = 3545541 := by decide +kernel
private theorem hTR_o3 : triRankFastB 121 164 52 52 23 = 3545541 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 164 52 52 23 216 3 26 cML_o3 rIL_o3 720 40 228 0 0 = (853601, 5991466) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 164 52 52 23 216 3 26 cML_o3 rIL_o3 720 40 188 853601 5991466 = (4198101, 57642509) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 164 52 52 23 216 3 26 cML_o3 rIL_o3 720 40 148 4198101 57642509 = (6816700, 179476084) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 164 52 52 23 216 3 26 cML_o3 rIL_o3 720 40 108 6816700 179476084 = (8285260, 304571884) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 164 52 52 23 216 3 26 cML_o3 rIL_o3 720 40 68 8285260 304571884 = (8680365, 352066233) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 164 52 52 23 216 3 26 cML_o3 rIL_o3 720 40 28 8680365 352066233 = (8682877, 352450806) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 164 52 52 23 216 3 26 cML_o3 rIL_o3 720 28 0 8682877 352450806 = (8682877, 352450806) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 164 52 52 23 216 3 = (8682877, 352450806) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1251 1500 1 ⟨121, 164, 52, 52, 23, 3, 2690⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=125, D=170, w=53, t=52, u=24, g=4, A=9265
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem hMF_o4 : cFastB 53 52 24 223 52 53 = 749 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 749 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 53 52 24 223 (nmin (170 + 1) 52) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 749 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 170 53 52 24 = (108257, 10587093, 3695296) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 125 53 52 24 80 91 0 = 678287 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 125 53 52 24 80 11 678287 = 3921689 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 125 53 52 24 11 0 3921689 = 3955294 := by decide +kernel
private theorem hTR_o4 : triRankFastB 125 170 53 52 24 = 3955294 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 170 53 52 24 223 4 27 cML_o4 rIL_o4 749 40 236 0 0 = (883351, 7082262) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 170 53 52 24 223 4 27 cML_o4 rIL_o4 749 40 196 883351 7082262 = (4456886, 65701850) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 170 53 52 24 223 4 27 cML_o4 rIL_o4 749 40 156 4456886 65701850 = (7313760, 202034956) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 170 53 52 24 223 4 27 cML_o4 rIL_o4 749 40 116 7313760 202034956 = (8973940, 345748116) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 170 53 52 24 223 4 27 cML_o4 rIL_o4 749 40 76 8973940 345748116 = (9487776, 408610334) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 170 53 52 24 223 4 27 cML_o4 rIL_o4 749 40 36 9487776 408610334 = (9496997, 410033702) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 170 53 52 24 223 4 27 cML_o4 rIL_o4 749 36 0 9496997 410033702 = (9496997, 410033702) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 170 53 52 24 223 4 = (9496997, 410033702) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 53 + 223 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1251 1500 1 ⟨125, 170, 53, 52, 24, 4, 9265⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=130, D=177, w=56, t=56, u=25, g=5, A=3401
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825]
private theorem hMF_o5 : cFastB 56 56 25 233 56 56 = 832 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o5 : buildCMid 56 56 25 233 (nmin (177 + 1) 56) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 832 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 177 56 56 25 = (124800, 12733136, 4497922) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 130 56 56 25 80 98 0 = 724354 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 130 56 56 25 80 18 724354 = 4586567 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 130 56 56 25 18 0 4586567 = 4720232 := by decide +kernel
private theorem hTR_o5 : triRankFastB 130 177 56 56 25 = 4720232 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 40 249 0 0 = (919051, 8285947) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 40 209 919051 8285947 = (4932439, 75100561) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 40 169 4932439 75100561 = (8327598, 233563129) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 40 129 8327598 233563129 = (10395438, 410636689) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 40 89 10395438 410636689 = (11159868, 504201720) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 40 49 11159868 504201720 = (11197223, 509962040) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 40 9 11197223 509962040 = (11197223, 509962040) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 177 56 56 25 233 5 28 cML_o5 rIL_o5 832 9 0 11197223 509962040 = (11197223, 509962040) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 177 56 56 25 233 5 = (11197223, 509962040) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1251 1500 1 ⟨130, 177, 56, 56, 25, 5, 3401⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=132, D=179, w=57, t=57, u=26, g=6, A=37830
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837]
private theorem hMF_o6 : cFastB 57 57 26 236 57 57 = 864 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o6 : buildCMid 57 57 26 236 (nmin (179 + 1) 57) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 864 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 179 57 57 26 = (130896, 13517424, 4809798) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 132 57 57 26 80 100 0 = 761925 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 132 57 57 26 80 20 761925 = 4866624 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 132 57 57 26 20 0 4866624 = 5047959 := by decide +kernel
private theorem hTR_o6 : triRankFastB 132 179 57 57 26 = 5047959 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 40 253 0 0 = (925001, 9264337) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 40 213 925001 9264337 = (5063303, 81775511) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 40 173 5063303 81775511 = (8611463, 250525190) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 40 133 8611463 250525190 = (10780903, 438327830) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 40 93 10780903 438327830 = (11593843, 538694448) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 40 53 11593843 538694448 = (11636113, 545264451) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 40 13 11636113 545264451 = (11636113, 545264451) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 179 57 57 26 236 6 29 cML_o6 rIL_o6 864 13 0 11636113 545264451 = (11636113, 545264451) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 179 57 57 26 236 6 = (11636113, 545264451) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1251 1500 1 ⟨132, 179, 57, 57, 26, 6, 37830⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=136, D=185, w=59, t=59, u=27, g=7, A=23707
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908]
private theorem hMF_o7 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_o7 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 924 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_o7 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 40 263 0 0 = (954751, 10515783) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 40 223 954751 10515783 = (5422654, 91293763) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 40 183 5422654 91293763 = (9411197, 280412321) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 40 143 9411197 280412321 = (11926477, 497987081) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 40 103 11926477 497987081 = (12976178, 628133645) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 40 63 12976178 628133645 = (13064383, 641924076) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 40 23 13064383 641924076 = (13064383, 641924076) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 185 59 59 27 244 7 30 cML_o7 rIL_o7 924 23 0 13064383 641924076 = (13064383, 641924076) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 185 59 59 27 244 7 = (13064383, 641924076) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1251 1500 1 ⟨136, 185, 59, 59, 27, 7, 23707⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=144, D=196, w=62, t=62, u=26, g=8, A=14401
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 674, 699, 723, 746, 768, 789, 809, 828, 846, 863, 879, 894, 908, 921, 933, 944, 954, 963, 971, 978, 984, 989, 993, 996, 998]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981]
private theorem hMF_o8 : cFastB 62 62 26 258 62 62 = 999 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 999 = 31 := by decide +kernel
private theorem hML_o8 : buildCMid 62 62 26 258 (nmin (196 + 1) 62) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 999 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 196 62 62 26 = (165834, 18734913, 6578388) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 144 62 62 26 80 117 0 = 778910 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 144 62 62 26 80 37 778910 = 5902536 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 144 62 62 26 37 0 5902536 = 6947544 := by decide +kernel
private theorem hTR_o8 : triRankFastB 144 196 62 62 26 = 6947544 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 280 0 0 = (1014251, 12182924) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 240 1014251 12182924 = (6000938, 104587341) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 200 6000938 104587341 = (10732763, 325095166) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 160 10732763 325095166 = (13875063, 594579546) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 120 13875063 594579546 = (15420254, 786364300) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 80 15420254 786364300 = (15672365, 826205521) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 40 15672365 826205521 = (15672365, 826205521) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 196 62 62 26 258 8 31 cML_o8 rIL_o8 999 40 0 15672365 826205521 = (15672365, 826205521) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 196 62 62 26 258 8 = (15672365, 826205521) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1251 1500 1 ⟨144, 196, 62, 62, 26, 8, 14401⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.o9: S=159, D=220, w=74, t=74, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 923, 954, 984, 1013, 1041, 1068, 1094, 1119, 1143, 1166, 1188, 1209, 1229, 1248, 1266, 1283, 1299, 1314, 1328, 1341, 1353, 1364, 1374, 1383, 1391, 1398, 1404, 1409, 1413, 1416, 1418]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403]
private theorem hMF_o9 : cFastB 74 74 32 294 74 74 = 1419 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1419 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 74 74 32 294 (nmin (220 + 1) 74) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1419 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 74 74 32 = (261096, 33377245, 12389850) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 74 74 32 80 141 0 = 947188 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 74 74 32 80 61 947188 = 7692689 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 74 74 32 61 0 7692689 = 11672693 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 220 74 74 32 = 11672693 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 328 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 288 1198701 6000426 = (8123541, 69670851) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 248 8123541 69670851 = (17206693, 285540234) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 208 17206693 285540234 = (24370678, 690498060) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 168 24370678 690498060 = (29274058, 1159655720) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 128 29274058 1159655720 = (31913208, 1513483747) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 88 31913208 1513483747 = (32613128, 1632255656) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 48 32613128 1632255656 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 8 32622124 1634093309 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 8 0 32622124 1634093309 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 74 74 32 294 1 = (32622124, 1634093309) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 74 + 294 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1251 1500 1 ⟨159, 220, 74, 74, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win2.h0: S=62, D=84, w=26, t=26, u=12, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_h0 : cFastB 26 26 12 110 26 26 = 195 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 26 26 12 110 (nmin (84 + 1) 26) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 195 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 26 26 12 = (14040, 677755, 234182) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 26 26 12 80 5 0 = 255819 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 26 26 12 5 0 255819 = 257884 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 26 26 12 = 257884 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 96 0 0 = (297844, 1932407) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 56 297844 1932407 = (602010, 10911337) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 16 602010 10911337 = (641228, 13272526) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 16 0 641228 13272526 = (641228, 13272526) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 26 26 12 110 1 = (641228, 13272526) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 26 + 110 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1251 1500 2 ⟨62, 84, 26, 26, 12, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=127, D=173, w=55, t=55, u=25, g=21, A=175
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789]
private theorem hMF_h1 : cFastB 55 55 25 228 55 55 = 806 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 25 228 (nmin (173 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 21 806 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 173 55 55 25 = (118079, 11782511, 4184830) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 55 55 25 80 94 0 = 720106 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 55 55 25 80 14 720106 = 4291274 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 55 55 25 14 0 4291274 = 4356934 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 173 55 55 25 = 4356934 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 40 243 0 0 = (800051, 20018983) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 40 203 800051 20018983 = (4065413, 135692688) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 40 163 4065413 135692688 = (6458013, 305481348) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 40 123 6458013 305481348 = (7561269, 426196631) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 40 83 7561269 426196631 = (7668935, 441554393) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 40 43 7668935 441554393 = (7668935, 441554393) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 40 3 7668935 441554393 = (7668935, 441554393) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 173 55 55 25 228 21 28 cML_h1 rIL_h1 806 3 0 7668935 441554393 = (7668935, 441554393) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 173 55 55 25 228 21 = (7668935, 441554393) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1251 1500 2 ⟨127, 173, 55, 55, 25, 21, 175⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
