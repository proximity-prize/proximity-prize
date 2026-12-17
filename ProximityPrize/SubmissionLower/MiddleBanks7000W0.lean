import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Window 0, o0
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361]
private theorem hMF_o0 : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem hML_o0 : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 374 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 120 37 37 16 = (38335, 2642684, 908208) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 88 37 37 16 80 41 0 = 480926 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 88 37 37 16 41 0 480926 = 987322 := by decide +kernel
private theorem hTR_o0 : triRankFastB 88 120 37 37 16 = 987322 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 120 37 37 16 157 0 19 cML_o0 rIL_o0 374 40 154 0 0 = (601553, 2460273) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 120 37 37 16 157 0 19 cML_o0 rIL_o0 374 40 114 601553 2460273 = (1841295, 25448125) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 120 37 37 16 157 0 19 cML_o0 rIL_o0 374 40 74 1841295 25448125 = (2511495, 61983745) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 120 37 37 16 157 0 19 cML_o0 rIL_o0 374 40 34 2511495 61983745 = (2641987, 73368782) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 120 37 37 16 157 0 19 cML_o0 rIL_o0 374 34 0 2641987 73368782 = (2641987, 73368782) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 120 37 37 16 157 0 = (2641987, 73368782) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1641 2040 1 ⟨88, 120, 37, 37, 16, 0, 73897⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 0, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438]
private theorem hMF_o1 : cFastB 41 41 17 172 41 41 = 450 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 41 41 17 172 (nmin (131 + 1) 41) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 450 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 131 41 41 17 = (50175, 3783000, 1311519) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 96 41 41 17 80 52 0 = 531990 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 96 41 41 17 52 0 531990 = 1403790 := by decide +kernel
private theorem hTR_o1 : triRankFastB 96 131 41 41 17 = 1403790 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 131 41 41 17 172 1 21 cML_o1 rIL_o1 450 40 173 0 0 = (667683, 3366769) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 131 41 41 17 172 1 21 cML_o1 rIL_o1 450 40 133 667683 3366769 = (2337154, 33193621) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 131 41 41 17 172 1 21 cML_o1 rIL_o1 450 40 93 2337154 33193621 = (3337314, 86576481) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 131 41 41 17 172 1 21 cML_o1 rIL_o1 450 40 53 3337314 86576481 = (3640694, 113486029) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 131 41 41 17 172 1 21 cML_o1 rIL_o1 450 40 13 3640694 113486029 = (3643624, 113836852) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 131 41 41 17 172 1 21 cML_o1 rIL_o1 450 13 0 3643624 113836852 = (3643624, 113836852) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 131 41 41 17 172 1 = (3643624, 113836852) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 41 + 172 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1641 2040 1 ⟨96, 131, 41, 41, 17, 1, 16370⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 0, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520]
private theorem hMF_o2 : cFastB 45 45 19 192 45 45 = 540 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem hML_o2 : buildCMid 45 45 19 192 (nmin (147 + 1) 45) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 540 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 147 45 45 19 = (67770, 5718150, 1951010) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 108 45 45 19 80 68 0 = 566780 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 108 45 45 19 68 0 566780 = 2146211 := by decide +kernel
private theorem hTR_o2 : triRankFastB 108 147 45 45 19 = 2146211 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 147 45 45 19 192 2 23 cML_o2 rIL_o2 540 40 197 0 0 = (758401, 4569241) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 147 45 45 19 192 2 23 cML_o2 rIL_o2 540 40 157 758401 4569241 = (3056751, 44143054) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 147 45 45 19 192 2 23 cML_o2 rIL_o2 540 40 117 3056751 44143054 = (4605496, 124394781) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 147 45 45 19 192 2 23 cML_o2 rIL_o2 540 40 77 4605496 124394781 = (5292419, 185798616) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 147 45 45 19 192 2 23 cML_o2 rIL_o2 540 40 37 5292419 185798616 = (5357250, 193615010) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 147 45 45 19 192 2 23 cML_o2 rIL_o2 540 37 0 5357250 193615010 = (5357250, 193615010) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 147 45 45 19 192 2 = (5357250, 193615010) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 45 + 192 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1641 2040 1 ⟨108, 147, 45, 45, 19, 2, 1770⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 0, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558]
private theorem hMF_o3 : cFastB 47 47 19 198 47 47 = 580 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem hML_o3 : buildCMid 47 47 19 198 (nmin (151 + 1) 47) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 580 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 151 47 47 19 = (74530, 6472800, 2228700) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 111 47 47 19 80 72 0 = 597269 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 111 47 47 19 72 0 597269 = 2420604 := by decide +kernel
private theorem hTR_o3 : triRankFastB 111 151 47 47 19 = 2420604 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 151 47 47 19 198 3 24 cML_o3 rIL_o3 580 40 205 0 0 = (776251, 5452109) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 151 47 47 19 198 3 24 cML_o3 rIL_o3 580 40 165 776251 5452109 = (3276479, 50164903) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 151 47 47 19 198 3 24 cML_o3 rIL_o3 580 40 125 3276479 50164903 = (5003564, 140310870) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 151 47 47 19 198 3 24 cML_o3 rIL_o3 580 40 85 5003564 140310870 = (5803770, 212378922) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 151 47 47 19 198 3 24 cML_o3 rIL_o3 580 40 45 5803770 212378922 = (5896115, 223631963) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 151 47 47 19 198 3 24 cML_o3 rIL_o3 580 40 5 5896115 223631963 = (5896115, 223631963) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 151 47 47 19 198 3 24 cML_o3 rIL_o3 580 5 0 5896115 223631963 = (5896115, 223631963) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 151 47 47 19 198 3 = (5896115, 223631963) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 47 + 198 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1641 2040 1 ⟨111, 151, 47, 47, 19, 3, 16115⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 0, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620]
private theorem hMF_o4 : cFastB 49 49 21 204 49 49 = 638 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 638 = 25 := by decide +kernel
private theorem hML_o4 : buildCMid 49 49 21 204 (nmin (155 + 1) 49) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 638 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 155 49 49 21 = (83897, 7494586, 2633169) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 114 49 49 21 80 76 0 = 644885 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 114 49 49 21 76 0 644885 = 2791442 := by decide +kernel
private theorem hTR_o4 : triRankFastB 114 155 49 49 21 = 2791442 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  exact hTR_o4_1
private theorem hPK_o4_0 : pluckerChunk 155 49 49 21 204 4 25 cML_o4 rIL_o4 638 40 213 0 0 = (794101, 6370677) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 155 49 49 21 204 4 25 cML_o4 rIL_o4 638 40 173 794101 6370677 = (3574523, 56957923) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 155 49 49 21 204 4 25 cML_o4 rIL_o4 638 40 133 3574523 56957923 = (5558321, 160105843) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 155 49 49 21 204 4 25 cML_o4 rIL_o4 638 40 93 5558321 160105843 = (6521836, 246935801) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 155 49 49 21 204 4 25 cML_o4 rIL_o4 638 40 53 6521836 246935801 = (6659774, 263840126) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 155 49 49 21 204 4 25 cML_o4 rIL_o4 638 40 13 6659774 263840126 = (6659774, 263840126) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 155 49 49 21 204 4 25 cML_o4 rIL_o4 638 13 0 6659774 263840126 = (6659774, 263840126) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 155 49 49 21 204 4 = (6659774, 263840126) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1641 2040 1 ⟨114, 155, 49, 49, 21, 4, 12001⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 0, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684]
private theorem hMF_o5 : cFastB 51 51 22 214 51 51 = 690 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_o5 : buildCMid 51 51 22 214 (nmin (163 + 1) 51) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 690 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 163 51 51 22 = (95565, 8965975, 3125746) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 120 51 51 22 80 84 0 = 659979 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 120 51 51 22 80 4 659979 = 3353654 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 120 51 51 22 4 0 3353654 = 3356009 := by decide +kernel
private theorem hTR_o5 : triRankFastB 120 163 51 51 22 = 3356009 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 163 51 51 22 214 5 26 cML_o5 rIL_o5 690 40 225 0 0 = (835751, 7538501) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 163 51 51 22 214 5 26 cML_o5 rIL_o5 690 40 185 835751 7538501 = (3970239, 66037471) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 163 51 51 22 214 5 26 cML_o5 rIL_o5 690 40 145 3970239 66037471 = (6313713, 187911337) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 163 51 51 22 214 5 26 cML_o5 rIL_o5 690 40 105 6313713 187911337 = (7553434, 300198951) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 163 51 51 22 214 5 26 cML_o5 rIL_o5 690 40 65 7553434 300198951 = (7809819, 332114246) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 163 51 51 22 214 5 26 cML_o5 rIL_o5 690 40 25 7809819 332114246 = (7809825, 332115217) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 163 51 51 22 214 5 26 cML_o5 rIL_o5 690 25 0 7809825 332115217 = (7809825, 332115217) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 163 51 51 22 214 5 = (7809825, 332115217) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1641 2040 1 ⟨120, 163, 51, 51, 22, 5, 21878⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 0, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 515, 537, 558, 578, 597, 615, 632, 648, 663, 677, 690, 702, 713, 723, 732, 740, 747, 753, 758, 762, 765]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749]
private theorem hMF_o6 : cFastB 54 53 23 224 53 54 = 767 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 767 = 27 := by decide +kernel
private theorem hML_o6 : buildCMid 54 53 23 224 (nmin (170 + 1) 53) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 767 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 170 54 53 23 = (110475, 10829072, 3818002) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 125 54 53 23 80 91 0 = 703067 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 125 54 53 23 80 11 703067 = 3990171 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 125 54 53 23 11 0 3990171 = 4023776 := by decide +kernel
private theorem hTR_o6 : triRankFastB 125 170 54 53 23 = 4023776 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 170 54 53 23 224 6 27 cML_o6 rIL_o6 767 40 238 0 0 = (871451, 8730286) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 170 54 53 23 224 6 27 cML_o6 rIL_o6 767 40 198 871451 8730286 = (4425093, 75409530) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 170 54 53 23 224 6 27 cML_o6 rIL_o6 767 40 158 4425093 75409530 = (7237342, 218666352) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 170 54 53 23 224 6 27 cML_o6 rIL_o6 767 40 118 7237342 218666352 = (8823162, 361048592) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 170 54 53 23 224 6 27 cML_o6 rIL_o6 767 40 78 8823162 361048592 = (9255293, 415128797) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 170 54 53 23 224 6 27 cML_o6 rIL_o6 767 40 38 9255293 415128797 = (9258247, 415597164) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 170 54 53 23 224 6 27 cML_o6 rIL_o6 767 38 0 9258247 415597164 = (9258247, 415597164) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 170 54 53 23 224 6 = (9258247, 415597164) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  exact hPK_o6_6
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1641 2040 1 ⟨125, 170, 54, 53, 23, 6, 55857⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 0, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822, 824]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816]
private theorem hMF_o7 : cFastB 56 56 24 233 56 56 = 825 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 825 = 28 := by decide +kernel
private theorem hML_o7 : buildCMid 56 56 24 233 (nmin (177 + 1) 56) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 825 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 177 56 56 24 = (123750, 12625525, 4442300) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 130 56 56 24 80 98 0 = 718327 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 130 56 56 24 80 18 718327 = 4547451 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 130 56 56 24 18 0 4547451 = 4681116 := by decide +kernel
private theorem hTR_o7 : triRankFastB 130 177 56 56 24 = 4681116 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 40 249 0 0 = (907151, 9993471) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 40 209 907151 9993471 = (4817603, 85161858) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 40 169 4817603 85161858 = (8051238, 249149773) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 40 129 8051238 249149773 = (9966218, 421009913) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 40 89 9966218 421009913 = (10601197, 501111021) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 40 49 10601197 501111021 = (10618041, 503781759) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 40 9 10618041 503781759 = (10618041, 503781759) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 177 56 56 24 233 7 28 cML_o7 rIL_o7 825 9 0 10618041 503781759 = (10618041, 503781759) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 177 56 56 24 233 7 = (10618041, 503781759) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1641 2040 1 ⟨130, 177, 56, 56, 24, 7, 25683⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 0, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_o8 : cFastB 58 58 26 240 58 58 = 891 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o8 : buildCMid 58 58 26 240 (nmin (182 + 1) 58) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 891 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 182 58 58 26 = (137214, 14408658, 5123646) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 134 58 58 26 80 103 0 = 766173 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 134 58 58 26 80 23 766173 = 5088911 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 134 58 58 26 23 0 5088911 = 5359161 := by decide +kernel
private theorem hTR_o8 : triRankFastB 134 182 58 58 26 = 5359161 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 40 258 0 0 = (930951, 11185578) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 40 218 930951 11185578 = (5166954, 94305893) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 40 178 5166954 94305893 = (8819412, 278043693) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 40 138 8819412 278043693 = (11048432, 477373713) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 40 98 11048432 477373713 = (11876537, 582067613) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 40 58 11876537 582067613 = (11916552, 588420020) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 40 18 11916552 588420020 = (11916552, 588420020) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 182 58 58 26 240 8 29 cML_o8 rIL_o8 891 18 0 11916552 588420020 = (11916552, 588420020) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 182 58 58 26 240 8 = (11916552, 588420020) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1641 2040 1 ⟨134, 182, 58, 58, 26, 8, 19427⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 0, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 21 21 9 90 21 21 = 130 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 21 9 90 (nmin (69 + 1) 21) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 130 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 69 21 21 9 = (7735, 306020, 103315) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 51 21 21 9 70 0 0 = 117796 := by decide +kernel
private theorem hTR_h0 : triRankFastB 51 69 21 21 9 = 117796 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 40 71 0 0 = (177120, 1411012) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 40 31 177120 1411012 = (285521, 4929054) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 31 0 285521 4929054 = (286435, 4984943) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 69 21 21 9 90 1 = (286435, 4984943) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 90 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1641 2040 2 ⟨51, 69, 21, 21, 9, 1, 74⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 0, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem hMF_h1 : cFastB 44 44 18 184 44 44 = 513 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 18 184 (nmin (140 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 513 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 140 44 44 18 = (61047, 4921551, 1710285) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 103 44 44 18 80 61 0 = 576146 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 103 44 44 18 61 0 576146 = 1839837 := by decide +kernel
private theorem hTR_h1 : triRankFastB 103 140 44 44 18 = 1839837 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 140 44 44 18 184 15 22 cML_h1 rIL_h1 513 40 188 0 0 = (639064, 12167353) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 140 44 44 18 184 15 22 cML_h1 rIL_h1 513 40 148 639064 12167353 = (2318434, 71414993) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 140 44 44 18 184 15 22 cML_h1 rIL_h1 513 40 108 2318434 71414993 = (3199254, 136159153) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 140 44 44 18 184 15 22 cML_h1 rIL_h1 513 40 68 3199254 136159153 = (3345437, 151747391) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 140 44 44 18 184 15 22 cML_h1 rIL_h1 513 40 28 3345437 151747391 = (3345437, 151747391) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 140 44 44 18 184 15 22 cML_h1 rIL_h1 513 28 0 3345437 151747391 = (3345437, 151747391) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 140 44 44 18 184 15 = (3345437, 151747391) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 184 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1641 2040 2 ⟨103, 140, 44, 44, 18, 15, 144⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
