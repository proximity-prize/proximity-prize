import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=86, D=117, w=36, t=35, u=15, g=0, A=20143
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342]
private theorem hMF_o0 : cFastB 36 35 15 153 35 36 = 351 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 351 = 18 := by decide +kernel
private theorem hML_o0 : buildCMid 36 35 15 153 (nmin (117 + 1) 35) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 351 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 117 36 35 15 = (35118, 2358903, 805000) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 86 36 35 15 80 38 0 = 465225 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 86 36 35 15 38 0 465225 = 887790 := by decide +kernel
private theorem hTR_o0 : triRankFastB 86 117 36 35 15 = 887790 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 149 0 0 = (576081, 2388168) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 109 576081 2388168 = (1691066, 24040162) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 69 1691066 24040162 = (2266650, 56038178) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 29 2266650 56038178 = (2357651, 63995538) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 29 0 2357651 63995538 = (2357651, 63995538) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 117 36 35 15 153 0 = (2357651, 63995538) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 36 + 153 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 3051 3215 1 ⟨86, 117, 36, 35, 15, 0, 20143⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=97, D=132, w=41, t=40, u=17, g=1, A=20143
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438]
private theorem hMF_o1 : cFastB 41 40 17 173 40 41 = 449 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 449 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 41 40 17 173 (nmin (132 + 1) 40) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 449 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 132 41 40 17 = (50533, 3834442, 1319828) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 97 41 40 17 80 53 0 = 530554 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 97 41 40 17 53 0 530554 = 1436173 := by decide +kernel
private theorem hTR_o1 : triRankFastB 97 132 41 40 17 = 1436173 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 132 41 40 17 173 1 21 cML_o1 rIL_o1 449 40 174 0 0 = (673620, 3396358) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 132 41 40 17 173 1 21 cML_o1 rIL_o1 449 40 134 673620 3396358 = (2357486, 33550383) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 132 41 40 17 173 1 21 cML_o1 rIL_o1 449 40 94 2357486 33550383 = (3372826, 87860983) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 132 41 40 17 173 1 21 cML_o1 rIL_o1 449 40 54 3372826 87860983 = (3690220, 116103049) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 132 41 40 17 173 1 21 cML_o1 rIL_o1 449 40 14 3690220 116103049 = (3694090, 116566747) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 132 41 40 17 173 1 21 cML_o1 rIL_o1 449 14 0 3694090 116566747 = (3694090, 116566747) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 132 41 40 17 173 1 = (3694090, 116566747) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 41 + 173 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 3051 3215 1 ⟨97, 132, 41, 40, 17, 1, 20143⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=107, D=146, w=45, t=44, u=19, g=2, A=67367
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520]
private theorem hMF_o2 : cFastB 45 44 19 191 44 45 = 539 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 539 = 23 := by decide +kernel
private theorem hML_o2 : buildCMid 45 44 19 191 (nmin (146 + 1) 44) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 539 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 146 45 44 19 = (67128, 5629029, 1930470) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 107 45 44 19 80 67 0 = 565426 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 107 45 44 19 67 0 565426 = 2097554 := by decide +kernel
private theorem hTR_o2 : triRankFastB 107 146 45 44 19 = 2097554 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 146 45 44 19 191 2 23 cML_o2 rIL_o2 539 40 196 0 0 = (752451, 4533702) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 146 45 44 19 191 2 23 cML_o2 rIL_o2 539 40 156 752451 4533702 = (3025931, 43721854) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 146 45 44 19 191 2 23 cML_o2 rIL_o2 539 40 116 3025931 43721854 = (4549662, 122731898) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 146 45 44 19 191 2 23 cML_o2 rIL_o2 539 40 76 4549662 122731898 = (5213733, 182048115) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 146 45 44 19 191 2 23 cML_o2 rIL_o2 539 40 36 5213733 182048115 = (5271622, 189016527) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 146 45 44 19 191 2 23 cML_o2 rIL_o2 539 36 0 5271622 189016527 = (5271622, 189016527) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 146 45 44 19 191 2 = (5271622, 189016527) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 45 + 191 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 3051 3215 1 ⟨107, 146, 45, 44, 19, 2, 67367⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=120, D=163, w=51, t=48, u=21, g=3, A=40484
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658]
private theorem hMF_o3 : cFastB 51 48 21 214 48 51 = 676 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 676 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 48 21 214 (nmin (163 + 1) 48) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 676 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 163 51 48 21 = (93771, 8788624, 3038631) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 120 51 48 21 80 84 0 = 644619 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 120 51 48 21 80 4 644619 = 3296445 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 120 51 48 21 4 0 3296445 = 3298800 := by decide +kernel
private theorem hTR_o3 : triRankFastB 120 163 51 48 21 = 3298800 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 163 51 48 21 214 3 26 cML_o3 rIL_o3 676 40 225 0 0 = (847651, 5949977) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 163 51 48 21 214 3 26 cML_o3 rIL_o3 676 40 185 847651 5949977 = (4001331, 56757078) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 163 51 48 21 214 3 26 cML_o3 rIL_o3 676 40 145 4001331 56757078 = (6404888, 172693547) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 163 51 48 21 214 3 26 cML_o3 rIL_o3 676 40 105 6404888 172693547 = (7727568, 287611327) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 163 51 48 21 214 3 26 cML_o3 rIL_o3 676 40 65 7727568 287611327 = (8054833, 327365450) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 163 51 48 21 214 3 26 cML_o3 rIL_o3 676 40 25 8054833 327365450 = (8055612, 327486372) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 163 51 48 21 214 3 26 cML_o3 rIL_o3 676 25 0 8055612 327486372 = (8055612, 327486372) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 163 51 48 21 214 3 = (8055612, 327486372) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 3051 3215 1 ⟨120, 163, 51, 48, 21, 3, 40484⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=128, D=174, w=54, t=54, u=22, g=4, A=31457
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749, 753, 756, 758]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754]
private theorem hMF_o4 : cFastB 54 54 22 228 54 54 = 759 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 759 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 54 54 22 228 (nmin (174 + 1) 54) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 759 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 174 54 54 22 = (112332, 11238260, 3866852) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 128 54 54 22 80 95 0 = 670120 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 128 54 54 22 80 15 670120 = 4128650 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 128 54 54 22 15 0 4128650 = 4208550 := by decide +kernel
private theorem hTR_o4 : triRankFastB 128 174 54 54 22 = 4208550 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 40 242 0 0 = (907151, 7272018) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 40 202 907151 7272018 = (4612764, 67610811) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 40 162 4612764 67610811 = (7635440, 209938324) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 40 122 7635440 209938324 = (9446260, 365729584) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 40 82 9446260 365729584 = (10075755, 442831859) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 40 42 10075755 442831859 = (10097652, 446209555) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 40 2 10097652 446209555 = (10097652, 446209555) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 174 54 54 22 228 4 27 cML_o4 rIL_o4 759 2 0 10097652 446209555 = (10097652, 446209555) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 174 54 54 22 228 4 = (10097652, 446209555) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 54 + 228 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 3051 3215 1 ⟨128, 174, 54, 54, 22, 4, 31457⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=138, D=188, w=58, t=55, u=25, g=5, A=47503
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855]
private theorem hMF_o5 : cFastB 58 55 25 246 55 58 = 878 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 878 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 58 55 25 246 (nmin (188 + 1) 55) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 878 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 188 58 55 25 = (140646, 15181704, 5221429) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 138 58 55 25 80 109 0 = 695920 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 138 58 55 25 80 29 695920 = 5147984 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 138 58 55 25 29 0 5147984 = 5672794 := by decide +kernel
private theorem hTR_o5 : triRankFastB 138 188 58 55 25 = 5672794 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 264 0 0 = (984501, 8873226) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 224 984501 8873226 = (5476471, 81416365) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 184 5476471 81416365 = (9478160, 261829193) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 144 9478160 261829193 = (12081360, 480951313) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 104 12081360 480951313 = (13284265, 627755557) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 64 13284265 627755557 = (13438329, 651595652) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 24 13438329 651595652 = (13438329, 651595652) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 24 0 13438329 651595652 = (13438329, 651595652) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 188 58 55 25 246 5 = (13438329, 651595652) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 58 + 246 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 3051 3215 1 ⟨138, 188, 58, 55, 25, 5, 47503⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=146, D=198, w=61, t=61, u=26, g=6, A=35605
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961]
private theorem hMF_o6 : cFastB 61 61 26 259 61 61 = 972 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 61 61 26 259 (nmin (198 + 1) 61) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 972 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 198 61 61 26 = (163782, 18630162, 6408648) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 146 61 61 26 80 119 0 = 746798 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 146 61 61 26 80 39 746798 = 5811551 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 146 61 61 26 39 0 5811551 = 7022703 := by decide +kernel
private theorem hTR_o6 : triRankFastB 146 198 61 61 26 = 7022703 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 280 0 0 = (1038051, 10391778) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 240 1038051 10391778 = (6095009, 93664018) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 200 6095009 93664018 = (10902424, 304556238) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 160 10902424 304556238 = (14167664, 575262598) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 120 14167664 575262598 = (15877960, 782965771) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 80 15877960 782965771 = (16240910, 839594284) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 40 16240910 839594284 = (16241103, 839631510) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 198 61 61 26 259 6 31 cML_o6 rIL_o6 972 40 0 16241103 839631510 = (16241103, 839631510) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 198 61 61 26 259 6 = (16241103, 839631510) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 61 + 259 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 3051 3215 1 ⟨146, 198, 61, 61, 26, 6, 35605⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=152, D=206, w=65, t=65, u=28, g=7, A=30448
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 724, 751, 777, 802, 826, 849, 871, 892, 912, 931, 949, 966, 982, 997, 1011, 1024, 1036, 1047, 1057, 1066, 1074, 1081, 1087, 1092, 1096, 1099, 1101]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072]
private theorem hMF_o7 : cFastB 65 65 28 271 65 65 = 1102 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1102 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 65 65 28 271 (nmin (206 + 1) 65) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1102 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 206 65 65 28 = (192299, 22826828, 8023778) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 152 65 65 28 80 127 0 = 831750 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 152 65 65 28 80 47 831750 = 6532171 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 152 65 65 28 47 0 6532171 = 8553486 := by decide +kernel
private theorem hTR_o7 : triRankFastB 152 206 65 65 28 = 8553486 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 296 0 0 = (1079701, 11886852) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 256 1079701 11886852 = (6715707, 105604370) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 216 6715707 105604370 = (12528172, 348581662) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 176 12528172 348581662 = (16604332, 677063202) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 136 16604332 677063202 = (18917292, 953431142) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 96 18917292 953431142 = (19591302, 1058282303) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 56 19591302 1058282303 = (19602946, 1060485416) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 40 16 19602946 1060485416 = (19602946, 1060485416) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 206 65 65 28 271 7 33 cML_o7 rIL_o7 1102 16 0 19602946 1060485416 = (19602946, 1060485416) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 206 65 65 28 271 7 = (19602946, 1060485416) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 65 + 271 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 3051 3215 1 ⟨152, 206, 65, 65, 28, 7, 30448⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=162, D=221, w=69, t=69, u=29, g=8, A=25705
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 824, 852, 879, 905, 930, 954, 977, 999, 1020, 1040, 1059, 1077, 1094, 1110, 1125, 1139, 1152, 1164, 1175, 1185, 1194, 1202, 1209, 1215, 1220, 1224, 1227, 1229]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224]
private theorem hMF_o8 : cFastB 69 69 29 290 69 69 = 1230 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1230 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 69 69 29 290 (nmin (221 + 1) 69) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1230 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 221 69 69 29 = (230625, 29330170, 10193465) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 162 69 69 29 80 142 0 = 815349 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 162 69 69 29 80 62 815349 = 6848560 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 162 69 69 29 62 0 6848560 = 10853514 := by decide +kernel
private theorem hTR_o8 : triRankFastB 162 221 69 69 29 = 10853514 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 319 0 0 = (1163001, 13963899) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 279 1163001 13963899 = (7567000, 122874904) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 239 7567000 122874904 = (14790787, 412065810) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 199 14790787 412065810 = (20095387, 828400310) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 159 20095387 828400310 = (23431987, 1221382810) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 119 23431987 1221382810 = (24828957, 1438536169) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 79 24828957 1438536169 = (24964987, 1464220883) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 40 39 24964987 1464220883 = (24964987, 1464220883) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 221 69 69 29 290 8 35 cML_o8 rIL_o8 1230 39 0 24964987 1464220883 = (24964987, 1464220883) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 221 69 69 29 290 8 = (24964987, 1464220883) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 69 + 290 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 3051 3215 1 ⟨162, 221, 69, 69, 29, 8, 25705⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=62
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 3051 3215 2 ⟨36, 49, 14, 14, 6, 1, 62⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=92, D=125, w=39, t=38, u=16, g=13, A=139
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403]
private theorem hMF_h1 : cFastB 39 38 16 164 38 39 = 407 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 407 = 20 := by decide +kernel
private theorem hML_h1 : buildCMid 39 38 16 164 (nmin (125 + 1) 38) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 407 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 125 39 38 16 = (43365, 3117602, 1075291) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 92 39 38 16 80 46 0 = 510855 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 92 39 38 16 46 0 510855 = 1171193 := by decide +kernel
private theorem hTR_h1 : triRankFastB 92 125 39 38 16 = 1171193 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 125 39 38 16 164 13 20 cML_h1 rIL_h1 407 40 163 0 0 = (558597, 9549727) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 125 39 38 16 164 13 20 cML_h1 rIL_h1 407 40 123 558597 9549727 = (1665469, 50361804) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 125 39 38 16 164 13 20 cML_h1 rIL_h1 407 40 83 1665469 50361804 = (2121785, 84317831) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 125 39 38 16 164 13 20 cML_h1 rIL_h1 407 40 43 2121785 84317831 = (2141862, 86440008) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 125 39 38 16 164 13 20 cML_h1 rIL_h1 407 40 3 2141862 86440008 = (2141862, 86440008) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 125 39 38 16 164 13 20 cML_h1 rIL_h1 407 3 0 2141862 86440008 = (2141862, 86440008) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 125 39 38 16 164 13 = (2141862, 86440008) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 39 + 164 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 3051 3215 2 ⟨92, 125, 39, 38, 16, 13, 139⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
