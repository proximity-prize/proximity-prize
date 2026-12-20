import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet9 : Device := ⟨⟨151, 208, 57, 53, 20, 53, 714⟩, 20000000, 20⟩

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 525, 546, 567, 588, 608, 627, 645, 662, 678, 693, 707, 720, 732, 743, 753, 762, 770, 777, 783]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776]
private theorem hMF_z9 : cFastB 57 53 20 265 53 57 = 788 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 788 = 28 := by decide +kernel
private theorem hML_z9 : buildCMid 57 53 20 265 (nmin (208 + 1) 53) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 20 788 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 282 0 0 = (1014251, 24353936) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 242 1014251 24353936 = (5212998, 169008246) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 202 5212998 169008246 = (8681678, 411674026) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 162 8681678 411674026 = (10889558, 653403806) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 122 10889558 653403806 = (11837934, 793536721) := by decide +kernel
private theorem hPK_z9_5 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 82 11837934 793536721 = (11902272, 805207850) := by decide +kernel
private theorem hPK_z9_6 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 42 11902272 805207850 = (11902272, 805207850) := by decide +kernel
private theorem hPK_z9_7 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 40 2 11902272 805207850 = (11902272, 805207850) := by decide +kernel
private theorem hPK_z9_8 : pluckerChunk 208 57 53 20 265 20 28 cML_z9 rIL_z9 788 2 0 11902272 805207850 = (11902272, 805207850) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 208 57 53 20 265 20 = (11902272, 805207850) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 57 + 265 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_7]
  exact hPK_z9_8
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 525, 546, 567, 588, 608, 627, 645, 662, 678, 693, 707, 720, 732, 743, 753, 762, 770, 777, 783]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem hMF_v9 : cFastB 57 53 20 265 53 57 = 788 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 788 = 28 := by decide +kernel
private theorem hML_v9 : buildCMid 57 53 20 265 (nmin (208 + 1) 53) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 53 788 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 208 57 53 20 = (142499, 16767497, 5056077) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 151 57 53 20 80 129 0 = 460131 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 151 57 53 20 80 49 460131 = 4417503 := by decide +kernel
private theorem hTR_v9_2 : triRankChunk 151 57 53 20 49 0 4417503 = 6336620 := by decide +kernel
private theorem hTR_v9 : triRankFastB 151 208 57 53 20 = 6336620 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_1]
  exact hTR_v9_2
private theorem hPK_v9_0 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 282 0 0 = (817901, 46637582) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 242 817901 46637582 = (4069957, 266547000) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 202 4069957 266547000 = (6484597, 515460060) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 162 6484597 515460060 = (7638476, 679118986) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 122 7638476 679118986 = (7770069, 702236186) := by decide +kernel
private theorem hPK_v9_5 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 82 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem hPK_v9_6 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 42 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem hPK_v9_7 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 40 2 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem hPK_v9_8 : pluckerChunk 208 57 53 20 265 53 28 cML_v9 rIL_v9 788 2 0 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 208 57 53 20 265 53 = (7770069, 702236186) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 57 + 265 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_7]
  exact hPK_v9_8

theorem entry9_3201 : proved 3201 3322 sheet9 := by
  change skewCheck 3201 3322 20000000 20 ⟨151, 208, 57, 53, 20, 53, 714⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

def sheet25 : Device := ⟨⟨115, 157, 47, 47, 19, 66, 318⟩, 559, 1⟩

private def cML_z25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_z25 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_z25 : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem hsB_z25 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem hML_z25 : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_z25 := by decide +kernel
private theorem hRL_z25 : buildRInf 1 580 200 1 = rIL_z25 := by decide +kernel
private theorem hPK_z25_0 : pluckerChunk 157 47 47 19 204 1 24 cML_z25 rIL_z25 580 40 211 0 0 = (823851, 4136319) := by decide +kernel
private theorem hPK_z25_1 : pluckerChunk 157 47 47 19 204 1 24 cML_z25 rIL_z25 580 40 171 823851 4136319 = (3533722, 44186900) := by decide +kernel
private theorem hPK_z25_2 : pluckerChunk 157 47 47 19 204 1 24 cML_z25 rIL_z25 580 40 131 3533722 44186900 = (5513582, 138188377) := by decide +kernel
private theorem hPK_z25_3 : pluckerChunk 157 47 47 19 204 1 24 cML_z25 rIL_z25 580 40 91 5513582 138188377 = (6565917, 228642212) := by decide +kernel
private theorem hPK_z25_4 : pluckerChunk 157 47 47 19 204 1 24 cML_z25 rIL_z25 580 40 51 6565917 228642212 = (6788727, 255288985) := by decide +kernel
private theorem hPK_z25_5 : pluckerChunk 157 47 47 19 204 1 24 cML_z25 rIL_z25 580 40 11 6788727 255288985 = (6788734, 255290075) := by decide +kernel
private theorem hPK_z25_6 : pluckerChunk 157 47 47 19 204 1 24 cML_z25 rIL_z25 580 11 0 6788734 255290075 = (6788734, 255290075) := by decide +kernel
private theorem hPK_z25 : pluckerUGFast 157 47 47 19 204 1 = (6788734, 255290075) := by
  apply pluckerUGFast_of_chunk hMF_z25 hsB_z25 hML_z25 hRL_z25
  rw [show 47 + 204 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_5]
  exact hPK_z25_6
private def cML_v25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_v25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem hMF_v25 : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem hsB_v25 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem hML_v25 : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_v25 := by decide +kernel
private theorem hRL_v25 : buildRInf 66 580 200 1 = rIL_v25 := by decide +kernel
private theorem hTS_v25 : triStatsFast 157 47 47 19 = (78010, 7010460, 2335560) := by decide +kernel
private theorem hTR_v25_0 : triRankChunk 115 47 47 19 80 78 0 = 552528 := by decide +kernel
private theorem hTR_v25_1 : triRankChunk 115 47 47 19 78 0 552528 = 2629449 := by decide +kernel
private theorem hTR_v25 : triRankFastB 115 157 47 47 19 = 2629449 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_v25_0]
  exact hTR_v25_1
private theorem hPK_v25_0 : pluckerChunk 157 47 47 19 204 66 24 cML_v25 rIL_v25 580 40 211 0 0 = (437101, 30624599) := by decide +kernel
private theorem hPK_v25_1 : pluckerChunk 157 47 47 19 204 66 24 cML_v25 rIL_v25 580 40 171 437101 30624599 = (1544850, 123729731) := by decide +kernel
private theorem hPK_v25_2 : pluckerChunk 157 47 47 19 204 66 24 cML_v25 rIL_v25 580 40 131 1544850 123729731 = (1810207, 154921870) := by decide +kernel
private theorem hPK_v25_3 : pluckerChunk 157 47 47 19 204 66 24 cML_v25 rIL_v25 580 40 91 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem hPK_v25_4 : pluckerChunk 157 47 47 19 204 66 24 cML_v25 rIL_v25 580 40 51 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem hPK_v25_5 : pluckerChunk 157 47 47 19 204 66 24 cML_v25 rIL_v25 580 40 11 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem hPK_v25_6 : pluckerChunk 157 47 47 19 204 66 24 cML_v25 rIL_v25 580 11 0 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem hPK_v25 : pluckerUGFast 157 47 47 19 204 66 = (1810207, 154921870) := by
  apply pluckerUGFast_of_chunk hMF_v25 hsB_v25 hML_v25 hRL_v25
  rw [show 47 + 204 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_5]
  exact hPK_v25_6

theorem entry25_2901 : proved 2901 3322 sheet25 := by
  change skewCheck 2901 3322 559 1 ⟨115, 157, 47, 47, 19, 66, 318⟩ = true
  exact skewCheck_of_vals hTS_v25 hTR_v25 hPK_z25 hPK_v25 (by decide +kernel)


theorem entry25_3001 : proved 3001 3322 sheet25 := by
  change skewCheck 3001 3322 559 1 ⟨115, 157, 47, 47, 19, 66, 318⟩ = true
  exact skewCheck_of_vals hTS_v25 hTR_v25 hPK_z25 hPK_v25 (by decide +kernel)


theorem entry25_3201 : proved 3201 3322 sheet25 := by
  change skewCheck 3201 3322 559 1 ⟨115, 157, 47, 47, 19, 66, 318⟩ = true
  exact skewCheck_of_vals hTS_v25 hTR_v25 hPK_z25 hPK_v25 (by decide +kernel)

def sheet41 : Device := ⟨⟨89, 122, 35, 35, 12, 12, 145⟩, 8500000, 12⟩

private def cML_z41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_z41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_z41 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem hsB_z41 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_z41 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_z41 := by decide +kernel
private theorem hRL_z41 : buildRInf 12 312 200 1 = rIL_z41 := by decide +kernel
private theorem hPK_z41_0 : pluckerChunk 122 35 35 12 157 12 17 cML_z41 rIL_z41 312 40 152 0 0 = (508658, 8519045) := by decide +kernel
private theorem hPK_z41_1 : pluckerChunk 122 35 35 12 157 12 17 cML_z41 rIL_z41 312 40 112 508658 8519045 = (1306323, 40246887) := by decide +kernel
private theorem hPK_z41_2 : pluckerChunk 122 35 35 12 157 12 17 cML_z41 rIL_z41 312 40 72 1306323 40246887 = (1605428, 63212016) := by decide +kernel
private theorem hPK_z41_3 : pluckerChunk 122 35 35 12 157 12 17 cML_z41 rIL_z41 312 40 32 1605428 63212016 = (1611314, 63849041) := by decide +kernel
private theorem hPK_z41_4 : pluckerChunk 122 35 35 12 157 12 17 cML_z41 rIL_z41 312 32 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem hPK_z41 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk hMF_z41 hsB_z41 hML_z41 hRL_z41
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_3]
  exact hPK_z41_4
private def cML_v41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_v41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_v41 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem hsB_v41 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_v41 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_v41 := by decide +kernel
private theorem hRL_v41 : buildRInf 12 312 200 1 = rIL_v41 := by decide +kernel
private theorem hTS_v41 : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem hTR_v41_0 : triRankChunk 89 35 35 12 80 43 0 = 382277 := by decide +kernel
private theorem hTR_v41_1 : triRankChunk 89 35 35 12 43 0 382277 = 863329 := by decide +kernel
private theorem hTR_v41 : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v41_0]
  exact hTR_v41_1
private theorem hPK_v41_0 : pluckerChunk 122 35 35 12 157 12 17 cML_v41 rIL_v41 312 40 152 0 0 = (508658, 8519045) := by decide +kernel
private theorem hPK_v41_1 : pluckerChunk 122 35 35 12 157 12 17 cML_v41 rIL_v41 312 40 112 508658 8519045 = (1306323, 40246887) := by decide +kernel
private theorem hPK_v41_2 : pluckerChunk 122 35 35 12 157 12 17 cML_v41 rIL_v41 312 40 72 1306323 40246887 = (1605428, 63212016) := by decide +kernel
private theorem hPK_v41_3 : pluckerChunk 122 35 35 12 157 12 17 cML_v41 rIL_v41 312 40 32 1605428 63212016 = (1611314, 63849041) := by decide +kernel
private theorem hPK_v41_4 : pluckerChunk 122 35 35 12 157 12 17 cML_v41 rIL_v41 312 32 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem hPK_v41 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk hMF_v41 hsB_v41 hML_v41 hRL_v41
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_3]
  exact hPK_v41_4

theorem entry41_2901 : proved 2901 3322 sheet41 := by
  change skewCheck 2901 3322 8500000 12 ⟨89, 122, 35, 35, 12, 12, 145⟩ = true
  exact skewCheck_of_vals hTS_v41 hTR_v41 hPK_z41 hPK_v41 (by decide +kernel)

def sheet57 : Device := ⟨⟨72, 99, 29, 29, 10, 5, 116⟩, 25000, 10⟩

private def cML_z57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_z57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_z57 : cFastB 29 29 10 128 29 29 = 220 := by decide +kernel
private theorem hsB_z57 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_z57 : buildCMid 29 29 10 128 (nmin (99 + 1) 29) 0 = cML_z57 := by decide +kernel
private theorem hRL_z57 : buildRInf 10 220 200 1 = rIL_z57 := by decide +kernel
private theorem hPK_z57_0 : pluckerChunk 99 29 29 10 128 10 14 cML_z57 rIL_z57 220 40 117 0 0 = (336572, 5443981) := by decide +kernel
private theorem hPK_z57_1 : pluckerChunk 99 29 29 10 128 10 14 cML_z57 rIL_z57 220 40 77 336572 5443981 = (694572, 20422781) := by decide +kernel
private theorem hPK_z57_2 : pluckerChunk 99 29 29 10 128 10 14 cML_z57 rIL_z57 220 40 37 694572 20422781 = (743667, 24024100) := by decide +kernel
private theorem hPK_z57_3 : pluckerChunk 99 29 29 10 128 10 14 cML_z57 rIL_z57 220 37 0 743667 24024100 = (743667, 24024100) := by decide +kernel
private theorem hPK_z57 : pluckerUGFast 99 29 29 10 128 10 = (743667, 24024100) := by
  apply pluckerUGFast_of_chunk hMF_z57 hsB_z57 hML_z57 hRL_z57
  rw [show 29 + 128 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_0]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_1]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_2]
  exact hPK_z57_3
private def cML_v57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_v57 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem hMF_v57 : cFastB 29 29 10 128 29 29 = 220 := by decide +kernel
private theorem hsB_v57 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_v57 : buildCMid 29 29 10 128 (nmin (99 + 1) 29) 0 = cML_v57 := by decide +kernel
private theorem hRL_v57 : buildRInf 5 220 200 1 = rIL_v57 := by decide +kernel
private theorem hTS_v57 : triStatsFast 99 29 29 10 = (18810, 1062710, 338470) := by decide +kernel
private theorem hTR_v57_0 : triRankChunk 72 29 29 10 80 20 0 = 317129 := by decide +kernel
private theorem hTR_v57_1 : triRankChunk 72 29 29 10 20 0 317129 = 396989 := by decide +kernel
private theorem hTR_v57 : triRankFastB 72 99 29 29 10 = 396989 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_v57_0]
  exact hTR_v57_1
private theorem hPK_v57_0 : pluckerChunk 99 29 29 10 128 5 14 cML_v57 rIL_v57 220 40 117 0 0 = (362299, 3911295) := by decide +kernel
private theorem hPK_v57_1 : pluckerChunk 99 29 29 10 128 5 14 cML_v57 rIL_v57 220 40 77 362299 3911295 = (778425, 18700416) := by decide +kernel
private theorem hPK_v57_2 : pluckerChunk 99 29 29 10 128 5 14 cML_v57 rIL_v57 220 40 37 778425 18700416 = (863590, 24531035) := by decide +kernel
private theorem hPK_v57_3 : pluckerChunk 99 29 29 10 128 5 14 cML_v57 rIL_v57 220 37 0 863590 24531035 = (863590, 24531035) := by decide +kernel
private theorem hPK_v57 : pluckerUGFast 99 29 29 10 128 5 = (863590, 24531035) := by
  apply pluckerUGFast_of_chunk hMF_v57 hsB_v57 hML_v57 hRL_v57
  rw [show 29 + 128 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_0]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_1]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_2]
  exact hPK_v57_3

theorem entry57_2601 : proved 2601 2900 sheet57 := by
  change skewCheck 2601 2900 25000 10 ⟨72, 99, 29, 29, 10, 5, 116⟩ = true
  exact skewCheck_of_vals hTS_v57 hTR_v57 hPK_z57 hPK_v57 (by decide +kernel)

def sheet73 : Device := ⟨⟨56, 76, 23, 23, 9, 1, 126⟩, 25000, 7⟩

private def cML_z73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_z73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141]
private theorem hMF_z73 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem hsB_z73 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_z73 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_z73 := by decide +kernel
private theorem hRL_z73 : buildRInf 7 150 200 1 = rIL_z73 := by decide +kernel
private theorem hPK_z73_0 : pluckerChunk 76 23 23 9 99 7 12 cML_z73 rIL_z73 150 40 82 0 0 = (192539, 2846912) := by decide +kernel
private theorem hPK_z73_1 : pluckerChunk 76 23 23 9 99 7 12 cML_z73 rIL_z73 150 40 42 192539 2846912 = (306529, 7417285) := by decide +kernel
private theorem hPK_z73_2 : pluckerChunk 76 23 23 9 99 7 12 cML_z73 rIL_z73 150 40 2 306529 7417285 = (306765, 7433993) := by decide +kernel
private theorem hPK_z73_3 : pluckerChunk 76 23 23 9 99 7 12 cML_z73 rIL_z73 150 2 0 306765 7433993 = (306765, 7433993) := by decide +kernel
private theorem hPK_z73 : pluckerUGFast 76 23 23 9 99 7 = (306765, 7433993) := by
  apply pluckerUGFast_of_chunk hMF_z73 hsB_z73 hML_z73 hRL_z73
  rw [show 23 + 99 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z73_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z73_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z73_2]
  exact hPK_z73_3
private def cML_v73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_v73 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_v73 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem hsB_v73 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_v73 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_v73 := by decide +kernel
private theorem hRL_v73 : buildRInf 1 150 200 1 = rIL_v73 := by decide +kernel
private theorem hTS_v73 : triStatsFast 76 23 23 9 = (9825, 427825, 142355) := by decide +kernel
private theorem hTR_v73_0 : triRankChunk 56 23 23 9 77 0 0 = 163596 := by decide +kernel
private theorem hTR_v73 : triRankFastB 56 76 23 23 9 = 163596 := by
  apply triRankFastB_of_chunk
  exact hTR_v73_0
private theorem hPK_v73_0 : pluckerChunk 76 23 23 9 99 1 12 cML_v73 rIL_v73 150 40 82 0 0 = (221471, 1644083) := by decide +kernel
private theorem hPK_v73_1 : pluckerChunk 76 23 23 9 99 1 12 cML_v73 rIL_v73 150 40 42 221471 1644083 = (394260, 7176662) := by decide +kernel
private theorem hPK_v73_2 : pluckerChunk 76 23 23 9 99 1 12 cML_v73 rIL_v73 150 40 2 394260 7176662 = (402300, 7667098) := by decide +kernel
private theorem hPK_v73_3 : pluckerChunk 76 23 23 9 99 1 12 cML_v73 rIL_v73 150 2 0 402300 7667098 = (402300, 7667098) := by decide +kernel
private theorem hPK_v73 : pluckerUGFast 76 23 23 9 99 1 = (402300, 7667098) := by
  apply pluckerUGFast_of_chunk hMF_v73 hsB_v73 hML_v73 hRL_v73
  rw [show 23 + 99 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v73_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v73_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v73_2]
  exact hPK_v73_3

theorem entry73_2031 : proved 2031 2600 sheet73 := by
  change skewCheck 2031 2600 25000 7 ⟨56, 76, 23, 23, 9, 1, 126⟩ = true
  exact skewCheck_of_vals hTS_v73 hTR_v73 hPK_z73 hPK_v73 (by decide +kernel)

def sheet89 : Device := ⟨⟨48, 66, 18, 18, 5, 1, 141⟩, 25000, 5⟩

private def cML_z89 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_z89 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z89 : cFastB 18 18 5 84 18 18 = 84 := by decide +kernel
private theorem hsB_z89 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z89 : buildCMid 18 18 5 84 (nmin (66 + 1) 18) 0 = cML_z89 := by decide +kernel
private theorem hRL_z89 : buildRInf 5 84 200 1 = rIL_z89 := by decide +kernel
private theorem hPK_z89_0 : pluckerChunk 66 18 18 5 84 5 9 cML_z89 rIL_z89 84 40 62 0 0 = (103752, 1522273) := by decide +kernel
private theorem hPK_z89_1 : pluckerChunk 66 18 18 5 84 5 9 cML_z89 rIL_z89 84 40 22 103752 1522273 = (137912, 2876355) := by decide +kernel
private theorem hPK_z89_2 : pluckerChunk 66 18 18 5 84 5 9 cML_z89 rIL_z89 84 22 0 137912 2876355 = (137912, 2876355) := by decide +kernel
private theorem hPK_z89 : pluckerUGFast 66 18 18 5 84 5 = (137912, 2876355) := by
  apply pluckerUGFast_of_chunk hMF_z89 hsB_z89 hML_z89 hRL_z89
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z89_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z89_1]
  exact hPK_z89_2
private def cML_v89 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_v89 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_v89 : cFastB 18 18 5 84 18 18 = 84 := by decide +kernel
private theorem hsB_v89 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v89 : buildCMid 18 18 5 84 (nmin (66 + 1) 18) 0 = cML_v89 := by decide +kernel
private theorem hRL_v89 : buildRInf 1 84 200 1 = rIL_v89 := by decide +kernel
private theorem hTS_v89 : triStatsFast 66 18 18 5 = (4872, 181895, 52388) := by decide +kernel
private theorem hTR_v89_0 : triRankChunk 48 18 18 5 67 0 0 = 69930 := by decide +kernel
private theorem hTR_v89 : triRankFastB 48 66 18 18 5 = 69930 := by
  apply triRankFastB_of_chunk
  exact hTR_v89_0
private theorem hPK_v89_0 : pluckerChunk 66 18 18 5 84 1 9 cML_v89 rIL_v89 84 40 62 0 0 = (117022, 1122703) := by decide +kernel
private theorem hPK_v89_1 : pluckerChunk 66 18 18 5 84 1 9 cML_v89 rIL_v89 84 40 22 117022 1122703 = (168621, 2937339) := by decide +kernel
private theorem hPK_v89_2 : pluckerChunk 66 18 18 5 84 1 9 cML_v89 rIL_v89 84 22 0 168621 2937339 = (168621, 2937339) := by decide +kernel
private theorem hPK_v89 : pluckerUGFast 66 18 18 5 84 1 = (168621, 2937339) := by
  apply pluckerUGFast_of_chunk hMF_v89 hsB_v89 hML_v89 hRL_v89
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v89_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v89_1]
  exact hPK_v89_2

theorem entry89_2901 : proved 2901 3322 sheet89 := by
  change skewCheck 2901 3322 25000 5 ⟨48, 66, 18, 18, 5, 1, 141⟩ = true
  exact skewCheck_of_vals hTS_v89 hTR_v89 hPK_z89 hPK_v89 (by decide +kernel)

def sheet105 : Device := ⟨⟨40, 55, 14, 14, 6, 1, 171⟩, 25000, 4⟩

private def cML_z105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_z105 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60]
private theorem hMF_z105 : cFastB 14 14 6 69 14 14 = 63 := by decide +kernel
private theorem hsB_z105 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_z105 : buildCMid 14 14 6 69 (nmin (55 + 1) 14) 0 = cML_z105 := by decide +kernel
private theorem hRL_z105 : buildRInf 4 63 200 1 = rIL_z105 := by decide +kernel
private theorem hPK_z105_0 : pluckerChunk 55 14 14 6 69 4 7 cML_z105 rIL_z105 63 40 43 0 0 = (63806, 919782) := by decide +kernel
private theorem hPK_z105_1 : pluckerChunk 55 14 14 6 69 4 7 cML_z105 rIL_z105 63 40 3 63806 919782 = (73594, 1290099) := by decide +kernel
private theorem hPK_z105_2 : pluckerChunk 55 14 14 6 69 4 7 cML_z105 rIL_z105 63 3 0 73594 1290099 = (73594, 1290099) := by decide +kernel
private theorem hPK_z105 : pluckerUGFast 55 14 14 6 69 4 = (73594, 1290099) := by
  apply pluckerUGFast_of_chunk hMF_z105 hsB_z105 hML_z105 hRL_z105
  rw [show 14 + 69 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z105_0]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z105_1]
  exact hPK_z105_2
private def cML_v105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_v105 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v105 : cFastB 14 14 6 69 14 14 = 63 := by decide +kernel
private theorem hsB_v105 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_v105 : buildCMid 14 14 6 69 (nmin (55 + 1) 14) 0 = cML_v105 := by decide +kernel
private theorem hRL_v105 : buildRInf 1 63 200 1 = rIL_v105 := by decide +kernel
private theorem hTS_v105 : triStatsFast 55 14 14 6 = (3087, 95361, 27454) := by decide +kernel
private theorem hTR_v105_0 : triRankChunk 40 14 14 6 56 0 0 = 37331 := by decide +kernel
private theorem hTR_v105 : triRankFastB 40 55 14 14 6 = 37331 := by
  apply triRankFastB_of_chunk
  exact hTR_v105_0
private theorem hPK_v105_0 : pluckerChunk 55 14 14 6 69 1 7 cML_v105 rIL_v105 63 40 43 0 0 = (72160, 763841) := by decide +kernel
private theorem hPK_v105_1 : pluckerChunk 55 14 14 6 69 1 7 cML_v105 rIL_v105 63 40 3 72160 763841 = (88134, 1314101) := by decide +kernel
private theorem hPK_v105_2 : pluckerChunk 55 14 14 6 69 1 7 cML_v105 rIL_v105 63 3 0 88134 1314101 = (88134, 1314101) := by decide +kernel
private theorem hPK_v105 : pluckerUGFast 55 14 14 6 69 1 = (88134, 1314101) := by
  apply pluckerUGFast_of_chunk hMF_v105 hsB_v105 hML_v105 hRL_v105
  rw [show 14 + 69 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v105_0]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v105_1]
  exact hPK_v105_2

theorem entry105_3001 : proved 3001 3322 sheet105 := by
  change skewCheck 3001 3322 25000 4 ⟨40, 55, 14, 14, 6, 1, 171⟩ = true
  exact skewCheck_of_vals hTS_v105 hTR_v105 hPK_z105 hPK_v105 (by decide +kernel)

def sheet121 : Device := ⟨⟨28, 38, 11, 11, 4, 1, 201⟩, 187, 0⟩

private def cML_z121 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z121 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z121 : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem hsB_z121 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z121 : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_z121 := by decide +kernel
private theorem hRL_z121 : buildRInf 0 40 200 1 = rIL_z121 := by decide +kernel
private theorem hPK_z121_0 : pluckerChunk 38 11 11 4 49 0 6 cML_z121 rIL_z121 40 40 20 0 0 = (28198, 251023) := by decide +kernel
private theorem hPK_z121_1 : pluckerChunk 38 11 11 4 49 0 6 cML_z121 rIL_z121 40 20 0 28198 251023 = (28968, 274452) := by decide +kernel
private theorem hPK_z121 : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk hMF_z121 hsB_z121 hML_z121 hRL_z121
  rw [show 11 + 49 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z121_0]
  exact hPK_z121_1
private def cML_v121 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v121 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem hMF_v121 : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem hsB_v121 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v121 : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_v121 := by decide +kernel
private theorem hRL_v121 : buildRInf 1 40 200 1 = rIL_v121 := by decide +kernel
private theorem hTS_v121 : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel
private theorem hTR_v121_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
private theorem hTR_v121 : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact hTR_v121_0
private theorem hPK_v121_0 : pluckerChunk 38 11 11 4 49 1 6 cML_v121 rIL_v121 40 40 20 0 0 = (25670, 261439) := by decide +kernel
private theorem hPK_v121_1 : pluckerChunk 38 11 11 4 49 1 6 cML_v121 rIL_v121 40 20 0 25670 261439 = (26010, 272404) := by decide +kernel
private theorem hPK_v121 : pluckerUGFast 38 11 11 4 49 1 = (26010, 272404) := by
  apply pluckerUGFast_of_chunk hMF_v121 hsB_v121 hML_v121 hRL_v121
  rw [show 11 + 49 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v121_0]
  exact hPK_v121_1

theorem entry121_3201 : proved 3201 3322 sheet121 := by
  change skewCheck 3201 3322 187 0 ⟨28, 38, 11, 11, 4, 1, 201⟩ = true
  exact skewCheck_of_vals hTS_v121 hTR_v121 hPK_z121 hPK_v121 (by decide +kernel)


end Koala7039.Projection.Cases
