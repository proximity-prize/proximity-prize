import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device1 : Device := ⟨⟨134, 183, 55, 55, 24, 31, 354⟩, 25000000, 24⟩

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781]
private theorem hMF_z1 : cFastB 55 55 24 238 55 55 = 800 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_z1 : buildCMid 55 55 24 238 (nmin (183 + 1) 55) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 24 800 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 40 253 0 0 = (841701, 23584209) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 40 213 841701 23584209 = (4286819, 156663806) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 40 173 4286819 156663806 = (6875579, 349319246) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 40 133 6875579 349319246 = (8184339, 497555234) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 40 93 8184339 497555234 = (8383657, 526882560) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 40 53 8383657 526882560 = (8383657, 526882560) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 40 13 8383657 526882560 = (8383657, 526882560) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 183 55 55 24 238 24 28 cML_z1 rIL_z1 800 13 0 8383657 526882560 = (8383657, 526882560) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 183 55 55 24 238 24 = (8383657, 526882560) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 55 + 238 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem hMF_v1 : cFastB 55 55 24 238 55 55 = 800 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_v1 : buildCMid 55 55 24 238 (nmin (183 + 1) 55) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 31 800 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 183 55 55 24 = (125200, 13122400, 4428700) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 134 55 55 24 80 104 0 = 635475 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 134 55 55 24 80 24 635475 = 4601111 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 134 55 55 24 24 0 4601111 = 4904661 := by decide +kernel
private theorem hTR_v1 : triRankFastB 134 183 55 55 24 = 4904661 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 40 253 0 0 = (800051, 28019493) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 40 213 800051 28019493 = (4039447, 176002713) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 40 173 4039447 176002713 = (6400087, 368276633) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 40 133 6400087 368276633 = (7480983, 497912173) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 40 93 7480983 497912173 = (7580247, 513121071) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 40 53 7580247 513121071 = (7580247, 513121071) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 40 13 7580247 513121071 = (7580247, 513121071) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 183 55 55 24 238 31 28 cML_v1 rIL_v1 800 13 0 7580247 513121071 = (7580247, 513121071) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 183 55 55 24 238 31 = (7580247, 513121071) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 55 + 238 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem checked1_1761 : proved 1761 2030 device1 := by
  change skewCheck 1761 2030 25000000 24 ⟨134, 183, 55, 55, 24, 31, 354⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

def device10 : Device := ⟨⟨91, 125, 37, 37, 14, 10, 197⟩, 8500000, 14⟩

private def cML_z10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_z10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_z10 : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem hsB_z10 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_z10 : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_z10 := by decide +kernel
private theorem hRL_z10 : buildRInf 14 360 200 1 = rIL_z10 := by decide +kernel
private theorem hPK_z10_0 : pluckerChunk 125 37 37 14 162 14 18 cML_z10 rIL_z10 360 40 159 0 0 = (539705, 9891777) := by decide +kernel
private theorem hPK_z10_1 : pluckerChunk 125 37 37 14 162 14 18 cML_z10 rIL_z10 360 40 119 539705 9891777 = (1487474, 47747086) := by decide +kernel
private theorem hPK_z10_2 : pluckerChunk 125 37 37 14 162 14 18 cML_z10 rIL_z10 360 40 79 1487474 47747086 = (1859684, 76501732) := by decide +kernel
private theorem hPK_z10_3 : pluckerChunk 125 37 37 14 162 14 18 cML_z10 rIL_z10 360 40 39 1859684 76501732 = (1870604, 77687971) := by decide +kernel
private theorem hPK_z10_4 : pluckerChunk 125 37 37 14 162 14 18 cML_z10 rIL_z10 360 39 0 1870604 77687971 = (1870604, 77687971) := by decide +kernel
private theorem hPK_z10 : pluckerUGFast 125 37 37 14 162 14 = (1870604, 77687971) := by
  apply pluckerUGFast_of_chunk hMF_z10 hsB_z10 hML_z10 hRL_z10
  rw [show 37 + 162 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_0]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_1]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_2]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_3]
  exact hPK_z10_4
private def cML_v10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_v10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem hMF_v10 : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem hsB_v10 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_v10 : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_v10 := by decide +kernel
private theorem hRL_v10 : buildRInf 10 360 200 1 = rIL_v10 := by decide +kernel
private theorem hTS_v10 : triStatsFast 125 37 37 14 = (38700, 2764740, 902680) := by decide +kernel
private theorem hTR_v10_0 : triRankChunk 91 37 37 14 80 46 0 = 429776 := by decide +kernel
private theorem hTR_v10_1 : triRankChunk 91 37 37 14 46 0 429776 = 1028336 := by decide +kernel
private theorem hTR_v10 : triRankFastB 91 125 37 37 14 = 1028336 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_0]
  exact hTR_v10_1
private theorem hPK_v10_0 : pluckerChunk 125 37 37 14 162 10 18 cML_v10 rIL_v10 360 40 159 0 0 = (562942, 8053948) := by decide +kernel
private theorem hPK_v10_1 : pluckerChunk 125 37 37 14 162 10 18 cML_v10 rIL_v10 360 40 119 562942 8053948 = (1578226, 43934836) := by decide +kernel
private theorem hPK_v10_2 : pluckerChunk 125 37 37 14 162 10 18 cML_v10 rIL_v10 360 40 79 1578226 43934836 = (2018145, 76084757) := by decide +kernel
private theorem hPK_v10_3 : pluckerChunk 125 37 37 14 162 10 18 cML_v10 rIL_v10 360 40 39 2018145 76084757 = (2044640, 78844055) := by decide +kernel
private theorem hPK_v10_4 : pluckerChunk 125 37 37 14 162 10 18 cML_v10 rIL_v10 360 39 0 2044640 78844055 = (2044640, 78844055) := by decide +kernel
private theorem hPK_v10 : pluckerUGFast 125 37 37 14 162 10 = (2044640, 78844055) := by
  apply pluckerUGFast_of_chunk hMF_v10 hsB_v10 hML_v10 hRL_v10
  rw [show 37 + 162 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_0]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_1]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_2]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_3]
  exact hPK_v10_4

theorem checked10_2031 : proved 2031 2340 device10 := by
  change skewCheck 2031 2340 8500000 14 ⟨91, 125, 37, 37, 14, 10, 197⟩ = true
  exact skewCheck_of_vals hTS_v10 hTR_v10 hPK_z10 hPK_v10 (by decide +kernel)

def device19 : Device := ⟨⟨73, 100, 31, 31, 13, 7, 111⟩, 199, 1⟩

private def cML_z19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z19 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_z19 : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem hsB_z19 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z19 : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_z19 := by decide +kernel
private theorem hRL_z19 : buildRInf 1 266 200 1 = rIL_z19 := by decide +kernel
private theorem hPK_z19_0 : pluckerChunk 100 31 31 13 131 1 16 cML_z19 rIL_z19 266 40 122 0 0 = (430991, 2432947) := by decide +kernel
private theorem hPK_z19_1 : pluckerChunk 100 31 31 13 131 1 16 cML_z19 rIL_z19 266 40 82 430991 2432947 = (1045732, 18130900) := by decide +kernel
private theorem hPK_z19_2 : pluckerChunk 100 31 31 13 131 1 16 cML_z19 rIL_z19 266 40 42 1045732 18130900 = (1244502, 30162692) := by decide +kernel
private theorem hPK_z19_3 : pluckerChunk 100 31 31 13 131 1 16 cML_z19 rIL_z19 266 40 2 1244502 30162692 = (1246234, 30319254) := by decide +kernel
private theorem hPK_z19_4 : pluckerChunk 100 31 31 13 131 1 16 cML_z19 rIL_z19 266 2 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem hPK_z19 : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk hMF_z19 hsB_z19 hML_z19 hRL_z19
  rw [show 31 + 131 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_0]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_1]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_2]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_3]
  exact hPK_z19_4
private def cML_v19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem hMF_v19 : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem hsB_v19 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v19 : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_v19 := by decide +kernel
private theorem hRL_v19 : buildRInf 7 266 200 1 = rIL_v19 := by decide +kernel
private theorem hTS_v19 : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem hTR_v19_0 : triRankChunk 73 31 31 13 80 21 0 = 385658 := by decide +kernel
private theorem hTR_v19_1 : triRankChunk 73 31 31 13 21 0 385658 = 483585 := by decide +kernel
private theorem hTR_v19 : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_v19_0]
  exact hTR_v19_1
private theorem hPK_v19_0 : pluckerChunk 100 31 31 13 131 7 16 cML_v19 rIL_v19 266 40 122 0 0 = (396155, 4841156) := by decide +kernel
private theorem hPK_v19_1 : pluckerChunk 100 31 31 13 131 7 16 cML_v19 rIL_v19 266 40 82 396155 4841156 = (895054, 22769927) := by decide +kernel
private theorem hPK_v19_2 : pluckerChunk 100 31 31 13 131 7 16 cML_v19 rIL_v19 266 40 42 895054 22769927 = (995340, 29672670) := by decide +kernel
private theorem hPK_v19_3 : pluckerChunk 100 31 31 13 131 7 16 cML_v19 rIL_v19 266 40 2 995340 29672670 = (995340, 29672670) := by decide +kernel
private theorem hPK_v19_4 : pluckerChunk 100 31 31 13 131 7 16 cML_v19 rIL_v19 266 2 0 995340 29672670 = (995340, 29672670) := by decide +kernel
private theorem hPK_v19 : pluckerUGFast 100 31 31 13 131 7 = (995340, 29672670) := by
  apply pluckerUGFast_of_chunk hMF_v19 hsB_v19 hML_v19 hRL_v19
  rw [show 31 + 131 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_0]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_1]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_2]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_3]
  exact hPK_v19_4

theorem checked19_1761 : proved 1761 2030 device19 := by
  change skewCheck 1761 2030 199 1 ⟨73, 100, 31, 31, 13, 7, 111⟩ = true
  exact skewCheck_of_vals hTS_v19 hTR_v19 hPK_z19 hPK_v19 (by decide +kernel)

def device28 : Device := ⟨⟨57, 78, 22, 22, 8, 4, 124⟩, 8500000, 8⟩

private def cML_z28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_z28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z28 : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem hsB_z28 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_z28 : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_z28 := by decide +kernel
private theorem hRL_z28 : buildRInf 8 135 200 1 = rIL_z28 := by decide +kernel
private theorem hPK_z28_0 : pluckerChunk 78 22 22 8 100 8 11 cML_z28 rIL_z28 135 40 82 0 0 = (181471, 2962026) := by decide +kernel
private theorem hPK_z28_1 : pluckerChunk 78 22 22 8 100 8 11 cML_z28 rIL_z28 135 40 42 181471 2962026 = (285276, 7364263) := by decide +kernel
private theorem hPK_z28_2 : pluckerChunk 78 22 22 8 100 8 11 cML_z28 rIL_z28 135 40 2 285276 7364263 = (285455, 7377372) := by decide +kernel
private theorem hPK_z28_3 : pluckerChunk 78 22 22 8 100 8 11 cML_z28 rIL_z28 135 2 0 285455 7377372 = (285455, 7377372) := by decide +kernel
private theorem hPK_z28 : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk hMF_z28 hsB_z28 hML_z28 hRL_z28
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_2]
  exact hPK_z28_3
private def cML_v28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_v28 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem hMF_v28 : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem hsB_v28 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_v28 : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_v28 := by decide +kernel
private theorem hRL_v28 : buildRInf 4 135 200 1 = rIL_v28 := by decide +kernel
private theorem hTS_v28 : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel
private theorem hTR_v28_0 : triRankChunk 57 22 22 8 79 0 0 = 155745 := by decide +kernel
private theorem hTR_v28 : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  exact hTR_v28_0
private theorem hPK_v28_0 : pluckerChunk 78 22 22 8 100 4 11 cML_v28 rIL_v28 135 40 82 0 0 = (197688, 2337740) := by decide +kernel
private theorem hPK_v28_1 : pluckerChunk 78 22 22 8 100 4 11 cML_v28 rIL_v28 135 40 42 197688 2337740 = (328949, 7376652) := by decide +kernel
private theorem hPK_v28_2 : pluckerChunk 78 22 22 8 100 4 11 cML_v28 rIL_v28 135 40 2 328949 7376652 = (331294, 7535012) := by decide +kernel
private theorem hPK_v28_3 : pluckerChunk 78 22 22 8 100 4 11 cML_v28 rIL_v28 135 2 0 331294 7535012 = (331294, 7535012) := by decide +kernel
private theorem hPK_v28 : pluckerUGFast 78 22 22 8 100 4 = (331294, 7535012) := by
  apply pluckerUGFast_of_chunk hMF_v28 hsB_v28 hML_v28 hRL_v28
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_2]
  exact hPK_v28_3

theorem checked28_3201 : proved 3201 3429 device28 := by
  change skewCheck 3201 3429 8500000 8 ⟨57, 78, 22, 22, 8, 4, 124⟩ = true
  exact skewCheck_of_vals hTS_v28 hTR_v28 hPK_z28 hPK_v28 (by decide +kernel)

def device37 : Device := ⟨⟨49, 67, 20, 20, 8, 3, 75⟩, 229, 0⟩

private def cML_z37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z37 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z37 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_z37 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z37 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_z37 := by decide +kernel
private theorem hRL_z37 : buildRInf 0 117 200 1 = rIL_z37 := by decide +kernel
private theorem hPK_z37_0 : pluckerChunk 67 20 20 8 87 0 10 cML_z37 rIL_z37 117 40 67 0 0 = (162668, 1111062) := by decide +kernel
private theorem hPK_z37_1 : pluckerChunk 67 20 20 8 87 0 10 cML_z37 rIL_z37 117 40 27 162668 1111062 = (259152, 4112562) := by decide +kernel
private theorem hPK_z37_2 : pluckerChunk 67 20 20 8 87 0 10 cML_z37 rIL_z37 117 27 0 259152 4112562 = (259884, 4156234) := by decide +kernel
private theorem hPK_z37 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk hMF_z37 hsB_z37 hML_z37 hRL_z37
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_1]
  exact hPK_z37_2
private def cML_v37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v37 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem hMF_v37 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_v37 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v37 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_v37 := by decide +kernel
private theorem hRL_v37 : buildRInf 3 117 200 1 = rIL_v37 := by decide +kernel
private theorem hTS_v37 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem hTR_v37_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem hTR_v37 : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact hTR_v37_0
private theorem hPK_v37_0 : pluckerChunk 67 20 20 8 87 3 10 cML_v37 rIL_v37 117 40 67 0 0 = (147913, 1647863) := by decide +kernel
private theorem hPK_v37_1 : pluckerChunk 67 20 20 8 87 3 10 cML_v37 rIL_v37 117 40 27 147913 1647863 = (216548, 4101886) := by decide +kernel
private theorem hPK_v37_2 : pluckerChunk 67 20 20 8 87 3 10 cML_v37 rIL_v37 117 27 0 216548 4101886 = (216548, 4101886) := by decide +kernel
private theorem hPK_v37 : pluckerUGFast 67 20 20 8 87 3 = (216548, 4101886) := by
  apply pluckerUGFast_of_chunk hMF_v37 hsB_v37 hML_v37 hRL_v37
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_1]
  exact hPK_v37_2

theorem checked37_2341 : proved 2341 2600 device37 := by
  change skewCheck 2341 2600 229 0 ⟨49, 67, 20, 20, 8, 3, 75⟩ = true
  exact skewCheck_of_vals hTS_v37 hTR_v37 hPK_z37 hPK_v37 (by decide +kernel)

def device46 : Device := ⟨⟨38, 52, 15, 15, 6, 0, 221⟩, 229, 0⟩

private def cML_z46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z46 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z46 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_z46 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z46 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_z46 := by decide +kernel
private theorem hRL_z46 : buildRInf 0 70 200 1 = rIL_z46 := by decide +kernel
private theorem hPK_z46_0 : pluckerChunk 52 15 15 6 67 0 8 cML_z46 rIL_z46 70 40 42 0 0 = (76521, 645833) := by decide +kernel
private theorem hPK_z46_1 : pluckerChunk 52 15 15 6 67 0 8 cML_z46 rIL_z46 70 40 2 76521 645833 = (94281, 1196578) := by decide +kernel
private theorem hPK_z46_2 : pluckerChunk 52 15 15 6 67 0 8 cML_z46 rIL_z46 70 2 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem hPK_z46 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk hMF_z46 hsB_z46 hML_z46 hRL_z46
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_1]
  exact hPK_z46_2
private def cML_v46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v46 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_v46 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_v46 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v46 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_v46 := by decide +kernel
private theorem hRL_v46 : buildRInf 0 70 200 1 = rIL_v46 := by decide +kernel
private theorem hTS_v46 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_v46_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_v46 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_v46_0
private theorem hPK_v46_0 : pluckerChunk 52 15 15 6 67 0 8 cML_v46 rIL_v46 70 40 42 0 0 = (76521, 645833) := by decide +kernel
private theorem hPK_v46_1 : pluckerChunk 52 15 15 6 67 0 8 cML_v46 rIL_v46 70 40 2 76521 645833 = (94281, 1196578) := by decide +kernel
private theorem hPK_v46_2 : pluckerChunk 52 15 15 6 67 0 8 cML_v46 rIL_v46 70 2 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem hPK_v46 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk hMF_v46 hsB_v46 hML_v46 hRL_v46
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_1]
  exact hPK_v46_2

theorem checked46_2031 : proved 2031 2340 device46 := by
  change skewCheck 2031 2340 229 0 ⟨38, 52, 15, 15, 6, 0, 221⟩ = true
  exact skewCheck_of_vals hTS_v46 hTR_v46 hPK_z46 hPK_v46 (by decide +kernel)

def device55 : Device := ⟨⟨28, 38, 11, 11, 4, 0, 163⟩, 229, 0⟩

private def cML_z55 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z55 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z55 : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem hsB_z55 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z55 : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_z55 := by decide +kernel
private theorem hRL_z55 : buildRInf 0 40 200 1 = rIL_z55 := by decide +kernel
private theorem hPK_z55_0 : pluckerChunk 38 11 11 4 49 0 6 cML_z55 rIL_z55 40 40 20 0 0 = (28198, 251023) := by decide +kernel
private theorem hPK_z55_1 : pluckerChunk 38 11 11 4 49 0 6 cML_z55 rIL_z55 40 20 0 28198 251023 = (28968, 274452) := by decide +kernel
private theorem hPK_z55 : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk hMF_z55 hsB_z55 hML_z55 hRL_z55
  rw [show 11 + 49 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_0]
  exact hPK_z55_1
private def cML_v55 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v55 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_v55 : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem hsB_v55 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v55 : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_v55 := by decide +kernel
private theorem hRL_v55 : buildRInf 0 40 200 1 = rIL_v55 := by decide +kernel
private theorem hTS_v55 : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel
private theorem hTR_v55_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
private theorem hTR_v55 : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact hTR_v55_0
private theorem hPK_v55_0 : pluckerChunk 38 11 11 4 49 0 6 cML_v55 rIL_v55 40 40 20 0 0 = (28198, 251023) := by decide +kernel
private theorem hPK_v55_1 : pluckerChunk 38 11 11 4 49 0 6 cML_v55 rIL_v55 40 20 0 28198 251023 = (28968, 274452) := by decide +kernel
private theorem hPK_v55 : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk hMF_v55 hsB_v55 hML_v55 hRL_v55
  rw [show 11 + 49 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_0]
  exact hPK_v55_1

theorem checked55_2901 : proved 2901 3200 device55 := by
  change skewCheck 2901 3200 229 0 ⟨28, 38, 11, 11, 4, 0, 163⟩ = true
  exact skewCheck_of_vals hTS_v55 hTR_v55 hPK_z55 hPK_v55 (by decide +kernel)


end Koala7039.Projection
