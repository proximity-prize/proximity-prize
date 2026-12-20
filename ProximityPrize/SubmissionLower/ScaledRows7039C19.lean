import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet19 : Device := ⟨⟨106, 144, 46, 46, 20, 35, 179⟩, 211, 0⟩

private def cML_z19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_z19 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem hMF_z19 : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem hsB_z19 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_z19 : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_z19 := by decide +kernel
private theorem hRL_z19 : buildRInf 0 567 200 1 = rIL_z19 := by decide +kernel
private theorem hPK_z19_0 : pluckerChunk 144 46 46 20 190 0 23 cML_z19 rIL_z19 567 40 196 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_z19_1 : pluckerChunk 144 46 46 20 190 0 23 cML_z19 rIL_z19 567 40 156 752451 3028800 = (3166107, 35281143) := by decide +kernel
private theorem hPK_z19_2 : pluckerChunk 144 46 46 20 190 0 23 cML_z19 rIL_z19 567 40 116 3166107 35281143 = (4861106, 112073156) := by decide +kernel
private theorem hPK_z19_3 : pluckerChunk 144 46 46 20 190 0 23 cML_z19 rIL_z19 567 40 76 4861106 112073156 = (5651202, 177684806) := by decide +kernel
private theorem hPK_z19_4 : pluckerChunk 144 46 46 20 190 0 23 cML_z19 rIL_z19 567 40 36 5651202 177684806 = (5746897, 188652840) := by decide +kernel
private theorem hPK_z19_5 : pluckerChunk 144 46 46 20 190 0 23 cML_z19 rIL_z19 567 36 0 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem hPK_z19 : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := by
  apply pluckerUGFast_of_chunk hMF_z19 hsB_z19 hML_z19 hRL_z19
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_4]
  exact hPK_z19_5
private def cML_v19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_v19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem hMF_v19 : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem hsB_v19 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_v19 : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_v19 := by decide +kernel
private theorem hRL_v19 : buildRInf 35 567 200 1 = rIL_v19 := by decide +kernel
private theorem hTS_v19 : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := by decide +kernel
private theorem hTR_v19_0 : triRankChunk 106 46 46 20 80 65 0 = 623847 := by decide +kernel
private theorem hTR_v19_1 : triRankChunk 106 46 46 20 65 0 623847 = 2139837 := by decide +kernel
private theorem hTR_v19 : triRankFastB 106 144 46 46 20 = 2139837 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_v19_0]
  exact hTR_v19_1
private theorem hPK_v19_0 : pluckerChunk 144 46 46 20 190 35 23 cML_v19 rIL_v19 567 40 196 0 0 = (544201, 21248470) := by decide +kernel
private theorem hPK_v19_1 : pluckerChunk 144 46 46 20 190 35 23 cML_v19 rIL_v19 567 40 156 544201 21248470 = (2030719, 101477751) := by decide +kernel
private theorem hPK_v19_2 : pluckerChunk 144 46 46 20 190 35 23 cML_v19 rIL_v19 567 40 116 2030719 101477751 = (2651414, 157849191) := by decide +kernel
private theorem hPK_v19_3 : pluckerChunk 144 46 46 20 190 35 23 cML_v19 rIL_v19 567 40 76 2651414 157849191 = (2677610, 161074586) := by decide +kernel
private theorem hPK_v19_4 : pluckerChunk 144 46 46 20 190 35 23 cML_v19 rIL_v19 567 40 36 2677610 161074586 = (2677610, 161074586) := by decide +kernel
private theorem hPK_v19_5 : pluckerChunk 144 46 46 20 190 35 23 cML_v19 rIL_v19 567 36 0 2677610 161074586 = (2677610, 161074586) := by decide +kernel
private theorem hPK_v19 : pluckerUGFast 144 46 46 20 190 35 = (2677610, 161074586) := by
  apply pluckerUGFast_of_chunk hMF_v19 hsB_v19 hML_v19 hRL_v19
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_4]
  exact hPK_v19_5

theorem entry19_2031 : proved 2031 2340 sheet19 := by
  change skewCheck 2031 2340 211 0 ⟨106, 144, 46, 46, 20, 35, 179⟩ = true
  exact skewCheck_of_vals hTS_v19 hTR_v19 hPK_z19 hPK_v19 (by decide +kernel)

def sheet47 : Device := ⟨⟨78, 107, 31, 31, 12, 21, 373⟩, 239, 3⟩

private def cML_z47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_z47 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254]
private theorem hMF_z47 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem hsB_z47 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_z47 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_z47 := by decide +kernel
private theorem hRL_z47 : buildRInf 3 260 200 1 = rIL_z47 := by decide +kernel
private theorem hPK_z47_0 : pluckerChunk 107 31 31 12 138 3 16 cML_z47 rIL_z47 260 40 129 0 0 = (449545, 3580868) := by decide +kernel
private theorem hPK_z47_1 : pluckerChunk 107 31 31 12 138 3 16 cML_z47 rIL_z47 260 40 89 449545 3580868 = (1076388, 22448806) := by decide +kernel
private theorem hPK_z47_2 : pluckerChunk 107 31 31 12 138 3 16 cML_z47 rIL_z47 260 40 49 1076388 22448806 = (1291483, 36634179) := by decide +kernel
private theorem hPK_z47_3 : pluckerChunk 107 31 31 12 138 3 16 cML_z47 rIL_z47 260 40 9 1291483 36634179 = (1294323, 36906598) := by decide +kernel
private theorem hPK_z47_4 : pluckerChunk 107 31 31 12 138 3 16 cML_z47 rIL_z47 260 9 0 1294323 36906598 = (1294323, 36906598) := by decide +kernel
private theorem hPK_z47 : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := by
  apply pluckerUGFast_of_chunk hMF_z47 hsB_z47 hML_z47 hRL_z47
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_3]
  exact hPK_z47_4
private def cML_v47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_v47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v47 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem hsB_v47 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_v47 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_v47 := by decide +kernel
private theorem hRL_v47 : buildRInf 21 260 200 1 = rIL_v47 := by decide +kernel
private theorem hTS_v47 : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel
private theorem hTR_v47_0 : triRankChunk 78 31 31 12 80 28 0 = 360488 := by decide +kernel
private theorem hTR_v47_1 : triRankChunk 78 31 31 12 28 0 360488 = 551563 := by decide +kernel
private theorem hTR_v47 : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v47_0]
  exact hTR_v47_1
private theorem hPK_v47_0 : pluckerChunk 107 31 31 12 138 21 16 cML_v47 rIL_v47 260 40 129 0 0 = (352847, 9375449) := by decide +kernel
private theorem hPK_v47_1 : pluckerChunk 107 31 31 12 138 21 16 cML_v47 rIL_v47 260 40 89 352847 9375449 = (752287, 29739609) := by decide +kernel
private theorem hPK_v47_2 : pluckerChunk 107 31 31 12 138 21 16 cML_v47 rIL_v47 260 40 49 752287 29739609 = (798832, 33566237) := by decide +kernel
private theorem hPK_v47_3 : pluckerChunk 107 31 31 12 138 21 16 cML_v47 rIL_v47 260 40 9 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem hPK_v47_4 : pluckerChunk 107 31 31 12 138 21 16 cML_v47 rIL_v47 260 9 0 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem hPK_v47 : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk hMF_v47 hsB_v47 hML_v47 hRL_v47
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_3]
  exact hPK_v47_4

theorem entry47_2751 : proved 2751 2900 sheet47 := by
  change skewCheck 2751 2900 239 3 ⟨78, 107, 31, 31, 12, 21, 373⟩ = true
  exact skewCheck_of_vals hTS_v47 hTR_v47 hPK_z47 hPK_v47 (by decide +kernel)

def sheet75 : Device := ⟨⟨70, 95, 30, 30, 13, 15, 79⟩, 319, 0⟩

private def cML_z75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z75 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240]
private theorem hMF_z75 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_z75 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z75 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_z75 := by decide +kernel
private theorem hRL_z75 : buildRInf 0 252 200 1 = rIL_z75 := by decide +kernel
private theorem hPK_z75_0 : pluckerChunk 95 30 30 13 125 0 15 cML_z75 rIL_z75 252 40 115 0 0 = (401716, 1856523) := by decide +kernel
private theorem hPK_z75_1 : pluckerChunk 95 30 30 13 125 0 15 cML_z75 rIL_z75 252 40 75 401716 1856523 = (954004, 15063612) := by decide +kernel
private theorem hPK_z75_2 : pluckerChunk 95 30 30 13 125 0 15 cML_z75 rIL_z75 252 40 35 954004 15063612 = (1116508, 24507354) := by decide +kernel
private theorem hPK_z75_3 : pluckerChunk 95 30 30 13 125 0 15 cML_z75 rIL_z75 252 35 0 1116508 24507354 = (1116984, 24549470) := by decide +kernel
private theorem hPK_z75 : pluckerUGFast 95 30 30 13 125 0 = (1116984, 24549470) := by
  apply pluckerUGFast_of_chunk hMF_z75 hsB_z75 hML_z75 hRL_z75
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z75_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z75_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z75_2]
  exact hPK_z75_3
private def cML_v75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v75 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240]
private theorem hMF_v75 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_v75 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v75 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_v75 := by decide +kernel
private theorem hRL_v75 : buildRInf 15 252 200 1 = rIL_v75 := by decide +kernel
private theorem hTS_v75 : triStatsFast 95 30 30 13 = (20412, 1117221, 391125) := by decide +kernel
private theorem hTR_v75_0 : triRankChunk 70 30 30 13 80 16 0 = 372540 := by decide +kernel
private theorem hTR_v75_1 : triRankChunk 70 30 30 13 16 0 372540 = 420259 := by decide +kernel
private theorem hTR_v75 : triRankFastB 70 95 30 30 13 = 420259 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v75_0]
  exact hTR_v75_1
private theorem hPK_v75_0 : pluckerChunk 95 30 30 13 125 15 15 cML_v75 rIL_v75 252 40 115 0 0 = (318346, 6605845) := by decide +kernel
private theorem hPK_v75_1 : pluckerChunk 95 30 30 13 125 15 15 cML_v75 rIL_v75 252 40 75 318346 6605845 = (643226, 21227719) := by decide +kernel
private theorem hPK_v75_2 : pluckerChunk 95 30 30 13 125 15 15 cML_v75 rIL_v75 252 40 35 643226 21227719 = (664438, 22825750) := by decide +kernel
private theorem hPK_v75_3 : pluckerChunk 95 30 30 13 125 15 15 cML_v75 rIL_v75 252 35 0 664438 22825750 = (664438, 22825750) := by decide +kernel
private theorem hPK_v75 : pluckerUGFast 95 30 30 13 125 15 = (664438, 22825750) := by
  apply pluckerUGFast_of_chunk hMF_v75 hsB_v75 hML_v75 hRL_v75
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v75_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v75_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v75_2]
  exact hPK_v75_3

theorem entry75_2751 : proved 2751 2900 sheet75 := by
  change skewCheck 2751 2900 319 0 ⟨70, 95, 30, 30, 13, 15, 79⟩ = true
  exact skewCheck_of_vals hTS_v75 hTR_v75 hPK_z75 hPK_v75 (by decide +kernel)

def sheet103 : Device := ⟨⟨61, 83, 26, 26, 11, 10, 76⟩, 229, 0⟩

private def cML_z103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_z103 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182]
private theorem hMF_z103 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem hsB_z103 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_z103 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_z103 := by decide +kernel
private theorem hRL_z103 : buildRInf 0 192 200 1 = rIL_z103 := by decide +kernel
private theorem hPK_z103_0 : pluckerChunk 83 26 26 11 109 0 13 cML_z103 rIL_z103 192 40 95 0 0 = (296135, 1555714) := by decide +kernel
private theorem hPK_z103_1 : pluckerChunk 83 26 26 11 109 0 13 cML_z103 rIL_z103 192 40 55 296135 1555714 = (606555, 10012138) := by decide +kernel
private theorem hPK_z103_2 : pluckerChunk 83 26 26 11 109 0 13 cML_z103 rIL_z103 192 40 15 606555 10012138 = (650945, 12594044) := by decide +kernel
private theorem hPK_z103_3 : pluckerChunk 83 26 26 11 109 0 13 cML_z103 rIL_z103 192 15 0 650945 12594044 = (650945, 12594044) := by decide +kernel
private theorem hPK_z103 : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := by
  apply pluckerUGFast_of_chunk hMF_z103 hsB_z103 hML_z103 hRL_z103
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z103_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z103_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z103_2]
  exact hPK_z103_3
private def cML_v103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_v103 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem hMF_v103 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem hsB_v103 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_v103 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_v103 := by decide +kernel
private theorem hRL_v103 : buildRInf 10 192 200 1 = rIL_v103 := by decide +kernel
private theorem hTS_v103 : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := by decide +kernel
private theorem hTR_v103_0 : triRankChunk 61 26 26 11 80 4 0 = 243387 := by decide +kernel
private theorem hTR_v103_1 : triRankChunk 61 26 26 11 4 0 243387 = 244562 := by decide +kernel
private theorem hTR_v103 : triRankFastB 61 83 26 26 11 = 244562 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_v103_0]
  exact hTR_v103_1
private theorem hPK_v103_0 : pluckerChunk 83 26 26 11 109 10 13 cML_v103 rIL_v103 192 40 95 0 0 = (243364, 4111459) := by decide +kernel
private theorem hPK_v103_1 : pluckerChunk 83 26 26 11 109 10 13 cML_v103 rIL_v103 192 40 55 243364 4111459 = (426514, 11795589) := by decide +kernel
private theorem hPK_v103_2 : pluckerChunk 83 26 26 11 109 10 13 cML_v103 rIL_v103 192 40 15 426514 11795589 = (429264, 11993508) := by decide +kernel
private theorem hPK_v103_3 : pluckerChunk 83 26 26 11 109 10 13 cML_v103 rIL_v103 192 15 0 429264 11993508 = (429264, 11993508) := by decide +kernel
private theorem hPK_v103 : pluckerUGFast 83 26 26 11 109 10 = (429264, 11993508) := by
  apply pluckerUGFast_of_chunk hMF_v103 hsB_v103 hML_v103 hRL_v103
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v103_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v103_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v103_2]
  exact hPK_v103_3

theorem entry103_2751 : proved 2751 2900 sheet103 := by
  change skewCheck 2751 2900 229 0 ⟨61, 83, 26, 26, 11, 10, 76⟩ = true
  exact skewCheck_of_vals hTS_v103 hTR_v103 hPK_z103 hPK_v103 (by decide +kernel)

def sheet131 : Device := ⟨⟨54, 74, 21, 21, 7, 1, 116⟩, 8500000, 7⟩

private def cML_z131 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_z131 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem hMF_z131 : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem hsB_z131 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_z131 : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_z131 := by decide +kernel
private theorem hRL_z131 : buildRInf 7 120 200 1 = rIL_z131 := by decide +kernel
private theorem hPK_z131_0 : pluckerChunk 74 21 21 7 95 7 10 cML_z131 rIL_z131 120 40 76 0 0 = (156590, 2452510) := by decide +kernel
private theorem hPK_z131_1 : pluckerChunk 74 21 21 7 95 7 10 cML_z131 rIL_z131 120 40 36 156590 2452510 = (233500, 5627388) := by decide +kernel
private theorem hPK_z131_2 : pluckerChunk 74 21 21 7 95 7 10 cML_z131 rIL_z131 120 36 0 233500 5627388 = (233500, 5627388) := by decide +kernel
private theorem hPK_z131 : pluckerUGFast 74 21 21 7 95 7 = (233500, 5627388) := by
  apply pluckerUGFast_of_chunk hMF_z131 hsB_z131 hML_z131 hRL_z131
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z131_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z131_1]
  exact hPK_z131_2
private def cML_v131 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_v131 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_v131 : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem hsB_v131 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_v131 : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_v131 := by decide +kernel
private theorem hRL_v131 : buildRInf 1 120 200 1 = rIL_v131 := by decide +kernel
private theorem hTS_v131 : triStatsFast 74 21 21 7 = (7740, 325580, 100072) := by decide +kernel
private theorem hTR_v131_0 : triRankChunk 54 21 21 7 75 0 0 = 124244 := by decide +kernel
private theorem hTR_v131 : triRankFastB 54 74 21 21 7 = 124244 := by
  apply triRankFastB_of_chunk
  exact hTR_v131_0
private theorem hPK_v131_0 : pluckerChunk 74 21 21 7 95 1 10 cML_v131 rIL_v131 120 40 76 0 0 = (181410, 1503540) := by decide +kernel
private theorem hPK_v131_1 : pluckerChunk 74 21 21 7 95 1 10 cML_v131 rIL_v131 120 40 36 181410 1503540 = (302085, 5618229) := by decide +kernel
private theorem hPK_v131_2 : pluckerChunk 74 21 21 7 95 1 10 cML_v131 rIL_v131 120 36 0 302085 5618229 = (304967, 5799321) := by decide +kernel
private theorem hPK_v131 : pluckerUGFast 74 21 21 7 95 1 = (304967, 5799321) := by
  apply pluckerUGFast_of_chunk hMF_v131 hsB_v131 hML_v131 hRL_v131
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v131_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v131_1]
  exact hPK_v131_2

theorem entry131_2601 : proved 2601 2750 sheet131 := by
  change skewCheck 2601 2750 8500000 7 ⟨54, 74, 21, 21, 7, 1, 116⟩ = true
  exact skewCheck_of_vals hTS_v131 hTR_v131 hPK_z131 hPK_v131 (by decide +kernel)

def sheet159 : Device := ⟨⟨43, 59, 17, 17, 6, 1, 175⟩, 319, 0⟩

private def cML_z159 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z159 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z159 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem hsB_z159 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z159 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_z159 := by decide +kernel
private theorem hRL_z159 : buildRInf 0 84 200 1 = rIL_z159 := by decide +kernel
private theorem hPK_z159_0 : pluckerChunk 59 17 17 6 76 0 9 cML_z159 rIL_z159 84 40 53 0 0 = (105790, 840345) := by decide +kernel
private theorem hPK_z159_1 : pluckerChunk 59 17 17 6 76 0 9 cML_z159 rIL_z159 84 40 13 105790 840345 = (144994, 2080789) := by decide +kernel
private theorem hPK_z159_2 : pluckerChunk 59 17 17 6 76 0 9 cML_z159 rIL_z159 84 13 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem hPK_z159 : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk hMF_z159 hsB_z159 hML_z159 hRL_z159
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z159_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z159_1]
  exact hPK_z159_2
private def cML_v159 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v159 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_v159 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem hsB_v159 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v159 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_v159 := by decide +kernel
private theorem hRL_v159 : buildRInf 1 84 200 1 = rIL_v159 := by decide +kernel
private theorem hTS_v159 : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem hTR_v159_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem hTR_v159 : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact hTR_v159_0
private theorem hPK_v159_0 : pluckerChunk 59 17 17 6 76 1 9 cML_v159 rIL_v159 84 40 53 0 0 = (101353, 967763) := by decide +kernel
private theorem hPK_v159_1 : pluckerChunk 59 17 17 6 76 1 9 cML_v159 rIL_v159 84 40 13 101353 967763 = (134535, 2073276) := by decide +kernel
private theorem hPK_v159_2 : pluckerChunk 59 17 17 6 76 1 9 cML_v159 rIL_v159 84 13 0 134535 2073276 = (134535, 2073276) := by decide +kernel
private theorem hPK_v159 : pluckerUGFast 59 17 17 6 76 1 = (134535, 2073276) := by
  apply pluckerUGFast_of_chunk hMF_v159 hsB_v159 hML_v159 hRL_v159
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v159_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v159_1]
  exact hPK_v159_2

theorem entry159_2031 : proved 2031 2340 sheet159 := by
  change skewCheck 2031 2340 319 0 ⟨43, 59, 17, 17, 6, 1, 175⟩ = true
  exact skewCheck_of_vals hTS_v159 hTR_v159 hPK_z159 hPK_v159 (by decide +kernel)

def sheet187 : Device := ⟨⟨37, 50, 15, 15, 6, 1, 106⟩, 139, 0⟩

private def cML_z187 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z187 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z187 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem hsB_z187 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z187 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_z187 := by decide +kernel
private theorem hRL_z187 : buildRInf 0 70 200 1 = rIL_z187 := by decide +kernel
private theorem hPK_z187_0 : pluckerChunk 50 15 15 6 65 0 8 cML_z187 rIL_z187 70 40 40 0 0 = (72279, 604149) := by decide +kernel
private theorem hPK_z187_1 : pluckerChunk 50 15 15 6 65 0 8 cML_z187 rIL_z187 70 40 0 72279 604149 = (87073, 1053461) := by decide +kernel
private theorem hPK_z187 : pluckerUGFast 50 15 15 6 65 0 = (87073, 1053461) := by
  apply pluckerUGFast_of_chunk hMF_z187 hsB_z187 hML_z187 hRL_z187
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z187_0]
  exact hPK_z187_1
private def cML_v187 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v187 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v187 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem hsB_v187 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v187 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_v187 := by decide +kernel
private theorem hRL_v187 : buildRInf 1 70 200 1 = rIL_v187 := by decide +kernel
private theorem hTS_v187 : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel
private theorem hTR_v187_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
private theorem hTR_v187 : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact hTR_v187_0
private theorem hPK_v187_0 : pluckerChunk 50 15 15 6 65 1 8 cML_v187 rIL_v187 70 40 40 0 0 = (68299, 678516) := by decide +kernel
private theorem hPK_v187_1 : pluckerChunk 50 15 15 6 65 1 8 cML_v187 rIL_v187 70 40 0 68299 678516 = (79842, 1048454) := by decide +kernel
private theorem hPK_v187 : pluckerUGFast 50 15 15 6 65 1 = (79842, 1048454) := by
  apply pluckerUGFast_of_chunk hMF_v187 hsB_v187 hML_v187 hRL_v187
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v187_0]
  exact hPK_v187_1

theorem entry187_2601 : proved 2601 2750 sheet187 := by
  change skewCheck 2601 2750 139 0 ⟨37, 50, 15, 15, 6, 1, 106⟩ = true
  exact skewCheck_of_vals hTS_v187 hTR_v187 hPK_z187 hPK_v187 (by decide +kernel)

def sheet215 : Device := ⟨⟨32, 44, 12, 12, 5, 0, 104⟩, 319, 0⟩

private def cML_z215 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_z215 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z215 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem hsB_z215 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_z215 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_z215 := by decide +kernel
private theorem hRL_z215 : buildRInf 0 48 200 1 = rIL_z215 := by decide +kernel
private theorem hPK_z215_0 : pluckerChunk 44 12 12 5 56 0 6 cML_z215 rIL_z215 48 40 28 0 0 = (42743, 392643) := by decide +kernel
private theorem hPK_z215_1 : pluckerChunk 44 12 12 5 56 0 6 cML_z215 rIL_z215 48 28 0 42743 392643 = (46604, 512957) := by decide +kernel
private theorem hPK_z215 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk hMF_z215 hsB_z215 hML_z215 hRL_z215
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z215_0]
  exact hPK_z215_1
private def cML_v215 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_v215 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v215 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem hsB_v215 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_v215 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_v215 := by decide +kernel
private theorem hRL_v215 : buildRInf 0 48 200 1 = rIL_v215 := by decide +kernel
private theorem hTS_v215 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel
private theorem hTR_v215_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
private theorem hTR_v215 : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact hTR_v215_0
private theorem hPK_v215_0 : pluckerChunk 44 12 12 5 56 0 6 cML_v215 rIL_v215 48 40 28 0 0 = (42743, 392643) := by decide +kernel
private theorem hPK_v215_1 : pluckerChunk 44 12 12 5 56 0 6 cML_v215 rIL_v215 48 28 0 42743 392643 = (46604, 512957) := by decide +kernel
private theorem hPK_v215 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk hMF_v215 hsB_v215 hML_v215 hRL_v215
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v215_0]
  exact hPK_v215_1

theorem entry215_2601 : proved 2601 2750 sheet215 := by
  change skewCheck 2601 2750 319 0 ⟨32, 44, 12, 12, 5, 0, 104⟩ = true
  exact skewCheck_of_vals hTS_v215 hTR_v215 hPK_z215 hPK_v215 (by decide +kernel)


end Koala7039.Projection.Cases
