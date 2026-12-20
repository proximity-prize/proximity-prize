import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet9 : Device := ⟨⟨115, 156, 49, 49, 21, 45, 183⟩, 229, 0⟩

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_z9 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_z9 : cFastB 49 49 21 205 49 49 = 638 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 638 = 25 := by decide +kernel
private theorem hML_z9 : buildCMid 49 49 21 205 (nmin (156 + 1) 49) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 0 638 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 156 49 49 21 205 0 25 cML_z9 rIL_z9 638 40 214 0 0 = (823851, 3312468) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 156 49 49 21 205 0 25 cML_z9 rIL_z9 638 40 174 823851 3312468 = (3780352, 39562229) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 156 49 49 21 205 0 25 cML_z9 rIL_z9 638 40 134 3780352 39562229 = (6041037, 135152775) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 156 49 49 21 205 0 25 cML_z9 rIL_z9 638 40 94 6041037 135152775 = (7283608, 235488139) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 156 49 49 21 205 0 25 cML_z9 rIL_z9 638 40 54 7283608 235488139 = (7590618, 270839508) := by decide +kernel
private theorem hPK_z9_5 : pluckerChunk 156 49 49 21 205 0 25 cML_z9 rIL_z9 638 40 14 7590618 270839508 = (7591302, 270941109) := by decide +kernel
private theorem hPK_z9_6 : pluckerChunk 156 49 49 21 205 0 25 cML_z9 rIL_z9 638 14 0 7591302 270941109 = (7591302, 270941109) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 156 49 49 21 205 0 = (7591302, 270941109) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 49 + 205 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_5]
  exact hPK_z9_6
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_v9 : cFastB 49 49 21 205 49 49 = 638 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 638 = 25 := by decide +kernel
private theorem hML_v9 : buildCMid 49 49 21 205 (nmin (156 + 1) 49) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 45 638 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 156 49 49 21 = (84535, 7594114, 2653728) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 115 49 49 21 80 77 0 = 644885 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 115 49 49 21 77 0 644885 = 2849181 := by decide +kernel
private theorem hTR_v9 : triRankFastB 115 156 49 49 21 = 2849181 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 156 49 49 21 205 45 25 cML_v9 rIL_v9 638 40 214 0 0 = (556101, 27273258) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 156 49 49 21 205 45 25 cML_v9 rIL_v9 638 40 174 556101 27273258 = (2260394, 133498917) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 156 49 49 21 205 45 25 cML_v9 rIL_v9 638 40 134 2260394 133498917 = (3037564, 210219316) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 156 49 49 21 205 45 25 cML_v9 rIL_v9 638 40 94 3037564 210219316 = (3086939, 216700697) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 156 49 49 21 205 45 25 cML_v9 rIL_v9 638 40 54 3086939 216700697 = (3086939, 216700697) := by decide +kernel
private theorem hPK_v9_5 : pluckerChunk 156 49 49 21 205 45 25 cML_v9 rIL_v9 638 40 14 3086939 216700697 = (3086939, 216700697) := by decide +kernel
private theorem hPK_v9_6 : pluckerChunk 156 49 49 21 205 45 25 cML_v9 rIL_v9 638 14 0 3086939 216700697 = (3086939, 216700697) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 156 49 49 21 205 45 = (3086939, 216700697) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 49 + 205 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_5]
  exact hPK_v9_6

theorem entry9_2751 : proved 2751 2900 sheet9 := by
  change skewCheck 2751 2900 229 0 ⟨115, 156, 49, 49, 21, 45, 183⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

def sheet37 : Device := ⟨⟨81, 111, 32, 32, 11, 10, 172⟩, 8500000, 11⟩

private def cML_z37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_z37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem hMF_z37 : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem hsB_z37 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem hML_z37 : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_z37 := by decide +kernel
private theorem hRL_z37 : buildRInf 11 264 200 1 = rIL_z37 := by decide +kernel
private theorem hPK_z37_0 : pluckerChunk 111 32 32 11 143 11 16 cML_z37 rIL_z37 264 40 135 0 0 = (425133, 6964540) := by decide +kernel
private theorem hPK_z37_1 : pluckerChunk 111 32 32 11 143 11 16 cML_z37 rIL_z37 264 40 95 425133 6964540 = (982613, 29800980) := by decide +kernel
private theorem hPK_z37_2 : pluckerChunk 111 32 32 11 143 11 16 cML_z37 rIL_z37 264 40 55 982613 29800980 = (1127483, 40729140) := by decide +kernel
private theorem hPK_z37_3 : pluckerChunk 111 32 32 11 143 11 16 cML_z37 rIL_z37 264 40 15 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem hPK_z37_4 : pluckerChunk 111 32 32 11 143 11 16 cML_z37 rIL_z37 264 15 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem hPK_z37 : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk hMF_z37 hsB_z37 hML_z37 hRL_z37
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_3]
  exact hPK_z37_4
private def cML_v37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_v37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_v37 : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem hsB_v37 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem hML_v37 : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_v37 := by decide +kernel
private theorem hRL_v37 : buildRInf 10 264 200 1 = rIL_v37 := by decide +kernel
private theorem hTS_v37 : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel
private theorem hTR_v37_0 : triRankChunk 81 32 32 11 80 32 0 = 355519 := by decide +kernel
private theorem hTR_v37_1 : triRankChunk 81 32 32 11 32 0 355519 = 605285 := by decide +kernel
private theorem hTR_v37 : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v37_0]
  exact hTR_v37_1
private theorem hPK_v37_0 : pluckerChunk 111 32 32 11 143 10 16 cML_v37 rIL_v37 264 40 135 0 0 = (430480, 6608444) := by decide +kernel
private theorem hPK_v37_1 : pluckerChunk 111 32 32 11 143 10 16 cML_v37 rIL_v37 264 40 95 430480 6608444 = (1000319, 29303782) := by decide +kernel
private theorem hPK_v37_2 : pluckerChunk 111 32 32 11 143 10 16 cML_v37 rIL_v37 264 40 55 1000319 29303782 = (1155694, 40894200) := by decide +kernel
private theorem hPK_v37_3 : pluckerChunk 111 32 32 11 143 10 16 cML_v37 rIL_v37 264 40 15 1155694 40894200 = (1155703, 40895186) := by decide +kernel
private theorem hPK_v37_4 : pluckerChunk 111 32 32 11 143 10 16 cML_v37 rIL_v37 264 15 0 1155703 40895186 = (1155703, 40895186) := by decide +kernel
private theorem hPK_v37 : pluckerUGFast 111 32 32 11 143 10 = (1155703, 40895186) := by
  apply pluckerUGFast_of_chunk hMF_v37 hsB_v37 hML_v37 hRL_v37
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_3]
  exact hPK_v37_4

theorem entry37_2751 : proved 2751 2900 sheet37 := by
  change skewCheck 2751 2900 8500000 11 ⟨81, 111, 32, 32, 11, 10, 172⟩ = true
  exact skewCheck_of_vals hTS_v37 hTR_v37 hPK_z37 hPK_v37 (by decide +kernel)

def sheet65 : Device := ⟨⟨74, 101, 31, 31, 13, 10, 97⟩, 269, 2⟩

private def cML_z65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z65 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem hMF_z65 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem hsB_z65 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z65 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_z65 := by decide +kernel
private theorem hRL_z65 : buildRInf 2 266 200 1 = rIL_z65 := by decide +kernel
private theorem hPK_z65_0 : pluckerChunk 101 31 31 13 132 2 16 cML_z65 rIL_z65 266 40 123 0 0 = (430295, 2910574) := by decide +kernel
private theorem hPK_z65_1 : pluckerChunk 101 31 31 13 132 2 16 cML_z65 rIL_z65 266 40 83 430295 2910574 = (1031824, 19567945) := by decide +kernel
private theorem hPK_z65_2 : pluckerChunk 101 31 31 13 132 2 16 cML_z65 rIL_z65 266 40 43 1031824 19567945 = (1217174, 31172608) := by decide +kernel
private theorem hPK_z65_3 : pluckerChunk 101 31 31 13 132 2 16 cML_z65 rIL_z65 266 40 3 1217174 31172608 = (1218130, 31261451) := by decide +kernel
private theorem hPK_z65_4 : pluckerChunk 101 31 31 13 132 2 16 cML_z65 rIL_z65 266 3 0 1218130 31261451 = (1218130, 31261451) := by decide +kernel
private theorem hPK_z65 : pluckerUGFast 101 31 31 13 132 2 = (1218130, 31261451) := by
  apply pluckerUGFast_of_chunk hMF_z65 hsB_z65 hML_z65 hRL_z65
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z65_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z65_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z65_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z65_3]
  exact hPK_z65_4
private def cML_v65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v65 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_v65 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem hsB_v65 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v65 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_v65 := by decide +kernel
private theorem hRL_v65 : buildRInf 10 266 200 1 = rIL_v65 := by decide +kernel
private theorem hTS_v65 : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := by decide +kernel
private theorem hTR_v65_0 : triRankChunk 74 31 31 13 80 22 0 = 388353 := by decide +kernel
private theorem hTR_v65_1 : triRankChunk 74 31 31 13 22 0 388353 = 499146 := by decide +kernel
private theorem hTR_v65 : triRankFastB 74 101 31 31 13 = 499146 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v65_0]
  exact hTR_v65_1
private theorem hPK_v65_0 : pluckerChunk 101 31 31 13 132 10 16 cML_v65 rIL_v65 266 40 123 0 0 = (384706, 5918335) := by decide +kernel
private theorem hPK_v65_1 : pluckerChunk 101 31 31 13 132 10 16 cML_v65 rIL_v65 266 40 83 384706 5918335 = (853066, 24514155) := by decide +kernel
private theorem hPK_v65_2 : pluckerChunk 101 31 31 13 132 10 16 cML_v65 rIL_v65 266 40 43 853066 24514155 = (932982, 30265888) := by decide +kernel
private theorem hPK_v65_3 : pluckerChunk 101 31 31 13 132 10 16 cML_v65 rIL_v65 266 40 3 932982 30265888 = (932982, 30265888) := by decide +kernel
private theorem hPK_v65_4 : pluckerChunk 101 31 31 13 132 10 16 cML_v65 rIL_v65 266 3 0 932982 30265888 = (932982, 30265888) := by decide +kernel
private theorem hPK_v65 : pluckerUGFast 101 31 31 13 132 10 = (932982, 30265888) := by
  apply pluckerUGFast_of_chunk hMF_v65 hsB_v65 hML_v65 hRL_v65
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v65_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v65_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v65_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v65_3]
  exact hPK_v65_4

theorem entry65_2341 : proved 2341 2600 sheet65 := by
  change skewCheck 2341 2600 269 2 ⟨74, 101, 31, 31, 13, 10, 97⟩ = true
  exact skewCheck_of_vals hTS_v65 hTR_v65 hPK_z65 hPK_v65 (by decide +kernel)

def sheet93 : Device := ⟨⟨63, 86, 26, 26, 10, 5, 107⟩, 179, 2⟩

private def cML_z93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_z93 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem hMF_z93 : cFastB 26 26 10 112 26 26 = 187 := by decide +kernel
private theorem hsB_z93 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_z93 : buildCMid 26 26 10 112 (nmin (86 + 1) 26) 0 = cML_z93 := by decide +kernel
private theorem hRL_z93 : buildRInf 2 187 200 1 = rIL_z93 := by decide +kernel
private theorem hPK_z93_0 : pluckerChunk 86 26 26 10 112 2 13 cML_z93 rIL_z93 187 40 98 0 0 = (291912, 2313395) := by decide +kernel
private theorem hPK_z93_1 : pluckerChunk 86 26 26 10 112 2 13 cML_z93 rIL_z93 187 40 58 291912 2313395 = (578906, 11542603) := by decide +kernel
private theorem hPK_z93_2 : pluckerChunk 86 26 26 10 112 2 13 cML_z93 rIL_z93 187 40 18 578906 11542603 = (613705, 13729571) := by decide +kernel
private theorem hPK_z93_3 : pluckerChunk 86 26 26 10 112 2 13 cML_z93 rIL_z93 187 18 0 613705 13729571 = (613705, 13729571) := by decide +kernel
private theorem hPK_z93 : pluckerUGFast 86 26 26 10 112 2 = (613705, 13729571) := by
  apply pluckerUGFast_of_chunk hMF_z93 hsB_z93 hML_z93 hRL_z93
  rw [show 26 + 112 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z93_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z93_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z93_2]
  exact hPK_z93_3
private def cML_v93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_v93 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem hMF_v93 : cFastB 26 26 10 112 26 26 = 187 := by decide +kernel
private theorem hsB_v93 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_v93 : buildCMid 26 26 10 112 (nmin (86 + 1) 26) 0 = cML_v93 := by decide +kernel
private theorem hRL_v93 : buildRInf 5 187 200 1 = rIL_v93 := by decide +kernel
private theorem hTS_v93 : triStatsFast 86 26 26 10 = (13838, 681802, 226446) := by decide +kernel
private theorem hTR_v93_0 : triRankChunk 63 26 26 10 80 7 0 = 251932 := by decide +kernel
private theorem hTR_v93_1 : triRankChunk 63 26 26 10 7 0 251932 = 256846 := by decide +kernel
private theorem hTR_v93 : triRankFastB 63 86 26 26 10 = 256846 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v93_0]
  exact hTR_v93_1
private theorem hPK_v93_0 : pluckerChunk 86 26 26 10 112 5 13 cML_v93 rIL_v93 187 40 98 0 0 = (275809, 3180789) := by decide +kernel
private theorem hPK_v93_1 : pluckerChunk 86 26 26 10 112 5 13 cML_v93 rIL_v93 187 40 58 275809 3180789 = (522749, 12341969) := by decide +kernel
private theorem hPK_v93_2 : pluckerChunk 86 26 26 10 112 5 13 cML_v93 rIL_v93 187 40 18 522749 12341969 = (540799, 13551874) := by decide +kernel
private theorem hPK_v93_3 : pluckerChunk 86 26 26 10 112 5 13 cML_v93 rIL_v93 187 18 0 540799 13551874 = (540799, 13551874) := by decide +kernel
private theorem hPK_v93 : pluckerUGFast 86 26 26 10 112 5 = (540799, 13551874) := by
  apply pluckerUGFast_of_chunk hMF_v93 hsB_v93 hML_v93 hRL_v93
  rw [show 26 + 112 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v93_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v93_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v93_2]
  exact hPK_v93_3

theorem entry93_2341 : proved 2341 2600 sheet93 := by
  change skewCheck 2341 2600 179 2 ⟨63, 86, 26, 26, 10, 5, 107⟩ = true
  exact skewCheck_of_vals hTS_v93 hTR_v93 hPK_z93 hPK_v93 (by decide +kernel)

def sheet121 : Device := ⟨⟨56, 77, 22, 22, 7, 2, 125⟩, 8500000, 7⟩

private def cML_z121 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_z121 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_z121 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_z121 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_z121 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_z121 := by decide +kernel
private theorem hRL_z121 : buildRInf 7 128 200 1 = rIL_z121 := by decide +kernel
private theorem hPK_z121_0 : pluckerChunk 77 22 22 7 99 7 11 cML_z121 rIL_z121 128 40 81 0 0 = (173752, 2672797) := by decide +kernel
private theorem hPK_z121_1 : pluckerChunk 77 22 22 7 99 7 11 cML_z121 rIL_z121 128 40 41 173752 2672797 = (271536, 6733639) := by decide +kernel
private theorem hPK_z121_2 : pluckerChunk 77 22 22 7 99 7 11 cML_z121 rIL_z121 128 40 1 271536 6733639 = (271695, 6745155) := by decide +kernel
private theorem hPK_z121_3 : pluckerChunk 77 22 22 7 99 7 11 cML_z121 rIL_z121 128 1 0 271695 6745155 = (271695, 6745155) := by decide +kernel
private theorem hPK_z121 : pluckerUGFast 77 22 22 7 99 7 = (271695, 6745155) := by
  apply pluckerUGFast_of_chunk hMF_z121 hsB_z121 hML_z121 hRL_z121
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z121_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z121_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z121_2]
  exact hPK_z121_3
private def cML_v121 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_v121 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_v121 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_v121 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_v121 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_v121 := by decide +kernel
private theorem hRL_v121 : buildRInf 2 128 200 1 = rIL_v121 := by decide +kernel
private theorem hTS_v121 : triStatsFast 77 22 22 7 = (8576, 375648, 115332) := by decide +kernel
private theorem hTR_v121_0 : triRankChunk 56 22 22 7 78 0 0 = 141968 := by decide +kernel
private theorem hTR_v121 : triRankFastB 56 77 22 22 7 = 141968 := by
  apply triRankFastB_of_chunk
  exact hTR_v121_0
private theorem hPK_v121_0 : pluckerChunk 77 22 22 7 99 2 11 cML_v121 rIL_v121 128 40 81 0 0 = (194535, 1833981) := by decide +kernel
private theorem hPK_v121_1 : pluckerChunk 77 22 22 7 99 2 11 cML_v121 rIL_v121 128 40 41 194535 1833981 = (329933, 6654603) := by decide +kernel
private theorem hPK_v121_2 : pluckerChunk 77 22 22 7 99 2 11 cML_v121 rIL_v121 128 40 1 329933 6654603 = (333972, 6915631) := by decide +kernel
private theorem hPK_v121_3 : pluckerChunk 77 22 22 7 99 2 11 cML_v121 rIL_v121 128 1 0 333972 6915631 = (333972, 6915631) := by decide +kernel
private theorem hPK_v121 : pluckerUGFast 77 22 22 7 99 2 = (333972, 6915631) := by
  apply pluckerUGFast_of_chunk hMF_v121 hsB_v121 hML_v121 hRL_v121
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v121_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v121_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v121_2]
  exact hPK_v121_3

theorem entry121_2751 : proved 2751 2900 sheet121 := by
  change skewCheck 2751 2900 8500000 7 ⟨56, 77, 22, 22, 7, 2, 125⟩ = true
  exact skewCheck_of_vals hTS_v121 hTR_v121 hPK_z121 hPK_v121 (by decide +kernel)

def sheet149 : Device := ⟨⟨47, 64, 19, 19, 7, 1, 89⟩, 179, 1⟩

private def cML_z149 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_z149 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_z149 : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem hsB_z149 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_z149 : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_z149 := by decide +kernel
private theorem hRL_z149 : buildRInf 1 104 200 1 = rIL_z149 := by decide +kernel
private theorem hPK_z149_0 : pluckerChunk 64 19 19 7 83 1 10 cML_z149 rIL_z149 104 40 62 0 0 = (134806, 1186184) := by decide +kernel
private theorem hPK_z149_1 : pluckerChunk 64 19 19 7 83 1 10 cML_z149 rIL_z149 104 40 22 134806 1186184 = (196486, 3227116) := by decide +kernel
private theorem hPK_z149_2 : pluckerChunk 64 19 19 7 83 1 10 cML_z149 rIL_z149 104 22 0 196486 3227116 = (196486, 3227116) := by decide +kernel
private theorem hPK_z149 : pluckerUGFast 64 19 19 7 83 1 = (196486, 3227116) := by
  apply pluckerUGFast_of_chunk hMF_z149 hsB_z149 hML_z149 hRL_z149
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z149_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z149_1]
  exact hPK_z149_2
private def cML_v149 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_v149 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_v149 : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem hsB_v149 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_v149 : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_v149 := by decide +kernel
private theorem hRL_v149 : buildRInf 1 104 200 1 = rIL_v149 := by decide +kernel
private theorem hTS_v149 : triStatsFast 64 19 19 7 = (5772, 211120, 68372) := by decide +kernel
private theorem hTR_v149_0 : triRankChunk 47 19 19 7 65 0 0 = 80835 := by decide +kernel
private theorem hTR_v149 : triRankFastB 47 64 19 19 7 = 80835 := by
  apply triRankFastB_of_chunk
  exact hTR_v149_0
private theorem hPK_v149_0 : pluckerChunk 64 19 19 7 83 1 10 cML_v149 rIL_v149 104 40 62 0 0 = (134806, 1186184) := by decide +kernel
private theorem hPK_v149_1 : pluckerChunk 64 19 19 7 83 1 10 cML_v149 rIL_v149 104 40 22 134806 1186184 = (196486, 3227116) := by decide +kernel
private theorem hPK_v149_2 : pluckerChunk 64 19 19 7 83 1 10 cML_v149 rIL_v149 104 22 0 196486 3227116 = (196486, 3227116) := by decide +kernel
private theorem hPK_v149 : pluckerUGFast 64 19 19 7 83 1 = (196486, 3227116) := by
  apply pluckerUGFast_of_chunk hMF_v149 hsB_v149 hML_v149 hRL_v149
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v149_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v149_1]
  exact hPK_v149_2

theorem entry149_2341 : proved 2341 2600 sheet149 := by
  change skewCheck 2341 2600 179 1 ⟨47, 64, 19, 19, 7, 1, 89⟩ = true
  exact skewCheck_of_vals hTS_v149 hTR_v149 hPK_z149 hPK_v149 (by decide +kernel)

def sheet177 : Device := ⟨⟨40, 55, 16, 16, 6, 3, 74⟩, 319, 0⟩

private def cML_z177 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z177 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_z177 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem hsB_z177 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z177 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_z177 := by decide +kernel
private theorem hRL_z177 : buildRInf 0 77 200 1 = rIL_z177 := by decide +kernel
private theorem hPK_z177_0 : pluckerChunk 55 16 16 6 71 0 8 cML_z177 rIL_z177 77 40 47 0 0 = (89603, 733096) := by decide +kernel
private theorem hPK_z177_1 : pluckerChunk 55 16 16 6 71 0 8 cML_z177 rIL_z177 77 40 7 89603 733096 = (115747, 1547490) := by decide +kernel
private theorem hPK_z177_2 : pluckerChunk 55 16 16 6 71 0 8 cML_z177 rIL_z177 77 7 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem hPK_z177 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk hMF_z177 hsB_z177 hML_z177 hRL_z177
  rw [show 16 + 71 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z177_0]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z177_1]
  exact hPK_z177_2
private def cML_v177 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v177 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72]
private theorem hMF_v177 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem hsB_v177 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v177 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_v177 := by decide +kernel
private theorem hRL_v177 : buildRInf 3 77 200 1 = rIL_v177 := by decide +kernel
private theorem hTS_v177 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem hTR_v177_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem hTR_v177 : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact hTR_v177_0
private theorem hPK_v177_0 : pluckerChunk 55 16 16 6 71 3 8 cML_v177 rIL_v177 77 40 47 0 0 = (78414, 978629) := by decide +kernel
private theorem hPK_v177_1 : pluckerChunk 55 16 16 6 71 3 8 cML_v177 rIL_v177 77 40 7 78414 978629 = (93744, 1520966) := by decide +kernel
private theorem hPK_v177_2 : pluckerChunk 55 16 16 6 71 3 8 cML_v177 rIL_v177 77 7 0 93744 1520966 = (93744, 1520966) := by decide +kernel
private theorem hPK_v177 : pluckerUGFast 55 16 16 6 71 3 = (93744, 1520966) := by
  apply pluckerUGFast_of_chunk hMF_v177 hsB_v177 hML_v177 hRL_v177
  rw [show 16 + 71 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v177_0]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v177_1]
  exact hPK_v177_2

theorem entry177_2901 : proved 2901 3200 sheet177 := by
  change skewCheck 2901 3200 319 0 ⟨40, 55, 16, 16, 6, 3, 74⟩ = true
  exact skewCheck_of_vals hTS_v177 hTR_v177 hPK_z177 hPK_v177 (by decide +kernel)

def sheet205 : Device := ⟨⟨33, 45, 12, 12, 4, 0, 211⟩, 229, 0⟩

private def cML_z205 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z205 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z205 : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem hsB_z205 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z205 : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_z205 := by decide +kernel
private theorem hRL_z205 : buildRInf 0 45 200 1 = rIL_z205 := by decide +kernel
private theorem hPK_z205_0 : pluckerChunk 45 12 12 4 57 0 6 cML_z205 rIL_z205 45 40 29 0 0 = (41576, 390528) := by decide +kernel
private theorem hPK_z205_1 : pluckerChunk 45 12 12 4 57 0 6 cML_z205 rIL_z205 45 29 0 41576 390528 = (45591, 517846) := by decide +kernel
private theorem hPK_z205 : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk hMF_z205 hsB_z205 hML_z205 hRL_z205
  rw [show 12 + 57 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z205_0]
  exact hPK_z205_1
private def cML_v205 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v205 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v205 : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem hsB_v205 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v205 : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_v205 := by decide +kernel
private theorem hRL_v205 : buildRInf 0 45 200 1 = rIL_v205 := by decide +kernel
private theorem hTS_v205 : triStatsFast 45 12 12 4 = (1800, 45705, 13210) := by decide +kernel
private theorem hTR_v205_0 : triRankChunk 33 12 12 4 46 0 0 = 18115 := by decide +kernel
private theorem hTR_v205 : triRankFastB 33 45 12 12 4 = 18115 := by
  apply triRankFastB_of_chunk
  exact hTR_v205_0
private theorem hPK_v205_0 : pluckerChunk 45 12 12 4 57 0 6 cML_v205 rIL_v205 45 40 29 0 0 = (41576, 390528) := by decide +kernel
private theorem hPK_v205_1 : pluckerChunk 45 12 12 4 57 0 6 cML_v205 rIL_v205 45 29 0 41576 390528 = (45591, 517846) := by decide +kernel
private theorem hPK_v205 : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk hMF_v205 hsB_v205 hML_v205 hRL_v205
  rw [show 12 + 57 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v205_0]
  exact hPK_v205_1

theorem entry205_2601 : proved 2601 2750 sheet205 := by
  change skewCheck 2601 2750 229 0 ⟨33, 45, 12, 12, 4, 0, 211⟩ = true
  exact skewCheck_of_vals hTS_v205 hTR_v205 hPK_z205 hPK_v205 (by decide +kernel)


end Koala7039.Projection.Cases
