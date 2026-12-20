import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet10 : Device := ⟨⟨151, 206, 63, 63, 26, 89, 479⟩, 499, 3⟩

private def cML_z10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_z10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_z10 : cFastB 63 63 26 269 63 63 = 1026 := by decide +kernel
private theorem hsB_z10 : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem hML_z10 : buildCMid 63 63 26 269 (nmin (206 + 1) 63) 0 = cML_z10 := by decide +kernel
private theorem hRL_z10 : buildRInf 3 1026 200 1 = rIL_z10 := by decide +kernel
private theorem hPK_z10_0 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 292 0 0 = (1103501, 7734004) := by decide +kernel
private theorem hPK_z10_1 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 252 1103501 7734004 = (6688384, 78252822) := by decide +kernel
private theorem hPK_z10_2 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 212 6688384 78252822 = (12376774, 283618743) := by decide +kernel
private theorem hPK_z10_3 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 172 12376774 283618743 = (16470254, 587632523) := by decide +kernel
private theorem hPK_z10_4 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 132 16470254 587632523 = (18922134, 865359903) := by decide +kernel
private theorem hPK_z10_5 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 92 18922134 865359903 = (19797189, 996537808) := by decide +kernel
private theorem hPK_z10_6 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 52 19797189 996537808 = (19840649, 1004457133) := by decide +kernel
private theorem hPK_z10_7 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 40 12 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
private theorem hPK_z10_8 : pluckerChunk 206 63 63 26 269 3 32 cML_z10 rIL_z10 1026 12 0 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
private theorem hPK_z10 : pluckerUGFast 206 63 63 26 269 3 = (19840649, 1004457133) := by
  apply pluckerUGFast_of_chunk hMF_z10 hsB_z10 hML_z10 hRL_z10
  rw [show 63 + 269 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_0]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_1]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_2]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_3]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_4]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_5]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_6]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_7]
  exact hPK_z10_8
private def cML_v10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_v10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v10 : cFastB 63 63 26 269 63 63 = 1026 := by decide +kernel
private theorem hsB_v10 : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem hML_v10 : buildCMid 63 63 26 269 (nmin (206 + 1) 63) 0 = cML_v10 := by decide +kernel
private theorem hRL_v10 : buildRInf 89 1026 200 1 = rIL_v10 := by decide +kernel
private theorem hTS_v10 : triStatsFast 206 63 63 26 = (180063, 21289671, 7252245) := by decide +kernel
private theorem hTR_v10_0 : triRankChunk 151 63 63 26 80 127 0 = 722315 := by decide +kernel
private theorem hTR_v10_1 : triRankChunk 151 63 63 26 80 47 722315 = 5971554 := by decide +kernel
private theorem hTR_v10_2 : triRankChunk 151 63 63 26 47 0 5971554 = 7931280 := by decide +kernel
private theorem hTR_v10 : triRankFastB 151 206 63 63 26 = 7931280 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_1]
  exact hTR_v10_2
private theorem hPK_v10_0 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 292 0 0 = (591801, 55060836) := by decide +kernel
private theorem hPK_v10_1 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 252 591801 55060836 = (3202534, 317611706) := by decide +kernel
private theorem hPK_v10_2 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 212 3202534 317611706 = (4911819, 543078649) := by decide +kernel
private theorem hPK_v10_3 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 172 4911819 543078649 = (5191129, 589657244) := by decide +kernel
private theorem hPK_v10_4 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 132 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem hPK_v10_5 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 92 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem hPK_v10_6 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 52 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem hPK_v10_7 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 40 12 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem hPK_v10_8 : pluckerChunk 206 63 63 26 269 89 32 cML_v10 rIL_v10 1026 12 0 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem hPK_v10 : pluckerUGFast 206 63 63 26 269 89 = (5191129, 589657244) := by
  apply pluckerUGFast_of_chunk hMF_v10 hsB_v10 hML_v10 hRL_v10
  rw [show 63 + 269 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_0]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_1]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_2]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_3]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_4]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_5]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_6]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_7]
  exact hPK_v10_8

theorem entry10_2601 : proved 2601 2900 sheet10 := by
  change skewCheck 2601 2900 499 3 ⟨151, 206, 63, 63, 26, 89, 479⟩ = true
  exact skewCheck_of_vals hTS_v10 hTR_v10 hPK_z10 hPK_v10 (by decide +kernel)

def sheet26 : Device := ⟨⟨115, 157, 47, 47, 21, 20, 151⟩, 25000, 15⟩

private def cML_z26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_z26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem hMF_z26 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem hsB_z26 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_z26 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_z26 := by decide +kernel
private theorem hRL_z26 : buildRInf 15 594 200 1 = rIL_z26 := by decide +kernel
private theorem hPK_z26_0 : pluckerChunk 157 47 47 21 204 15 24 cML_z26 rIL_z26 594 40 211 0 0 = (740551, 14089787) := by decide +kernel
private theorem hPK_z26_1 : pluckerChunk 157 47 47 21 204 15 24 cML_z26 rIL_z26 594 40 171 740551 14089787 = (3070387, 91552986) := by decide +kernel
private theorem hPK_z26_2 : pluckerChunk 157 47 47 21 204 15 24 cML_z26 rIL_z26 594 40 131 3070387 91552986 = (4531587, 195607966) := by decide +kernel
private theorem hPK_z26_3 : pluckerChunk 157 47 47 21 204 15 24 cML_z26 rIL_z26 594 40 91 4531587 195607966 = (5048947, 251531396) := by decide +kernel
private theorem hPK_z26_4 : pluckerChunk 157 47 47 21 204 15 24 cML_z26 rIL_z26 594 40 51 5048947 251531396 = (5059104, 252962376) := by decide +kernel
private theorem hPK_z26_5 : pluckerChunk 157 47 47 21 204 15 24 cML_z26 rIL_z26 594 40 11 5059104 252962376 = (5059104, 252962376) := by decide +kernel
private theorem hPK_z26_6 : pluckerChunk 157 47 47 21 204 15 24 cML_z26 rIL_z26 594 11 0 5059104 252962376 = (5059104, 252962376) := by decide +kernel
private theorem hPK_z26 : pluckerUGFast 157 47 47 21 204 15 = (5059104, 252962376) := by
  apply pluckerUGFast_of_chunk hMF_z26 hsB_z26 hML_z26 hRL_z26
  rw [show 47 + 204 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_5]
  exact hPK_z26_6
private def cML_v26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_v26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560]
private theorem hMF_v26 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem hsB_v26 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_v26 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_v26 := by decide +kernel
private theorem hRL_v26 : buildRInf 20 594 200 1 = rIL_v26 := by decide +kernel
private theorem hTS_v26 : triStatsFast 157 47 47 21 = (79893, 7180371, 2418218) := by decide +kernel
private theorem hTR_v26_0 : triRankChunk 115 47 47 21 80 78 0 = 565555 := by decide +kernel
private theorem hTR_v26_1 : triRankChunk 115 47 47 21 78 0 565555 = 2691910 := by decide +kernel
private theorem hTR_v26 : triRankFastB 115 157 47 47 21 = 2691910 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_v26_0]
  exact hTR_v26_1
private theorem hPK_v26_0 : pluckerChunk 157 47 47 21 204 20 24 cML_v26 rIL_v26 594 40 211 0 0 = (710801, 17079347) := by decide +kernel
private theorem hPK_v26_1 : pluckerChunk 157 47 47 21 204 20 24 cML_v26 rIL_v26 594 40 171 710801 17079347 = (2914771, 102202434) := by decide +kernel
private theorem hPK_v26_2 : pluckerChunk 157 47 47 21 204 20 24 cML_v26 rIL_v26 594 40 131 2914771 102202434 = (4242851, 204077254) := by decide +kernel
private theorem hPK_v26_3 : pluckerChunk 157 47 47 21 204 20 24 cML_v26 rIL_v26 594 40 91 4242851 204077254 = (4638020, 248607762) := by decide +kernel
private theorem hPK_v26_4 : pluckerChunk 157 47 47 21 204 20 24 cML_v26 rIL_v26 594 40 51 4638020 248607762 = (4639206, 248783330) := by decide +kernel
private theorem hPK_v26_5 : pluckerChunk 157 47 47 21 204 20 24 cML_v26 rIL_v26 594 40 11 4639206 248783330 = (4639206, 248783330) := by decide +kernel
private theorem hPK_v26_6 : pluckerChunk 157 47 47 21 204 20 24 cML_v26 rIL_v26 594 11 0 4639206 248783330 = (4639206, 248783330) := by decide +kernel
private theorem hPK_v26 : pluckerUGFast 157 47 47 21 204 20 = (4639206, 248783330) := by
  apply pluckerUGFast_of_chunk hMF_v26 hsB_v26 hML_v26 hRL_v26
  rw [show 47 + 204 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_5]
  exact hPK_v26_6

theorem entry26_2031 : proved 2031 2600 sheet26 := by
  change skewCheck 2031 2600 25000 15 ⟨115, 157, 47, 47, 21, 20, 151⟩ = true
  exact skewCheck_of_vals hTS_v26 hTR_v26 hPK_z26 hPK_v26 (by decide +kernel)

def sheet42 : Device := ⟨⟨88, 120, 37, 37, 16, 26, 173⟩, 189, 0⟩

private def cML_z42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_z42 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361]
private theorem hMF_z42 : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem hsB_z42 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem hML_z42 : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_z42 := by decide +kernel
private theorem hRL_z42 : buildRInf 0 374 200 1 = rIL_z42 := by decide +kernel
private theorem hPK_z42_0 : pluckerChunk 120 37 37 16 157 0 19 cML_z42 rIL_z42 374 40 154 0 0 = (601553, 2460273) := by decide +kernel
private theorem hPK_z42_1 : pluckerChunk 120 37 37 16 157 0 19 cML_z42 rIL_z42 374 40 114 601553 2460273 = (1841295, 25448125) := by decide +kernel
private theorem hPK_z42_2 : pluckerChunk 120 37 37 16 157 0 19 cML_z42 rIL_z42 374 40 74 1841295 25448125 = (2511495, 61983745) := by decide +kernel
private theorem hPK_z42_3 : pluckerChunk 120 37 37 16 157 0 19 cML_z42 rIL_z42 374 40 34 2511495 61983745 = (2641987, 73368782) := by decide +kernel
private theorem hPK_z42_4 : pluckerChunk 120 37 37 16 157 0 19 cML_z42 rIL_z42 374 34 0 2641987 73368782 = (2641987, 73368782) := by decide +kernel
private theorem hPK_z42 : pluckerUGFast 120 37 37 16 157 0 = (2641987, 73368782) := by
  apply pluckerUGFast_of_chunk hMF_z42 hsB_z42 hML_z42 hRL_z42
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_3]
  exact hPK_z42_4
private def cML_v42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_v42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363]
private theorem hMF_v42 : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem hsB_v42 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem hML_v42 : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_v42 := by decide +kernel
private theorem hRL_v42 : buildRInf 26 374 200 1 = rIL_v42 := by decide +kernel
private theorem hTS_v42 : triStatsFast 120 37 37 16 = (38335, 2642684, 908208) := by decide +kernel
private theorem hTR_v42_0 : triRankChunk 88 37 37 16 80 41 0 = 480926 := by decide +kernel
private theorem hTR_v42_1 : triRankChunk 88 37 37 16 41 0 480926 = 987322 := by decide +kernel
private theorem hTR_v42 : triRankFastB 88 120 37 37 16 = 987322 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_v42_0]
  exact hTR_v42_1
private theorem hPK_v42_0 : pluckerChunk 120 37 37 16 157 26 19 cML_v42 rIL_v42 374 40 154 0 0 = (448185, 13556677) := by decide +kernel
private theorem hPK_v42_1 : pluckerChunk 120 37 37 16 157 26 19 cML_v42 rIL_v42 374 40 114 448185 13556677 = (1179469, 51043855) := by decide +kernel
private theorem hPK_v42_2 : pluckerChunk 120 37 37 16 157 26 19 cML_v42 rIL_v42 374 40 74 1179469 51043855 = (1340630, 64745649) := by decide +kernel
private theorem hPK_v42_3 : pluckerChunk 120 37 37 16 157 26 19 cML_v42 rIL_v42 374 40 34 1340630 64745649 = (1340630, 64745649) := by decide +kernel
private theorem hPK_v42_4 : pluckerChunk 120 37 37 16 157 26 19 cML_v42 rIL_v42 374 34 0 1340630 64745649 = (1340630, 64745649) := by decide +kernel
private theorem hPK_v42 : pluckerUGFast 120 37 37 16 157 26 = (1340630, 64745649) := by
  apply pluckerUGFast_of_chunk hMF_v42 hsB_v42 hML_v42 hRL_v42
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_3]
  exact hPK_v42_4

theorem entry42_2031 : proved 2031 2600 sheet42 := by
  change skewCheck 2031 2600 189 0 ⟨88, 120, 37, 37, 16, 26, 173⟩ = true
  exact skewCheck_of_vals hTS_v42 hTR_v42 hPK_z42 hPK_v42 (by decide +kernel)

def sheet58 : Device := ⟨⟨72, 98, 31, 31, 14, 11, 97⟩, 99, 0⟩

private def cML_z58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_z58 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256]
private theorem hMF_z58 : cFastB 31 31 14 129 31 31 = 270 := by decide +kernel
private theorem hsB_z58 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_z58 : buildCMid 31 31 14 129 (nmin (98 + 1) 31) 0 = cML_z58 := by decide +kernel
private theorem hRL_z58 : buildRInf 0 270 200 1 = rIL_z58 := by decide +kernel
private theorem hPK_z58_0 : pluckerChunk 98 31 31 14 129 0 16 cML_z58 rIL_z58 270 40 120 0 0 = (429966, 1930677) := by decide +kernel
private theorem hPK_z58_1 : pluckerChunk 98 31 31 14 129 0 16 cML_z58 rIL_z58 270 40 80 429966 1930677 = (1060627, 16442394) := by decide +kernel
private theorem hPK_z58_2 : pluckerChunk 98 31 31 14 129 0 16 cML_z58 rIL_z58 270 40 40 1060627 16442394 = (1270773, 28597631) := by decide +kernel
private theorem hPK_z58_3 : pluckerChunk 98 31 31 14 129 0 16 cML_z58 rIL_z58 270 40 0 1270773 28597631 = (1273193, 28809185) := by decide +kernel
private theorem hPK_z58 : pluckerUGFast 98 31 31 14 129 0 = (1273193, 28809185) := by
  apply pluckerUGFast_of_chunk hMF_z58 hsB_z58 hML_z58 hRL_z58
  rw [show 31 + 129 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z58_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z58_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z58_2]
  exact hPK_z58_3
private def cML_v58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_v58 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264]
private theorem hMF_v58 : cFastB 31 31 14 129 31 31 = 270 := by decide +kernel
private theorem hsB_v58 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_v58 : buildCMid 31 31 14 129 (nmin (98 + 1) 31) 0 = cML_v58 := by decide +kernel
private theorem hRL_v58 : buildRInf 11 270 200 1 = rIL_v58 := by decide +kernel
private theorem hTS_v58 : triStatsFast 98 31 31 14 = (22545, 1273275, 448195) := by decide +kernel
private theorem hTR_v58_0 : triRankChunk 72 31 31 14 80 19 0 = 398553 := by decide +kernel
private theorem hTR_v58_1 : triRankChunk 72 31 31 14 19 0 398553 = 475209 := by decide +kernel
private theorem hTR_v58 : triRankFastB 72 98 31 31 14 = 475209 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_v58_0]
  exact hTR_v58_1
private theorem hPK_v58_0 : pluckerChunk 98 31 31 14 129 11 16 cML_v58 rIL_v58 270 40 120 0 0 = (366550, 6002865) := by decide +kernel
private theorem hPK_v58_1 : pluckerChunk 98 31 31 14 129 11 16 cML_v58 rIL_v58 270 40 80 366550 6002865 = (798150, 23474765) := by decide +kernel
private theorem hPK_v58_2 : pluckerChunk 98 31 31 14 129 11 16 cML_v58 rIL_v58 270 40 40 798150 23474765 = (855055, 27567428) := by decide +kernel
private theorem hPK_v58_3 : pluckerChunk 98 31 31 14 129 11 16 cML_v58 rIL_v58 270 40 0 855055 27567428 = (855055, 27567428) := by decide +kernel
private theorem hPK_v58 : pluckerUGFast 98 31 31 14 129 11 = (855055, 27567428) := by
  apply pluckerUGFast_of_chunk hMF_v58 hsB_v58 hML_v58 hRL_v58
  rw [show 31 + 129 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v58_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v58_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v58_2]
  exact hPK_v58_3

theorem entry58_2901 : proved 2901 3322 sheet58 := by
  change skewCheck 2901 3322 99 0 ⟨72, 98, 31, 31, 14, 11, 97⟩ = true
  exact skewCheck_of_vals hTS_v58 hTR_v58 hPK_z58 hPK_v58 (by decide +kernel)

def sheet74 : Device := ⟨⟨55, 75, 23, 23, 10, 5, 129⟩, 129, 0⟩

private def cML_z74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_z74 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem hMF_z74 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem hsB_z74 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_z74 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_z74 := by decide +kernel
private theorem hRL_z74 : buildRInf 0 154 200 1 = rIL_z74 := by decide +kernel
private theorem hPK_z74_0 : pluckerChunk 75 23 23 10 98 0 12 cML_z74 rIL_z74 154 40 81 0 0 = (228082, 1346012) := by decide +kernel
private theorem hPK_z74_1 : pluckerChunk 75 23 23 10 98 0 12 cML_z74 rIL_z74 154 40 41 228082 1346012 = (416340, 6892654) := by decide +kernel
private theorem hPK_z74_2 : pluckerChunk 75 23 23 10 98 0 12 cML_z74 rIL_z74 154 40 1 416340 6892654 = (427518, 7546789) := by decide +kernel
private theorem hPK_z74_3 : pluckerChunk 75 23 23 10 98 0 12 cML_z74 rIL_z74 154 1 0 427518 7546789 = (427518, 7546789) := by decide +kernel
private theorem hPK_z74 : pluckerUGFast 75 23 23 10 98 0 = (427518, 7546789) := by
  apply pluckerUGFast_of_chunk hMF_z74 hsB_z74 hML_z74 hRL_z74
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z74_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z74_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z74_2]
  exact hPK_z74_3
private def cML_v74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_v74 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem hMF_v74 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem hsB_v74 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_v74 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_v74 := by decide +kernel
private theorem hRL_v74 : buildRInf 5 154 200 1 = rIL_v74 := by decide +kernel
private theorem hTS_v74 : triStatsFast 75 23 23 10 = (9933, 427581, 145662) := by decide +kernel
private theorem hTR_v74_0 : triRankChunk 55 23 23 10 76 0 0 = 161025 := by decide +kernel
private theorem hTR_v74 : triRankFastB 55 75 23 23 10 = 161025 := by
  apply triRankFastB_of_chunk
  exact hTR_v74_0
private theorem hPK_v74_0 : pluckerChunk 75 23 23 10 98 5 12 cML_v74 rIL_v74 154 40 81 0 0 = (201642, 2510246) := by decide +kernel
private theorem hPK_v74_1 : pluckerChunk 75 23 23 10 98 5 12 cML_v74 rIL_v74 154 40 41 201642 2510246 = (329452, 7327664) := by decide +kernel
private theorem hPK_v74_2 : pluckerChunk 75 23 23 10 98 5 12 cML_v74 rIL_v74 154 40 1 329452 7327664 = (330274, 7383022) := by decide +kernel
private theorem hPK_v74_3 : pluckerChunk 75 23 23 10 98 5 12 cML_v74 rIL_v74 154 1 0 330274 7383022 = (330274, 7383022) := by decide +kernel
private theorem hPK_v74 : pluckerUGFast 75 23 23 10 98 5 = (330274, 7383022) := by
  apply pluckerUGFast_of_chunk hMF_v74 hsB_v74 hML_v74 hRL_v74
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v74_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v74_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v74_2]
  exact hPK_v74_3

theorem entry74_2031 : proved 2031 2600 sheet74 := by
  change skewCheck 2031 2600 129 0 ⟨55, 75, 23, 23, 10, 5, 129⟩ = true
  exact skewCheck_of_vals hTS_v74 hTR_v74 hPK_z74 hPK_v74 (by decide +kernel)

def sheet90 : Device := ⟨⟨48, 66, 18, 18, 6, 1, 110⟩, 8500000, 6⟩

private def cML_z90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_z90 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem hMF_z90 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem hsB_z90 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_z90 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_z90 := by decide +kernel
private theorem hRL_z90 : buildRInf 6 91 200 1 = rIL_z90 := by decide +kernel
private theorem hPK_z90_0 : pluckerChunk 66 18 18 6 84 6 9 cML_z90 rIL_z90 91 40 62 0 0 = (108707, 1693481) := by decide +kernel
private theorem hPK_z90_1 : pluckerChunk 66 18 18 6 84 6 9 cML_z90 rIL_z90 91 40 22 108707 1693481 = (143552, 3093699) := by decide +kernel
private theorem hPK_z90_2 : pluckerChunk 66 18 18 6 84 6 9 cML_z90 rIL_z90 91 22 0 143552 3093699 = (143552, 3093699) := by decide +kernel
private theorem hPK_z90 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := by
  apply pluckerUGFast_of_chunk hMF_z90 hsB_z90 hML_z90 hRL_z90
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z90_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z90_1]
  exact hPK_z90_2
private def cML_v90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_v90 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v90 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem hsB_v90 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_v90 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_v90 := by decide +kernel
private theorem hRL_v90 : buildRInf 1 91 200 1 = rIL_v90 := by decide +kernel
private theorem hTS_v90 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := by decide +kernel
private theorem hTR_v90_0 : triRankChunk 48 18 18 6 67 0 0 = 75607 := by decide +kernel
private theorem hTR_v90 : triRankFastB 48 66 18 18 6 = 75607 := by
  apply triRankFastB_of_chunk
  exact hTR_v90_0
private theorem hPK_v90_0 : pluckerChunk 66 18 18 6 84 1 9 cML_v90 rIL_v90 91 40 62 0 0 = (126069, 1178955) := by decide +kernel
private theorem hPK_v90_1 : pluckerChunk 66 18 18 6 84 1 9 cML_v90 rIL_v90 91 40 22 126069 1178955 = (183568, 3179653) := by decide +kernel
private theorem hPK_v90_2 : pluckerChunk 66 18 18 6 84 1 9 cML_v90 rIL_v90 91 22 0 183568 3179653 = (183572, 3179914) := by decide +kernel
private theorem hPK_v90 : pluckerUGFast 66 18 18 6 84 1 = (183572, 3179914) := by
  apply pluckerUGFast_of_chunk hMF_v90 hsB_v90 hML_v90 hRL_v90
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v90_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v90_1]
  exact hPK_v90_2

theorem entry90_2901 : proved 2901 3322 sheet90 := by
  change skewCheck 2901 3322 8500000 6 ⟨48, 66, 18, 18, 6, 1, 110⟩ = true
  exact skewCheck_of_vals hTS_v90 hTR_v90 hPK_z90 hPK_v90 (by decide +kernel)

def sheet106 : Device := ⟨⟨40, 55, 15, 15, 5, 1, 158⟩, 25000, 5⟩

private def cML_z106 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_z106 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65]
private theorem hMF_z106 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem hsB_z106 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_z106 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_z106 := by decide +kernel
private theorem hRL_z106 : buildRInf 5 66 200 1 = rIL_z106 := by decide +kernel
private theorem hPK_z106_0 : pluckerChunk 55 15 15 5 70 5 8 cML_z106 rIL_z106 66 40 45 0 0 = (63692, 966906) := by decide +kernel
private theorem hPK_z106_1 : pluckerChunk 55 15 15 5 70 5 8 cML_z106 rIL_z106 66 40 5 63692 966906 = (72762, 1313263) := by decide +kernel
private theorem hPK_z106_2 : pluckerChunk 55 15 15 5 70 5 8 cML_z106 rIL_z106 66 5 0 72762 1313263 = (72762, 1313263) := by decide +kernel
private theorem hPK_z106 : pluckerUGFast 55 15 15 5 70 5 = (72762, 1313263) := by
  apply pluckerUGFast_of_chunk hMF_z106 hsB_z106 hML_z106 hRL_z106
  rw [show 15 + 70 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z106_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z106_1]
  exact hPK_z106_2
private def cML_v106 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_v106 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v106 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem hsB_v106 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_v106 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_v106 := by decide +kernel
private theorem hRL_v106 : buildRInf 1 66 200 1 = rIL_v106 := by decide +kernel
private theorem hTS_v106 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem hTR_v106_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem hTR_v106 : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact hTR_v106_0
private theorem hPK_v106_0 : pluckerChunk 55 15 15 5 70 1 8 cML_v106 rIL_v106 66 40 45 0 0 = (74652, 770035) := by decide +kernel
private theorem hPK_v106_1 : pluckerChunk 55 15 15 5 70 1 8 cML_v106 rIL_v106 66 40 5 74652 770035 = (91760, 1349470) := by decide +kernel
private theorem hPK_v106_2 : pluckerChunk 55 15 15 5 70 1 8 cML_v106 rIL_v106 66 5 0 91760 1349470 = (91760, 1349470) := by decide +kernel
private theorem hPK_v106 : pluckerUGFast 55 15 15 5 70 1 = (91760, 1349470) := by
  apply pluckerUGFast_of_chunk hMF_v106 hsB_v106 hML_v106 hRL_v106
  rw [show 15 + 70 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v106_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v106_1]
  exact hPK_v106_2

theorem entry106_3201 : proved 3201 3322 sheet106 := by
  change skewCheck 3201 3322 25000 5 ⟨40, 55, 15, 15, 5, 1, 158⟩ = true
  exact skewCheck_of_vals hTS_v106 hTR_v106 hPK_z106 hPK_v106 (by decide +kernel)


end Koala7039.Projection.Cases
