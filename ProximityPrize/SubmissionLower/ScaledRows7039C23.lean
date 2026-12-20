import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet23 : Device := ⟨⟨99, 136, 38, 38, 15, 23, 367⟩, 25000000, 15⟩

private def cML_z23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_z23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem hMF_z23 : cFastB 38 38 15 174 38 38 = 384 := by decide +kernel
private theorem hsB_z23 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_z23 : buildCMid 38 38 15 174 (nmin (136 + 1) 38) 0 = cML_z23 := by decide +kernel
private theorem hRL_z23 : buildRInf 15 384 200 1 = rIL_z23 := by decide +kernel
private theorem hPK_z23_0 : pluckerChunk 136 38 38 15 174 15 19 cML_z23 rIL_z23 384 40 172 0 0 = (606394, 11629898) := by decide +kernel
private theorem hPK_z23_1 : pluckerChunk 136 38 38 15 174 15 19 cML_z23 rIL_z23 384 40 132 606394 11629898 = (1777791, 58768611) := by decide +kernel
private theorem hPK_z23_2 : pluckerChunk 136 38 38 15 174 15 19 cML_z23 rIL_z23 384 40 92 1777791 58768611 = (2334831, 102543965) := by decide +kernel
private theorem hPK_z23_3 : pluckerChunk 136 38 38 15 174 15 19 cML_z23 rIL_z23 384 40 52 2334831 102543965 = (2391507, 108789778) := by decide +kernel
private theorem hPK_z23_4 : pluckerChunk 136 38 38 15 174 15 19 cML_z23 rIL_z23 384 40 12 2391507 108789778 = (2391507, 108789778) := by decide +kernel
private theorem hPK_z23_5 : pluckerChunk 136 38 38 15 174 15 19 cML_z23 rIL_z23 384 12 0 2391507 108789778 = (2391507, 108789778) := by decide +kernel
private theorem hPK_z23 : pluckerUGFast 136 38 38 15 174 15 = (2391507, 108789778) := by
  apply pluckerUGFast_of_chunk hMF_z23 hsB_z23 hML_z23 hRL_z23
  rw [show 38 + 174 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_0]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_1]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_2]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_3]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_4]
  exact hPK_z23_5
private def cML_v23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_v23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363]
private theorem hMF_v23 : cFastB 38 38 15 174 38 38 = 384 := by decide +kernel
private theorem hsB_v23 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_v23 : buildCMid 38 38 15 174 (nmin (136 + 1) 38) 0 = cML_v23 := by decide +kernel
private theorem hRL_v23 : buildRInf 23 384 200 1 = rIL_v23 := by decide +kernel
private theorem hTS_v23 : triStatsFast 136 38 38 15 = (45312, 3498400, 1093968) := by decide +kernel
private theorem hTR_v23_0 : triRankChunk 99 38 38 15 80 57 0 = 410752 := by decide +kernel
private theorem hTR_v23_1 : triRankChunk 99 38 38 15 57 0 410752 = 1321440 := by decide +kernel
private theorem hTR_v23 : triRankFastB 99 136 38 38 15 = 1321440 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_v23_0]
  exact hTR_v23_1
private theorem hPK_v23_0 : pluckerChunk 136 38 38 15 174 23 19 cML_v23 rIL_v23 384 40 172 0 0 = (559454, 15210630) := by decide +kernel
private theorem hPK_v23_1 : pluckerChunk 136 38 38 15 174 23 19 cML_v23 rIL_v23 384 40 132 559454 15210630 = (1605178, 65674696) := by decide +kernel
private theorem hPK_v23_2 : pluckerChunk 136 38 38 15 174 23 19 cML_v23 rIL_v23 384 40 92 1605178 65674696 = (2036648, 102735914) := by decide +kernel
private theorem hPK_v23_3 : pluckerChunk 136 38 38 15 174 23 19 cML_v23 rIL_v23 384 40 52 2036648 102735914 = (2054484, 104826954) := by decide +kernel
private theorem hPK_v23_4 : pluckerChunk 136 38 38 15 174 23 19 cML_v23 rIL_v23 384 40 12 2054484 104826954 = (2054484, 104826954) := by decide +kernel
private theorem hPK_v23_5 : pluckerChunk 136 38 38 15 174 23 19 cML_v23 rIL_v23 384 12 0 2054484 104826954 = (2054484, 104826954) := by decide +kernel
private theorem hPK_v23 : pluckerUGFast 136 38 38 15 174 23 = (2054484, 104826954) := by
  apply pluckerUGFast_of_chunk hMF_v23 hsB_v23 hML_v23 hRL_v23
  rw [show 38 + 174 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_0]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_1]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_2]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_3]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_4]
  exact hPK_v23_5

theorem entry23_2901 : proved 2901 3200 sheet23 := by
  change skewCheck 2901 3200 25000000 15 ⟨99, 136, 38, 38, 15, 23, 367⟩ = true
  exact skewCheck_of_vals hTS_v23 hTR_v23 hPK_z23 hPK_v23 (by decide +kernel)

def sheet51 : Device := ⟨⟨77, 105, 32, 32, 12, 5, 125⟩, 8500000, 12⟩

private def cML_z51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_z51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem hMF_z51 : cFastB 32 32 12 137 32 32 = 273 := by decide +kernel
private theorem hsB_z51 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem hML_z51 : buildCMid 32 32 12 137 (nmin (105 + 1) 32) 0 = cML_z51 := by decide +kernel
private theorem hRL_z51 : buildRInf 12 273 200 1 = rIL_z51 := by decide +kernel
private theorem hPK_z51_0 : pluckerChunk 105 32 32 12 137 12 16 cML_z51 rIL_z51 273 40 129 0 0 = (397278, 6870050) := by decide +kernel
private theorem hPK_z51_1 : pluckerChunk 105 32 32 12 137 12 16 cML_z51 rIL_z51 273 40 89 397278 6870050 = (898658, 27671990) := by decide +kernel
private theorem hPK_z51_2 : pluckerChunk 105 32 32 12 137 12 16 cML_z51 rIL_z51 273 40 49 898658 27671990 = (993342, 34705121) := by decide +kernel
private theorem hPK_z51_3 : pluckerChunk 105 32 32 12 137 12 16 cML_z51 rIL_z51 273 40 9 993342 34705121 = (993342, 34705121) := by decide +kernel
private theorem hPK_z51_4 : pluckerChunk 105 32 32 12 137 12 16 cML_z51 rIL_z51 273 9 0 993342 34705121 = (993342, 34705121) := by decide +kernel
private theorem hPK_z51 : pluckerUGFast 105 32 32 12 137 12 = (993342, 34705121) := by
  apply pluckerUGFast_of_chunk hMF_z51 hsB_z51 hML_z51 hRL_z51
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_3]
  exact hPK_z51_4
private def cML_v51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_v51 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261]
private theorem hMF_v51 : cFastB 32 32 12 137 32 32 = 273 := by decide +kernel
private theorem hsB_v51 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem hML_v51 : buildCMid 32 32 12 137 (nmin (105 + 1) 32) 0 = cML_v51 := by decide +kernel
private theorem hRL_v51 : buildRInf 5 273 200 1 = rIL_v51 := by decide +kernel
private theorem hTS_v51 : triStatsFast 105 32 32 12 = (24570, 1479569, 493948) := by decide +kernel
private theorem hTR_v51_0 : triRankChunk 77 32 32 12 80 26 0 = 392144 := by decide +kernel
private theorem hTR_v51_1 : triRankChunk 77 32 32 12 26 0 392144 = 556091 := by decide +kernel
private theorem hTR_v51 : triRankFastB 77 105 32 32 12 = 556091 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v51_0]
  exact hTR_v51_1
private theorem hPK_v51_0 : pluckerChunk 105 32 32 12 137 5 16 cML_v51 rIL_v51 273 40 129 0 0 = (436064, 4352820) := by decide +kernel
private theorem hPK_v51_1 : pluckerChunk 105 32 32 12 137 5 16 cML_v51 rIL_v51 273 40 89 436064 4352820 = (1038328, 23969256) := by decide +kernel
private theorem hPK_v51_2 : pluckerChunk 105 32 32 12 137 5 16 cML_v51 rIL_v51 273 40 49 1038328 23969256 = (1212528, 35727835) := by decide +kernel
private theorem hPK_v51_3 : pluckerChunk 105 32 32 12 137 5 16 cML_v51 rIL_v51 273 40 9 1212528 35727835 = (1212817, 35756558) := by decide +kernel
private theorem hPK_v51_4 : pluckerChunk 105 32 32 12 137 5 16 cML_v51 rIL_v51 273 9 0 1212817 35756558 = (1212817, 35756558) := by decide +kernel
private theorem hPK_v51 : pluckerUGFast 105 32 32 12 137 5 = (1212817, 35756558) := by
  apply pluckerUGFast_of_chunk hMF_v51 hsB_v51 hML_v51 hRL_v51
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_3]
  exact hPK_v51_4

theorem entry51_2341 : proved 2341 2600 sheet51 := by
  change skewCheck 2341 2600 8500000 12 ⟨77, 105, 32, 32, 12, 5, 125⟩ = true
  exact skewCheck_of_vals hTS_v51 hTR_v51 hPK_z51 hPK_v51 (by decide +kernel)

def sheet79 : Device := ⟨⟨69, 94, 29, 29, 12, 14, 74⟩, 229, 0⟩

private def cML_z79 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_z79 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem hMF_z79 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem hsB_z79 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_z79 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_z79 := by decide +kernel
private theorem hRL_z79 : buildRInf 0 234 200 1 = rIL_z79 := by decide +kernel
private theorem hPK_z79_0 : pluckerChunk 94 29 29 12 123 0 15 cML_z79 rIL_z79 234 40 112 0 0 = (382560, 1828919) := by decide +kernel
private theorem hPK_z79_1 : pluckerChunk 94 29 29 12 123 0 15 cML_z79 rIL_z79 234 40 72 382560 1828919 = (879893, 14235617) := by decide +kernel
private theorem hPK_z79_2 : pluckerChunk 94 29 29 12 123 0 15 cML_z79 rIL_z79 234 40 32 879893 14235617 = (1016464, 22274635) := by decide +kernel
private theorem hPK_z79_3 : pluckerChunk 94 29 29 12 123 0 15 cML_z79 rIL_z79 234 32 0 1016464 22274635 = (1016577, 22284796) := by decide +kernel
private theorem hPK_z79 : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk hMF_z79 hsB_z79 hML_z79 hRL_z79
  rw [show 29 + 123 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z79_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z79_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z79_2]
  exact hPK_z79_3
private def cML_v79 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_v79 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem hMF_v79 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem hsB_v79 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_v79 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_v79 := by decide +kernel
private theorem hRL_v79 : buildRInf 14 234 200 1 = rIL_v79 := by decide +kernel
private theorem hTS_v79 : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel
private theorem hTR_v79_0 : triRankChunk 69 29 29 12 80 15 0 = 342449 := by decide +kernel
private theorem hTR_v79_1 : triRankChunk 69 29 29 12 15 0 342449 = 382008 := by decide +kernel
private theorem hTR_v79 : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_v79_0]
  exact hTR_v79_1
private theorem hPK_v79_0 : pluckerChunk 94 29 29 12 123 14 15 cML_v79 rIL_v79 234 40 112 0 0 = (306280, 6146357) := by decide +kernel
private theorem hPK_v79_1 : pluckerChunk 94 29 29 12 123 14 15 cML_v79 rIL_v79 234 40 72 306280 6146357 = (603800, 19500411) := by decide +kernel
private theorem hPK_v79_2 : pluckerChunk 94 29 29 12 123 14 15 cML_v79 rIL_v79 234 40 32 603800 19500411 = (622092, 20874023) := by decide +kernel
private theorem hPK_v79_3 : pluckerChunk 94 29 29 12 123 14 15 cML_v79 rIL_v79 234 32 0 622092 20874023 = (622092, 20874023) := by decide +kernel
private theorem hPK_v79 : pluckerUGFast 94 29 29 12 123 14 = (622092, 20874023) := by
  apply pluckerUGFast_of_chunk hMF_v79 hsB_v79 hML_v79 hRL_v79
  rw [show 29 + 123 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v79_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v79_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v79_2]
  exact hPK_v79_3

theorem entry79_3201 : proved 3201 3429 sheet79 := by
  change skewCheck 3201 3429 229 0 ⟨69, 94, 29, 29, 12, 14, 74⟩ = true
  exact skewCheck_of_vals hTS_v79 hTR_v79 hPK_z79 hPK_v79 (by decide +kernel)

def sheet107 : Device := ⟨⟨60, 82, 25, 25, 11, 10, 76⟩, 279, 1⟩

private def cML_z107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_z107 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem hMF_z107 : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem hsB_z107 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_z107 : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_z107 := by decide +kernel
private theorem hRL_z107 : buildRInf 1 180 200 1 = rIL_z107 := by decide +kernel
private theorem hPK_z107_0 : pluckerChunk 82 25 25 11 107 1 13 cML_z107 rIL_z107 180 40 92 0 0 = (275322, 1861761) := by decide +kernel
private theorem hPK_z107_1 : pluckerChunk 82 25 25 11 107 1 13 cML_z107 rIL_z107 180 40 52 275322 1861761 = (536656, 9821340) := by decide +kernel
private theorem hPK_z107_2 : pluckerChunk 82 25 25 11 107 1 13 cML_z107 rIL_z107 180 40 12 536656 9821340 = (563916, 11472971) := by decide +kernel
private theorem hPK_z107_3 : pluckerChunk 82 25 25 11 107 1 13 cML_z107 rIL_z107 180 12 0 563916 11472971 = (563916, 11472971) := by decide +kernel
private theorem hPK_z107 : pluckerUGFast 82 25 25 11 107 1 = (563916, 11472971) := by
  apply pluckerUGFast_of_chunk hMF_z107 hsB_z107 hML_z107 hRL_z107
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z107_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z107_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z107_2]
  exact hPK_z107_3
private def cML_v107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_v107 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem hMF_v107 : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem hsB_v107 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_v107 : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_v107 := by decide +kernel
private theorem hRL_v107 : buildRInf 10 180 200 1 = rIL_v107 := by decide +kernel
private theorem hTS_v107 : triStatsFast 82 25 25 11 = (12690, 596850, 202752) := by decide +kernel
private theorem hTR_v107_0 : triRankChunk 60 25 25 11 80 3 0 = 223085 := by decide +kernel
private theorem hTR_v107_1 : triRankChunk 60 25 25 11 3 0 223085 = 223670 := by decide +kernel
private theorem hTR_v107 : triRankFastB 60 82 25 25 11 = 223670 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v107_0]
  exact hTR_v107_1
private theorem hPK_v107_0 : pluckerChunk 82 25 25 11 107 10 13 cML_v107 rIL_v107 180 40 92 0 0 = (229659, 3954476) := by decide +kernel
private theorem hPK_v107_1 : pluckerChunk 82 25 25 11 107 10 13 cML_v107 rIL_v107 180 40 52 229659 3954476 = (391555, 10834709) := by decide +kernel
private theorem hPK_v107_2 : pluckerChunk 82 25 25 11 107 10 13 cML_v107 rIL_v107 180 40 12 391555 10834709 = (393128, 10948936) := by decide +kernel
private theorem hPK_v107_3 : pluckerChunk 82 25 25 11 107 10 13 cML_v107 rIL_v107 180 12 0 393128 10948936 = (393128, 10948936) := by decide +kernel
private theorem hPK_v107 : pluckerUGFast 82 25 25 11 107 10 = (393128, 10948936) := by
  apply pluckerUGFast_of_chunk hMF_v107 hsB_v107 hML_v107 hRL_v107
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v107_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v107_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v107_2]
  exact hPK_v107_3

theorem entry107_3201 : proved 3201 3429 sheet107 := by
  change skewCheck 3201 3429 279 1 ⟨60, 82, 25, 25, 11, 10, 76⟩ = true
  exact skewCheck_of_vals hTS_v107 hTR_v107 hPK_z107 hPK_v107 (by decide +kernel)

def sheet135 : Device := ⟨⟨52, 71, 21, 21, 8, 3, 87⟩, 139, 0⟩

private def cML_z135 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z135 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_z135 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_z135 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z135 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_z135 := by decide +kernel
private theorem hRL_z135 : buildRInf 0 126 200 1 = rIL_z135 := by decide +kernel
private theorem hPK_z135_0 : pluckerChunk 71 21 21 8 92 0 11 cML_z135 rIL_z135 126 40 73 0 0 = (184643, 1215240) := by decide +kernel
private theorem hPK_z135_1 : pluckerChunk 71 21 21 8 92 0 11 cML_z135 rIL_z135 126 40 33 184643 1215240 = (310802, 5140646) := by decide +kernel
private theorem hPK_z135_2 : pluckerChunk 71 21 21 8 92 0 11 cML_z135 rIL_z135 126 33 0 310802 5140646 = (313918, 5326452) := by decide +kernel
private theorem hPK_z135 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk hMF_z135 hsB_z135 hML_z135 hRL_z135
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z135_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z135_1]
  exact hPK_z135_2
private def cML_v135 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v135 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem hMF_v135 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_v135 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v135 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_v135 := by decide +kernel
private theorem hRL_v135 : buildRInf 3 126 200 1 = rIL_v135 := by decide +kernel
private theorem hTS_v135 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem hTR_v135_0 : triRankChunk 52 21 21 8 72 0 0 = 119474 := by decide +kernel
private theorem hTR_v135 : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  exact hTR_v135_0
private theorem hPK_v135_0 : pluckerChunk 71 21 21 8 92 3 11 cML_v135 rIL_v135 126 40 73 0 0 = (169428, 1836981) := by decide +kernel
private theorem hPK_v135_1 : pluckerChunk 71 21 21 8 92 3 11 cML_v135 rIL_v135 126 40 33 169428 1836981 = (263594, 5246022) := by decide +kernel
private theorem hPK_v135_2 : pluckerChunk 71 21 21 8 92 3 11 cML_v135 rIL_v135 126 33 0 263594 5246022 = (263823, 5261111) := by decide +kernel
private theorem hPK_v135 : pluckerUGFast 71 21 21 8 92 3 = (263823, 5261111) := by
  apply pluckerUGFast_of_chunk hMF_v135 hsB_v135 hML_v135 hRL_v135
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v135_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v135_1]
  exact hPK_v135_2

theorem entry135_2341 : proved 2341 2600 sheet135 := by
  change skewCheck 2341 2600 139 0 ⟨52, 71, 21, 21, 8, 3, 87⟩ = true
  exact skewCheck_of_vals hTS_v135 hTR_v135 hPK_z135 hPK_v135 (by decide +kernel)

def sheet163 : Device := ⟨⟨42, 57, 17, 17, 6, 2, 77⟩, 289, 0⟩

private def cML_z163 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z163 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z163 : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem hsB_z163 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z163 : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_z163 := by decide +kernel
private theorem hRL_z163 : buildRInf 0 84 200 1 = rIL_z163 := by decide +kernel
private theorem hPK_z163_0 : pluckerChunk 57 17 17 6 74 0 9 cML_z163 rIL_z163 84 40 51 0 0 = (100890, 796901) := by decide +kernel
private theorem hPK_z163_1 : pluckerChunk 57 17 17 6 74 0 9 cML_z163 rIL_z163 84 40 11 100890 796901 = (135180, 1859713) := by decide +kernel
private theorem hPK_z163_2 : pluckerChunk 57 17 17 6 74 0 9 cML_z163 rIL_z163 84 11 0 135180 1859713 = (135180, 1859713) := by decide +kernel
private theorem hPK_z163 : pluckerUGFast 57 17 17 6 74 0 = (135180, 1859713) := by
  apply pluckerUGFast_of_chunk hMF_z163 hsB_z163 hML_z163 hRL_z163
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z163_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z163_1]
  exact hPK_z163_2
private def cML_v163 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v163 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem hMF_v163 : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem hsB_v163 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v163 : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_v163 := by decide +kernel
private theorem hRL_v163 : buildRInf 2 84 200 1 = rIL_v163 := by decide +kernel
private theorem hTS_v163 : triStatsFast 57 17 17 6 = (4158, 135506, 43708) := by decide +kernel
private theorem hTR_v163_0 : triRankChunk 42 17 17 6 58 0 0 = 52359 := by decide +kernel
private theorem hTR_v163 : triRankFastB 42 57 17 17 6 = 52359 := by
  apply triRankFastB_of_chunk
  exact hTR_v163_0
private theorem hPK_v163_0 : pluckerChunk 57 17 17 6 74 2 9 cML_v163 rIL_v163 84 40 51 0 0 = (92529, 1010030) := by decide +kernel
private theorem hPK_v163_1 : pluckerChunk 57 17 17 6 74 2 9 cML_v163 rIL_v163 84 40 11 92529 1010030 = (116922, 1841300) := by decide +kernel
private theorem hPK_v163_2 : pluckerChunk 57 17 17 6 74 2 9 cML_v163 rIL_v163 84 11 0 116922 1841300 = (116922, 1841300) := by decide +kernel
private theorem hPK_v163 : pluckerUGFast 57 17 17 6 74 2 = (116922, 1841300) := by
  apply pluckerUGFast_of_chunk hMF_v163 hsB_v163 hML_v163 hRL_v163
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v163_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v163_1]
  exact hPK_v163_2

theorem entry163_2601 : proved 2601 2750 sheet163 := by
  change skewCheck 2601 2750 289 0 ⟨42, 57, 17, 17, 6, 2, 77⟩ = true
  exact skewCheck_of_vals hTS_v163 hTR_v163 hPK_z163 hPK_v163 (by decide +kernel)

def sheet191 : Device := ⟨⟨36, 49, 15, 15, 6, 0, 77⟩, 319, 0⟩

private def cML_z191 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z191 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z191 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_z191 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z191 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_z191 := by decide +kernel
private theorem hRL_z191 : buildRInf 0 70 200 1 = rIL_z191 := by decide +kernel
private theorem hPK_z191_0 : pluckerChunk 49 15 15 6 64 0 8 cML_z191 rIL_z191 70 40 39 0 0 = (70158, 583307) := by decide +kernel
private theorem hPK_z191_1 : pluckerChunk 49 15 15 6 64 0 8 cML_z191 rIL_z191 70 39 0 70158 583307 = (83574, 986505) := by decide +kernel
private theorem hPK_z191 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk hMF_z191 hsB_z191 hML_z191 hRL_z191
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z191_0]
  exact hPK_z191_1
private def cML_v191 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v191 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_v191 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_v191 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v191 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_v191 := by decide +kernel
private theorem hRL_v191 : buildRInf 0 70 200 1 = rIL_v191 := by decide +kernel
private theorem hTS_v191 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_v191_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_v191 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_v191_0
private theorem hPK_v191_0 : pluckerChunk 49 15 15 6 64 0 8 cML_v191 rIL_v191 70 40 39 0 0 = (70158, 583307) := by decide +kernel
private theorem hPK_v191_1 : pluckerChunk 49 15 15 6 64 0 8 cML_v191 rIL_v191 70 39 0 70158 583307 = (83574, 986505) := by decide +kernel
private theorem hPK_v191 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk hMF_v191 hsB_v191 hML_v191 hRL_v191
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v191_0]
  exact hPK_v191_1

theorem entry191_2341 : proved 2341 2600 sheet191 := by
  change skewCheck 2341 2600 319 0 ⟨36, 49, 15, 15, 6, 0, 77⟩ = true
  exact skewCheck_of_vals hTS_v191 hTR_v191 hPK_z191 hPK_v191 (by decide +kernel)

def sheet219 : Device := ⟨⟨31, 42, 12, 12, 4, 1, 101⟩, 229, 0⟩

private def cML_z219 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z219 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z219 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_z219 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z219 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_z219 := by decide +kernel
private theorem hRL_z219 : buildRInf 0 45 200 1 = rIL_z219 := by decide +kernel
private theorem hPK_z219_0 : pluckerChunk 42 12 12 4 54 0 6 cML_z219 rIL_z219 45 40 26 0 0 = (37196, 338886) := by decide +kernel
private theorem hPK_z219_1 : pluckerChunk 42 12 12 4 54 0 6 cML_z219 rIL_z219 45 26 0 37196 338886 = (39660, 414787) := by decide +kernel
private theorem hPK_z219 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk hMF_z219 hsB_z219 hML_z219 hRL_z219
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z219_0]
  exact hPK_z219_1
private def cML_v219 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v219 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem hMF_v219 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_v219 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v219 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_v219 := by decide +kernel
private theorem hRL_v219 : buildRInf 1 45 200 1 = rIL_v219 := by decide +kernel
private theorem hTS_v219 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem hTR_v219_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem hTR_v219 : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact hTR_v219_0
private theorem hPK_v219_0 : pluckerChunk 42 12 12 4 54 1 6 cML_v219 rIL_v219 45 40 26 0 0 = (34403, 362713) := by decide +kernel
private theorem hPK_v219_1 : pluckerChunk 42 12 12 4 54 1 6 cML_v219 rIL_v219 45 26 0 34403 362713 = (35918, 411976) := by decide +kernel
private theorem hPK_v219 : pluckerUGFast 42 12 12 4 54 1 = (35918, 411976) := by
  apply pluckerUGFast_of_chunk hMF_v219 hsB_v219 hML_v219 hRL_v219
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v219_0]
  exact hPK_v219_1

theorem entry219_3201 : proved 3201 3429 sheet219 := by
  change skewCheck 3201 3429 229 0 ⟨31, 42, 12, 12, 4, 1, 101⟩ = true
  exact skewCheck_of_vals hTS_v219 hTR_v219 hPK_z219 hPK_v219 (by decide +kernel)


end Koala7039.Projection.Cases
