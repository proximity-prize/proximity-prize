import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet27 : Device := ⟨⟨96, 131, 39, 39, 14, 10, 131⟩, 8500000, 14⟩

private def cML_z27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_z27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_z27 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem hsB_z27 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_z27 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_z27 := by decide +kernel
private theorem hRL_z27 : buildRInf 14 390 200 1 = rIL_z27 := by decide +kernel
private theorem hPK_z27_0 : pluckerChunk 131 39 39 14 170 14 19 cML_z27 rIL_z27 390 40 169 0 0 = (578840, 10540961) := by decide +kernel
private theorem hPK_z27_1 : pluckerChunk 131 39 39 14 170 14 19 cML_z27 rIL_z27 390 40 129 578840 10540961 = (1709515, 54050300) := by decide +kernel
private theorem hPK_z27_2 : pluckerChunk 131 39 39 14 170 14 19 cML_z27 rIL_z27 390 40 89 1709515 54050300 = (2216400, 92854928) := by decide +kernel
private theorem hPK_z27_3 : pluckerChunk 131 39 39 14 170 14 19 cML_z27 rIL_z27 390 40 49 2216400 92854928 = (2253118, 96823426) := by decide +kernel
private theorem hPK_z27_4 : pluckerChunk 131 39 39 14 170 14 19 cML_z27 rIL_z27 390 40 9 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem hPK_z27_5 : pluckerChunk 131 39 39 14 170 14 19 cML_z27 rIL_z27 390 9 0 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem hPK_z27 : pluckerUGFast 131 39 39 14 170 14 = (2253118, 96823426) := by
  apply pluckerUGFast_of_chunk hMF_z27 hsB_z27 hML_z27 hRL_z27
  rw [show 39 + 170 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_0]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_1]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_2]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_3]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_4]
  exact hPK_z27_5
private def cML_v27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_v27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387]
private theorem hMF_v27 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem hsB_v27 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_v27 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_v27 := by decide +kernel
private theorem hRL_v27 : buildRInf 10 390 200 1 = rIL_v27 := by decide +kernel
private theorem hTS_v27 : triStatsFast 131 39 39 14 = (43875, 3286985, 1070470) := by decide +kernel
private theorem hTR_v27_0 : triRankChunk 96 39 39 14 80 52 0 = 454885 := by decide +kernel
private theorem hTR_v27_1 : triRankChunk 96 39 39 14 52 0 454885 = 1239500 := by decide +kernel
private theorem hTR_v27 : triRankFastB 96 131 39 39 14 = 1239500 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_v27_0]
  exact hTR_v27_1
private theorem hPK_v27_0 : pluckerChunk 131 39 39 14 170 10 19 cML_v27 rIL_v27 390 40 169 0 0 = (602140, 8555161) := by decide +kernel
private theorem hPK_v27_1 : pluckerChunk 131 39 39 14 170 10 19 cML_v27 rIL_v27 390 40 129 602140 8555161 = (1806637, 49308320) := by decide +kernel
private theorem hPK_v27_2 : pluckerChunk 131 39 39 14 170 10 19 cML_v27 rIL_v27 390 40 89 1806637 49308320 = (2388677, 91258899) := by decide +kernel
private theorem hPK_v27_3 : pluckerChunk 131 39 39 14 170 10 19 cML_v27 rIL_v27 390 40 49 2388677 91258899 = (2454980, 98151276) := by decide +kernel
private theorem hPK_v27_4 : pluckerChunk 131 39 39 14 170 10 19 cML_v27 rIL_v27 390 40 9 2454980 98151276 = (2454980, 98151276) := by decide +kernel
private theorem hPK_v27_5 : pluckerChunk 131 39 39 14 170 10 19 cML_v27 rIL_v27 390 9 0 2454980 98151276 = (2454980, 98151276) := by decide +kernel
private theorem hPK_v27 : pluckerUGFast 131 39 39 14 170 10 = (2454980, 98151276) := by
  apply pluckerUGFast_of_chunk hMF_v27 hsB_v27 hML_v27 hRL_v27
  rw [show 39 + 170 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_0]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_1]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_2]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_3]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_4]
  exact hPK_v27_5

theorem entry27_2601 : proved 2601 2750 sheet27 := by
  change skewCheck 2601 2750 8500000 14 ⟨96, 131, 39, 39, 14, 10, 131⟩ = true
  exact skewCheck_of_vals hTS_v27 hTR_v27 hPK_z27 hPK_v27 (by decide +kernel)

def sheet55 : Device := ⟨⟨76, 104, 32, 32, 13, 15, 111⟩, 279, 1⟩

private def cML_z55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z55 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z55 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem hsB_z55 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z55 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_z55 := by decide +kernel
private theorem hRL_z55 : buildRInf 1 280 200 1 = rIL_z55 := by decide +kernel
private theorem hPK_z55_0 : pluckerChunk 104 32 32 13 136 1 16 cML_z55 rIL_z55 280 40 128 0 0 = (460867, 2554436) := by decide +kernel
private theorem hPK_z55_1 : pluckerChunk 104 32 32 13 136 1 16 cML_z55 rIL_z55 280 40 88 460867 2554436 = (1157725, 19843039) := by decide +kernel
private theorem hPK_z55_2 : pluckerChunk 104 32 32 13 136 1 16 cML_z55 rIL_z55 280 40 48 1157725 19843039 = (1414365, 35372311) := by decide +kernel
private theorem hPK_z55_3 : pluckerChunk 104 32 32 13 136 1 16 cML_z55 rIL_z55 280 40 8 1414365 35372311 = (1420770, 35949075) := by decide +kernel
private theorem hPK_z55_4 : pluckerChunk 104 32 32 13 136 1 16 cML_z55 rIL_z55 280 8 0 1420770 35949075 = (1420770, 35949075) := by decide +kernel
private theorem hPK_z55 : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := by
  apply pluckerUGFast_of_chunk hMF_z55 hsB_z55 hML_z55 hRL_z55
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_3]
  exact hPK_z55_4
private def cML_v55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_v55 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem hsB_v55 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v55 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_v55 := by decide +kernel
private theorem hRL_v55 : buildRInf 15 280 200 1 = rIL_v55 := by decide +kernel
private theorem hTS_v55 : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := by decide +kernel
private theorem hTR_v55_0 : triRankChunk 76 32 32 13 80 25 0 = 400747 := by decide +kernel
private theorem hTR_v55_1 : triRankChunk 76 32 32 13 25 0 400747 = 552955 := by decide +kernel
private theorem hTR_v55 : triRankFastB 76 104 32 32 13 = 552955 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v55_0]
  exact hTR_v55_1
private theorem hPK_v55_0 : pluckerChunk 104 32 32 13 136 15 16 cML_v55 rIL_v55 280 40 128 0 0 = (381628, 7731371) := by decide +kernel
private theorem hPK_v55_1 : pluckerChunk 104 32 32 13 136 15 16 cML_v55 rIL_v55 280 40 88 381628 7731371 = (851028, 28499171) := by decide +kernel
private theorem hPK_v55_2 : pluckerChunk 104 32 32 13 136 15 16 cML_v55 rIL_v55 280 40 48 851028 28499171 = (921188, 33842939) := by decide +kernel
private theorem hPK_v55_3 : pluckerChunk 104 32 32 13 136 15 16 cML_v55 rIL_v55 280 40 8 921188 33842939 = (921188, 33842939) := by decide +kernel
private theorem hPK_v55_4 : pluckerChunk 104 32 32 13 136 15 16 cML_v55 rIL_v55 280 8 0 921188 33842939 = (921188, 33842939) := by decide +kernel
private theorem hPK_v55 : pluckerUGFast 104 32 32 13 136 15 = (921188, 33842939) := by
  apply pluckerUGFast_of_chunk hMF_v55 hsB_v55 hML_v55 hRL_v55
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_3]
  exact hPK_v55_4

theorem entry55_2341 : proved 2341 2600 sheet55 := by
  change skewCheck 2341 2600 279 1 ⟨76, 104, 32, 32, 13, 15, 111⟩ = true
  exact skewCheck_of_vals hTS_v55 hTR_v55 hPK_z55 hPK_v55 (by decide +kernel)

def sheet83 : Device := ⟨⟨68, 93, 27, 27, 10, 18, 211⟩, 279, 1⟩

private def cML_z83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_z83 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_z83 : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem hsB_z83 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_z83 : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_z83 := by decide +kernel
private theorem hRL_z83 : buildRInf 1 198 200 1 = rIL_z83 := by decide +kernel
private theorem hPK_z83_0 : pluckerChunk 93 27 27 10 120 1 14 cML_z83 rIL_z83 198 40 107 0 0 = (338273, 2190387) := by decide +kernel
private theorem hPK_z83_1 : pluckerChunk 93 27 27 10 120 1 14 cML_z83 rIL_z83 198 40 67 338273 2190387 = (719348, 13477007) := by decide +kernel
private theorem hPK_z83_2 : pluckerChunk 93 27 27 10 120 1 14 cML_z83 rIL_z83 198 40 27 719348 13477007 = (801967, 18640133) := by decide +kernel
private theorem hPK_z83_3 : pluckerChunk 93 27 27 10 120 1 14 cML_z83 rIL_z83 198 27 0 801967 18640133 = (801967, 18640133) := by decide +kernel
private theorem hPK_z83 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := by
  apply pluckerUGFast_of_chunk hMF_z83 hsB_z83 hML_z83 hRL_z83
  rw [show 27 + 120 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z83_0]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z83_1]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z83_2]
  exact hPK_z83_3
private def cML_v83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_v83 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_v83 : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem hsB_v83 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_v83 : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_v83 := by decide +kernel
private theorem hRL_v83 : buildRInf 18 198 200 1 = rIL_v83 := by decide +kernel
private theorem hTS_v83 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := by decide +kernel
private theorem hTR_v83_0 : triRankChunk 68 27 27 10 80 14 0 = 288408 := by decide +kernel
private theorem hTR_v83_1 : triRankChunk 68 27 27 10 14 0 288408 = 320473 := by decide +kernel
private theorem hTR_v83 : triRankFastB 68 93 27 27 10 = 320473 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v83_0]
  exact hTR_v83_1
private theorem hPK_v83_0 : pluckerChunk 93 27 27 10 120 18 14 cML_v83 rIL_v83 198 40 107 0 0 = (255301, 6320618) := by decide +kernel
private theorem hPK_v83_1 : pluckerChunk 93 27 27 10 120 18 14 cML_v83 rIL_v83 198 40 67 255301 6320618 = (459860, 16537141) := by decide +kernel
private theorem hPK_v83_2 : pluckerChunk 93 27 27 10 120 18 14 cML_v83 rIL_v83 198 40 27 459860 16537141 = (464621, 16918208) := by decide +kernel
private theorem hPK_v83_3 : pluckerChunk 93 27 27 10 120 18 14 cML_v83 rIL_v83 198 27 0 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem hPK_v83 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := by
  apply pluckerUGFast_of_chunk hMF_v83 hsB_v83 hML_v83 hRL_v83
  rw [show 27 + 120 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v83_0]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v83_1]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v83_2]
  exact hPK_v83_3

theorem entry83_2751 : proved 2751 2900 sheet83 := by
  change skewCheck 2751 2900 279 1 ⟨68, 93, 27, 27, 10, 18, 211⟩ = true
  exact skewCheck_of_vals hTS_v83 hTR_v83 hPK_z83 hPK_v83 (by decide +kernel)

def sheet111 : Device := ⟨⟨58, 79, 24, 24, 10, 7, 71⟩, 229, 0⟩

private def cML_z111 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_z111 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem hMF_z111 : cFastB 24 24 10 103 24 24 = 165 := by decide +kernel
private theorem hsB_z111 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem hML_z111 : buildCMid 24 24 10 103 (nmin (79 + 1) 24) 0 = cML_z111 := by decide +kernel
private theorem hRL_z111 : buildRInf 0 165 200 1 = rIL_z111 := by decide +kernel
private theorem hPK_z111_0 : pluckerChunk 79 24 24 10 103 0 12 cML_z111 rIL_z111 165 40 87 0 0 = (254165, 1446911) := by decide +kernel
private theorem hPK_z111_1 : pluckerChunk 79 24 24 10 103 0 12 cML_z111 rIL_z111 165 40 47 254165 1446911 = (486015, 8167185) := by decide +kernel
private theorem hPK_z111_2 : pluckerChunk 79 24 24 10 103 0 12 cML_z111 rIL_z111 165 40 7 486015 8167185 = (507947, 9457228) := by decide +kernel
private theorem hPK_z111_3 : pluckerChunk 79 24 24 10 103 0 12 cML_z111 rIL_z111 165 7 0 507947 9457228 = (507947, 9457228) := by decide +kernel
private theorem hPK_z111 : pluckerUGFast 79 24 24 10 103 0 = (507947, 9457228) := by
  apply pluckerUGFast_of_chunk hMF_z111 hsB_z111 hML_z111 hRL_z111
  rw [show 24 + 103 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z111_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z111_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z111_2]
  exact hPK_z111_3
private def cML_v111 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_v111 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156]
private theorem hMF_v111 : cFastB 24 24 10 103 24 24 = 165 := by decide +kernel
private theorem hsB_v111 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem hML_v111 : buildCMid 24 24 10 103 (nmin (79 + 1) 24) 0 = cML_v111 := by decide +kernel
private theorem hRL_v111 : buildRInf 7 165 200 1 = rIL_v111 := by decide +kernel
private theorem hTS_v111 : triStatsFast 79 24 24 10 = (11220, 508145, 171050) := by decide +kernel
private theorem hTR_v111_0 : triRankChunk 58 24 24 10 80 0 0 = 192276 := by decide +kernel
private theorem hTR_v111 : triRankFastB 58 79 24 24 10 = 192276 := by
  apply triRankFastB_of_chunk
  exact hTR_v111_0
private theorem hPK_v111_0 : pluckerChunk 79 24 24 10 103 7 12 cML_v111 rIL_v111 165 40 87 0 0 = (217808, 3135979) := by decide +kernel
private theorem hPK_v111_1 : pluckerChunk 79 24 24 10 103 7 12 cML_v111 rIL_v111 165 40 47 217808 3135979 = (366004, 9056968) := by decide +kernel
private theorem hPK_v111_2 : pluckerChunk 79 24 24 10 103 7 12 cML_v111 rIL_v111 165 40 7 366004 9056968 = (367542, 9164229) := by decide +kernel
private theorem hPK_v111_3 : pluckerChunk 79 24 24 10 103 7 12 cML_v111 rIL_v111 165 7 0 367542 9164229 = (367542, 9164229) := by decide +kernel
private theorem hPK_v111 : pluckerUGFast 79 24 24 10 103 7 = (367542, 9164229) := by
  apply pluckerUGFast_of_chunk hMF_v111 hsB_v111 hML_v111 hRL_v111
  rw [show 24 + 103 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v111_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v111_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v111_2]
  exact hPK_v111_3

theorem entry111_2601 : proved 2601 2750 sheet111 := by
  change skewCheck 2601 2750 229 0 ⟨58, 79, 24, 24, 10, 7, 71⟩ = true
  exact skewCheck_of_vals hTS_v111 hTR_v111 hPK_z111 hPK_v111 (by decide +kernel)

def sheet139 : Device := ⟨⟨52, 71, 22, 22, 9, 5, 83⟩, 119, 1⟩

private def cML_z139 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z139 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_z139 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem hsB_z139 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z139 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_z139 := by decide +kernel
private theorem hRL_z139 : buildRInf 1 140 200 1 = rIL_z139 := by decide +kernel
private theorem hPK_z139_0 : pluckerChunk 71 22 22 9 93 1 11 cML_z139 rIL_z139 140 40 75 0 0 = (193628, 1485390) := by decide +kernel
private theorem hPK_z139_1 : pluckerChunk 71 22 22 9 93 1 11 cML_z139 rIL_z139 140 40 35 193628 1485390 = (324243, 5666578) := by decide +kernel
private theorem hPK_z139_2 : pluckerChunk 71 22 22 9 93 1 11 cML_z139 rIL_z139 140 35 0 324243 5666578 = (326533, 5805474) := by decide +kernel
private theorem hPK_z139 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk hMF_z139 hsB_z139 hML_z139 hRL_z139
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z139_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z139_1]
  exact hPK_z139_2
private def cML_v139 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v139 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137]
private theorem hMF_v139 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem hsB_v139 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v139 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_v139 := by decide +kernel
private theorem hRL_v139 : buildRInf 5 140 200 1 = rIL_v139 := by decide +kernel
private theorem hTS_v139 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem hTR_v139_0 : triRankChunk 52 22 22 9 72 0 0 = 130596 := by decide +kernel
private theorem hTR_v139 : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  exact hTR_v139_0
private theorem hPK_v139_0 : pluckerChunk 71 22 22 9 93 5 11 cML_v139 rIL_v139 140 40 75 0 0 = (174028, 2231932) := by decide +kernel
private theorem hPK_v139_1 : pluckerChunk 71 22 22 9 93 5 11 cML_v139 rIL_v139 140 40 35 174028 2231932 = (266059, 5680999) := by decide +kernel
private theorem hPK_v139_2 : pluckerChunk 71 22 22 9 93 5 11 cML_v139 rIL_v139 140 35 0 266059 5680999 = (266081, 5682514) := by decide +kernel
private theorem hPK_v139 : pluckerUGFast 71 22 22 9 93 5 = (266081, 5682514) := by
  apply pluckerUGFast_of_chunk hMF_v139 hsB_v139 hML_v139 hRL_v139
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v139_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v139_1]
  exact hPK_v139_2

theorem entry139_3201 : proved 3201 3429 sheet139 := by
  change skewCheck 3201 3429 119 1 ⟨52, 71, 22, 22, 9, 5, 83⟩ = true
  exact skewCheck_of_vals hTS_v139 hTR_v139 hPK_z139 hPK_v139 (by decide +kernel)

def sheet167 : Device := ⟨⟨42, 57, 17, 17, 7, 3, 79⟩, 139, 0⟩

private def cML_z167 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z167 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z167 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_z167 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z167 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_z167 := by decide +kernel
private theorem hRL_z167 : buildRInf 0 88 200 1 = rIL_z167 := by decide +kernel
private theorem hPK_z167_0 : pluckerChunk 57 17 17 7 74 0 9 cML_z167 rIL_z167 88 40 51 0 0 = (105270, 817284) := by decide +kernel
private theorem hPK_z167_1 : pluckerChunk 57 17 17 7 74 0 9 cML_z167 rIL_z167 88 40 11 105270 817284 = (141940, 1945571) := by decide +kernel
private theorem hPK_z167_2 : pluckerChunk 57 17 17 7 74 0 9 cML_z167 rIL_z167 88 11 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem hPK_z167 : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk hMF_z167 hsB_z167 hML_z167 hRL_z167
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z167_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z167_1]
  exact hPK_z167_2
private def cML_v167 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v167 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82]
private theorem hMF_v167 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_v167 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v167 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_v167 := by decide +kernel
private theorem hRL_v167 : buildRInf 3 88 200 1 = rIL_v167 := by decide +kernel
private theorem hTS_v167 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_v167_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_v167 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_v167_0
private theorem hPK_v167_0 : pluckerChunk 57 17 17 7 74 3 9 cML_v167 rIL_v167 88 40 51 0 0 = (92860, 1123495) := by decide +kernel
private theorem hPK_v167_1 : pluckerChunk 57 17 17 7 74 3 9 cML_v167 rIL_v167 88 40 11 92860 1123495 = (115402, 1913895) := by decide +kernel
private theorem hPK_v167_2 : pluckerChunk 57 17 17 7 74 3 9 cML_v167 rIL_v167 88 11 0 115402 1913895 = (115402, 1913895) := by decide +kernel
private theorem hPK_v167 : pluckerUGFast 57 17 17 7 74 3 = (115402, 1913895) := by
  apply pluckerUGFast_of_chunk hMF_v167 hsB_v167 hML_v167 hRL_v167
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v167_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v167_1]
  exact hPK_v167_2

theorem entry167_2901 : proved 2901 3200 sheet167 := by
  change skewCheck 2901 3200 139 0 ⟨42, 57, 17, 17, 7, 3, 79⟩ = true
  exact skewCheck_of_vals hTS_v167 hTR_v167 hPK_z167 hPK_v167 (by decide +kernel)

def sheet195 : Device := ⟨⟨35, 48, 13, 13, 4, 0, 116⟩, 319, 0⟩

private def cML_z195 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_z195 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z195 : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem hsB_z195 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem hML_z195 : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_z195 := by decide +kernel
private theorem hRL_z195 : buildRInf 0 50 200 1 = rIL_z195 := by decide +kernel
private theorem hPK_z195_0 : pluckerChunk 48 13 13 4 61 0 7 cML_z195 rIL_z195 50 40 34 0 0 = (50331, 466717) := by decide +kernel
private theorem hPK_z195_1 : pluckerChunk 48 13 13 4 61 0 7 cML_z195 rIL_z195 50 34 0 50331 466717 = (57373, 691329) := by decide +kernel
private theorem hPK_z195 : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk hMF_z195 hsB_z195 hML_z195 hRL_z195
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z195_0]
  exact hPK_z195_1
private def cML_v195 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_v195 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v195 : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem hsB_v195 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem hML_v195 : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_v195 := by decide +kernel
private theorem hRL_v195 : buildRInf 0 50 200 1 = rIL_v195 := by decide +kernel
private theorem hTS_v195 : triStatsFast 48 13 13 4 = (2125, 57650, 16700) := by decide +kernel
private theorem hTR_v195_0 : triRankChunk 35 13 13 4 49 0 0 = 22450 := by decide +kernel
private theorem hTR_v195 : triRankFastB 35 48 13 13 4 = 22450 := by
  apply triRankFastB_of_chunk
  exact hTR_v195_0
private theorem hPK_v195_0 : pluckerChunk 48 13 13 4 61 0 7 cML_v195 rIL_v195 50 40 34 0 0 = (50331, 466717) := by decide +kernel
private theorem hPK_v195_1 : pluckerChunk 48 13 13 4 61 0 7 cML_v195 rIL_v195 50 34 0 50331 466717 = (57373, 691329) := by decide +kernel
private theorem hPK_v195 : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk hMF_v195 hsB_v195 hML_v195 hRL_v195
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v195_0]
  exact hPK_v195_1

theorem entry195_2601 : proved 2601 2750 sheet195 := by
  change skewCheck 2601 2750 319 0 ⟨35, 48, 13, 13, 4, 0, 116⟩ = true
  exact skewCheck_of_vals hTS_v195 hTR_v195 hPK_z195 hPK_v195 (by decide +kernel)

def sheet223 : Device := ⟨⟨30, 41, 12, 12, 5, 0, 64⟩, 89, 0⟩

private def cML_z223 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_z223 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z223 : cFastB 12 12 5 53 12 12 = 48 := by decide +kernel
private theorem hsB_z223 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_z223 : buildCMid 12 12 5 53 (nmin (41 + 1) 12) 0 = cML_z223 := by decide +kernel
private theorem hRL_z223 : buildRInf 0 48 200 1 = rIL_z223 := by decide +kernel
private theorem hPK_z223_0 : pluckerChunk 41 12 12 5 53 0 6 cML_z223 rIL_z223 48 40 25 0 0 = (38102, 338697) := by decide +kernel
private theorem hPK_z223_1 : pluckerChunk 41 12 12 5 53 0 6 cML_z223 rIL_z223 48 25 0 38102 338697 = (40412, 408578) := by decide +kernel
private theorem hPK_z223 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := by
  apply pluckerUGFast_of_chunk hMF_z223 hsB_z223 hML_z223 hRL_z223
  rw [show 12 + 53 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z223_0]
  exact hPK_z223_1
private def cML_v223 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_v223 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v223 : cFastB 12 12 5 53 12 12 = 48 := by decide +kernel
private theorem hsB_v223 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_v223 : buildCMid 12 12 5 53 (nmin (41 + 1) 12) 0 = cML_v223 := by decide +kernel
private theorem hRL_v223 : buildRInf 0 48 200 1 = rIL_v223 := by decide +kernel
private theorem hTS_v223 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := by decide +kernel
private theorem hTR_v223_0 : triRankChunk 30 12 12 5 42 0 0 = 15555 := by decide +kernel
private theorem hTR_v223 : triRankFastB 30 41 12 12 5 = 15555 := by
  apply triRankFastB_of_chunk
  exact hTR_v223_0
private theorem hPK_v223_0 : pluckerChunk 41 12 12 5 53 0 6 cML_v223 rIL_v223 48 40 25 0 0 = (38102, 338697) := by decide +kernel
private theorem hPK_v223_1 : pluckerChunk 41 12 12 5 53 0 6 cML_v223 rIL_v223 48 25 0 38102 338697 = (40412, 408578) := by decide +kernel
private theorem hPK_v223 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := by
  apply pluckerUGFast_of_chunk hMF_v223 hsB_v223 hML_v223 hRL_v223
  rw [show 12 + 53 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v223_0]
  exact hPK_v223_1

theorem entry223_3201 : proved 3201 3429 sheet223 := by
  change skewCheck 3201 3429 89 0 ⟨30, 41, 12, 12, 5, 0, 64⟩ = true
  exact skewCheck_of_vals hTS_v223 hTR_v223 hPK_z223 hPK_v223 (by decide +kernel)


end Koala7039.Projection.Cases
