import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet18 : Device := ⟨⟨106, 145, 43, 43, 16, 15, 159⟩, 8500000, 16⟩

private def cML_z18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_z18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem hMF_z18 : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem hsB_z18 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_z18 : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_z18 := by decide +kernel
private theorem hRL_z18 : buildRInf 16 476 200 1 = rIL_z18 := by decide +kernel
private theorem hPK_z18_0 : pluckerChunk 145 43 43 16 188 16 21 cML_z18 rIL_z18 476 40 191 0 0 = (659256, 13239770) := by decide +kernel
private theorem hPK_z18_1 : pluckerChunk 145 43 43 16 188 16 21 cML_z18 rIL_z18 476 40 151 659256 13239770 = (2285915, 74197144) := by decide +kernel
private theorem hPK_z18_2 : pluckerChunk 145 43 43 16 188 16 21 cML_z18 rIL_z18 476 40 111 2285915 74197144 = (3163075, 140933024) := by decide +kernel
private theorem hPK_z18_3 : pluckerChunk 145 43 43 16 188 16 21 cML_z18 rIL_z18 476 40 71 3163075 140933024 = (3334071, 159702663) := by decide +kernel
private theorem hPK_z18_4 : pluckerChunk 145 43 43 16 188 16 21 cML_z18 rIL_z18 476 40 31 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem hPK_z18_5 : pluckerChunk 145 43 43 16 188 16 21 cML_z18 rIL_z18 476 31 0 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem hPK_z18 : pluckerUGFast 145 43 43 16 188 16 = (3334071, 159702663) := by
  apply pluckerUGFast_of_chunk hMF_z18 hsB_z18 hML_z18 hRL_z18
  rw [show 43 + 188 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_4]
  exact hPK_z18_5
private def cML_v18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_v18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem hMF_v18 : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem hsB_v18 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_v18 : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_v18 := by decide +kernel
private theorem hRL_v18 : buildRInf 15 476 200 1 = rIL_v18 := by decide +kernel
private theorem hTS_v18 : triStatsFast 145 43 43 16 = (59262, 4912320, 1604154) := by decide +kernel
private theorem hTR_v18_0 : triRankChunk 106 43 43 16 80 66 0 = 491184 := by decide +kernel
private theorem hTR_v18_1 : triRankChunk 106 43 43 16 66 0 491184 = 1841600 := by decide +kernel
private theorem hTR_v18 : triRankFastB 106 145 43 43 16 = 1841600 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_v18_0]
  exact hTR_v18_1
private theorem hPK_v18_0 : pluckerChunk 145 43 43 16 188 15 21 cML_v18 rIL_v18 476 40 191 0 0 = (665172, 12693058) := by decide +kernel
private theorem hPK_v18_1 : pluckerChunk 145 43 43 16 188 15 21 cML_v18 rIL_v18 476 40 151 665172 12693058 = (2312584, 72648203) := by decide +kernel
private theorem hPK_v18_2 : pluckerChunk 145 43 43 16 188 15 21 cML_v18 rIL_v18 476 40 111 2312584 72648203 = (3210984, 140034003) := by decide +kernel
private theorem hPK_v18_3 : pluckerChunk 145 43 43 16 188 15 21 cML_v18 rIL_v18 476 40 71 3210984 140034003 = (3396442, 160233087) := by decide +kernel
private theorem hPK_v18_4 : pluckerChunk 145 43 43 16 188 15 21 cML_v18 rIL_v18 476 40 31 3396442 160233087 = (3396442, 160233087) := by decide +kernel
private theorem hPK_v18_5 : pluckerChunk 145 43 43 16 188 15 21 cML_v18 rIL_v18 476 31 0 3396442 160233087 = (3396442, 160233087) := by decide +kernel
private theorem hPK_v18 : pluckerUGFast 145 43 43 16 188 15 = (3396442, 160233087) := by
  apply pluckerUGFast_of_chunk hMF_v18 hsB_v18 hML_v18 hRL_v18
  rw [show 43 + 188 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_4]
  exact hPK_v18_5

theorem entry18_2601 : proved 2601 2750 sheet18 := by
  change skewCheck 2601 2750 8500000 16 ⟨106, 145, 43, 43, 16, 15, 159⟩ = true
  exact skewCheck_of_vals hTS_v18 hTR_v18 hPK_z18 hPK_v18 (by decide +kernel)

def sheet46 : Device := ⟨⟨78, 107, 31, 31, 12, 21, 306⟩, 239, 3⟩

private def cML_z46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_z46 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254]
private theorem hMF_z46 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem hsB_z46 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_z46 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_z46 := by decide +kernel
private theorem hRL_z46 : buildRInf 3 260 200 1 = rIL_z46 := by decide +kernel
private theorem hPK_z46_0 : pluckerChunk 107 31 31 12 138 3 16 cML_z46 rIL_z46 260 40 129 0 0 = (449545, 3580868) := by decide +kernel
private theorem hPK_z46_1 : pluckerChunk 107 31 31 12 138 3 16 cML_z46 rIL_z46 260 40 89 449545 3580868 = (1076388, 22448806) := by decide +kernel
private theorem hPK_z46_2 : pluckerChunk 107 31 31 12 138 3 16 cML_z46 rIL_z46 260 40 49 1076388 22448806 = (1291483, 36634179) := by decide +kernel
private theorem hPK_z46_3 : pluckerChunk 107 31 31 12 138 3 16 cML_z46 rIL_z46 260 40 9 1291483 36634179 = (1294323, 36906598) := by decide +kernel
private theorem hPK_z46_4 : pluckerChunk 107 31 31 12 138 3 16 cML_z46 rIL_z46 260 9 0 1294323 36906598 = (1294323, 36906598) := by decide +kernel
private theorem hPK_z46 : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := by
  apply pluckerUGFast_of_chunk hMF_z46 hsB_z46 hML_z46 hRL_z46
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_3]
  exact hPK_z46_4
private def cML_v46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_v46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v46 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem hsB_v46 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_v46 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_v46 := by decide +kernel
private theorem hRL_v46 : buildRInf 21 260 200 1 = rIL_v46 := by decide +kernel
private theorem hTS_v46 : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel
private theorem hTR_v46_0 : triRankChunk 78 31 31 12 80 28 0 = 360488 := by decide +kernel
private theorem hTR_v46_1 : triRankChunk 78 31 31 12 28 0 360488 = 551563 := by decide +kernel
private theorem hTR_v46 : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v46_0]
  exact hTR_v46_1
private theorem hPK_v46_0 : pluckerChunk 107 31 31 12 138 21 16 cML_v46 rIL_v46 260 40 129 0 0 = (352847, 9375449) := by decide +kernel
private theorem hPK_v46_1 : pluckerChunk 107 31 31 12 138 21 16 cML_v46 rIL_v46 260 40 89 352847 9375449 = (752287, 29739609) := by decide +kernel
private theorem hPK_v46_2 : pluckerChunk 107 31 31 12 138 21 16 cML_v46 rIL_v46 260 40 49 752287 29739609 = (798832, 33566237) := by decide +kernel
private theorem hPK_v46_3 : pluckerChunk 107 31 31 12 138 21 16 cML_v46 rIL_v46 260 40 9 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem hPK_v46_4 : pluckerChunk 107 31 31 12 138 21 16 cML_v46 rIL_v46 260 9 0 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem hPK_v46 : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk hMF_v46 hsB_v46 hML_v46 hRL_v46
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_3]
  exact hPK_v46_4

theorem entry46_2901 : proved 2901 3200 sheet46 := by
  change skewCheck 2901 3200 239 3 ⟨78, 107, 31, 31, 12, 21, 306⟩ = true
  exact skewCheck_of_vals hTS_v46 hTR_v46 hPK_z46 hPK_v46 (by decide +kernel)

def sheet74 : Device := ⟨⟨70, 96, 27, 27, 10, 18, 348⟩, 179, 2⟩

private def cML_z74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_z74 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem hMF_z74 : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem hsB_z74 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_z74 : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_z74 := by decide +kernel
private theorem hRL_z74 : buildRInf 2 198 200 1 = rIL_z74 := by decide +kernel
private theorem hPK_z74_0 : pluckerChunk 96 27 27 10 123 2 14 cML_z74 rIL_z74 198 40 110 0 0 = (345962, 2674080) := by decide +kernel
private theorem hPK_z74_1 : pluckerChunk 96 27 27 10 123 2 14 cML_z74 rIL_z74 198 40 70 345962 2674080 = (732948, 15029286) := by decide +kernel
private theorem hPK_z74_2 : pluckerChunk 96 27 27 10 123 2 14 cML_z74 rIL_z74 198 40 30 732948 15029286 = (819195, 20639793) := by decide +kernel
private theorem hPK_z74_3 : pluckerChunk 96 27 27 10 123 2 14 cML_z74 rIL_z74 198 30 0 819195 20639793 = (819195, 20639793) := by decide +kernel
private theorem hPK_z74 : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := by
  apply pluckerUGFast_of_chunk hMF_z74 hsB_z74 hML_z74 hRL_z74
  rw [show 27 + 123 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z74_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z74_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z74_2]
  exact hPK_z74_3
private def cML_v74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_v74 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_v74 : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem hsB_v74 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_v74 : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_v74 := by decide +kernel
private theorem hRL_v74 : buildRInf 18 198 200 1 = rIL_v74 := by decide +kernel
private theorem hTS_v74 : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := by decide +kernel
private theorem hTR_v74_0 : triRankChunk 70 27 27 10 80 17 0 = 289542 := by decide +kernel
private theorem hTR_v74_1 : triRankChunk 70 27 27 10 17 0 289542 = 342650 := by decide +kernel
private theorem hTR_v74 : triRankFastB 70 96 27 27 10 = 342650 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v74_0]
  exact hTR_v74_1
private theorem hPK_v74_0 : pluckerChunk 96 27 27 10 123 18 14 cML_v74 rIL_v74 198 40 110 0 0 = (268732, 6657839) := by decide +kernel
private theorem hPK_v74_1 : pluckerChunk 96 27 27 10 123 18 14 cML_v74 rIL_v74 198 40 70 268732 6657839 = (497013, 18171038) := by decide +kernel
private theorem hPK_v74_2 : pluckerChunk 96 27 27 10 123 18 14 cML_v74 rIL_v74 198 40 30 497013 18171038 = (506162, 18906440) := by decide +kernel
private theorem hPK_v74_3 : pluckerChunk 96 27 27 10 123 18 14 cML_v74 rIL_v74 198 30 0 506162 18906440 = (506162, 18906440) := by decide +kernel
private theorem hPK_v74 : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := by
  apply pluckerUGFast_of_chunk hMF_v74 hsB_v74 hML_v74 hRL_v74
  rw [show 27 + 123 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v74_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v74_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v74_2]
  exact hPK_v74_3

theorem entry74_3201 : proved 3201 3429 sheet74 := by
  change skewCheck 3201 3429 179 2 ⟨70, 96, 27, 27, 10, 18, 348⟩ = true
  exact skewCheck_of_vals hTS_v74 hTR_v74 hPK_z74 hPK_v74 (by decide +kernel)

def sheet102 : Device := ⟨⟨61, 83, 26, 26, 11, 9, 69⟩, 319, 0⟩

private def cML_z102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_z102 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182]
private theorem hMF_z102 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem hsB_z102 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_z102 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_z102 := by decide +kernel
private theorem hRL_z102 : buildRInf 0 192 200 1 = rIL_z102 := by decide +kernel
private theorem hPK_z102_0 : pluckerChunk 83 26 26 11 109 0 13 cML_z102 rIL_z102 192 40 95 0 0 = (296135, 1555714) := by decide +kernel
private theorem hPK_z102_1 : pluckerChunk 83 26 26 11 109 0 13 cML_z102 rIL_z102 192 40 55 296135 1555714 = (606555, 10012138) := by decide +kernel
private theorem hPK_z102_2 : pluckerChunk 83 26 26 11 109 0 13 cML_z102 rIL_z102 192 40 15 606555 10012138 = (650945, 12594044) := by decide +kernel
private theorem hPK_z102_3 : pluckerChunk 83 26 26 11 109 0 13 cML_z102 rIL_z102 192 15 0 650945 12594044 = (650945, 12594044) := by decide +kernel
private theorem hPK_z102 : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := by
  apply pluckerUGFast_of_chunk hMF_z102 hsB_z102 hML_z102 hRL_z102
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z102_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z102_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z102_2]
  exact hPK_z102_3
private def cML_v102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_v102 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189]
private theorem hMF_v102 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem hsB_v102 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_v102 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_v102 := by decide +kernel
private theorem hRL_v102 : buildRInf 9 192 200 1 = rIL_v102 := by decide +kernel
private theorem hTS_v102 : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := by decide +kernel
private theorem hTR_v102_0 : triRankChunk 61 26 26 11 80 4 0 = 243387 := by decide +kernel
private theorem hTR_v102_1 : triRankChunk 61 26 26 11 4 0 243387 = 244562 := by decide +kernel
private theorem hTR_v102 : triRankFastB 61 83 26 26 11 = 244562 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_v102_0]
  exact hTR_v102_1
private theorem hPK_v102_0 : pluckerChunk 83 26 26 11 109 9 13 cML_v102 rIL_v102 192 40 95 0 0 = (248041, 3931199) := by decide +kernel
private theorem hPK_v102_1 : pluckerChunk 83 26 26 11 109 9 13 cML_v102 rIL_v102 192 40 55 248041 3931199 = (439762, 11799243) := by decide +kernel
private theorem hPK_v102_2 : pluckerChunk 83 26 26 11 109 9 13 cML_v102 rIL_v102 192 40 15 439762 11799243 = (443620, 12072664) := by decide +kernel
private theorem hPK_v102_3 : pluckerChunk 83 26 26 11 109 9 13 cML_v102 rIL_v102 192 15 0 443620 12072664 = (443620, 12072664) := by decide +kernel
private theorem hPK_v102 : pluckerUGFast 83 26 26 11 109 9 = (443620, 12072664) := by
  apply pluckerUGFast_of_chunk hMF_v102 hsB_v102 hML_v102 hRL_v102
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v102_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v102_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v102_2]
  exact hPK_v102_3

theorem entry102_2601 : proved 2601 2750 sheet102 := by
  change skewCheck 2601 2750 319 0 ⟨61, 83, 26, 26, 11, 9, 69⟩ = true
  exact skewCheck_of_vals hTS_v102 hTR_v102 hPK_z102 hPK_v102 (by decide +kernel)

def sheet130 : Device := ⟨⟨54, 74, 20, 20, 6, 2, 142⟩, 8500000, 6⟩

private def cML_z130 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_z130 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem hMF_z130 : cFastB 20 20 6 94 20 20 = 105 := by decide +kernel
private theorem hsB_z130 : Nat.sqrt 105 = 10 := by decide +kernel
private theorem hML_z130 : buildCMid 20 20 6 94 (nmin (74 + 1) 20) 0 = cML_z130 := by decide +kernel
private theorem hRL_z130 : buildRInf 6 105 200 1 = rIL_z130 := by decide +kernel
private theorem hPK_z130_0 : pluckerChunk 74 20 20 6 94 6 10 cML_z130 rIL_z130 105 40 74 0 0 = (143988, 2172868) := by decide +kernel
private theorem hPK_z130_1 : pluckerChunk 74 20 20 6 94 6 10 cML_z130 rIL_z130 105 40 34 143988 2172868 = (213189, 5037957) := by decide +kernel
private theorem hPK_z130_2 : pluckerChunk 74 20 20 6 94 6 10 cML_z130 rIL_z130 105 34 0 213189 5037957 = (213189, 5037957) := by decide +kernel
private theorem hPK_z130 : pluckerUGFast 74 20 20 6 94 6 = (213189, 5037957) := by
  apply pluckerUGFast_of_chunk hMF_z130 hsB_z130 hML_z130 hRL_z130
  rw [show 20 + 94 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z130_0]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z130_1]
  exact hPK_z130_2
private def cML_v130 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_v130 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem hMF_v130 : cFastB 20 20 6 94 20 20 = 105 := by decide +kernel
private theorem hsB_v130 : Nat.sqrt 105 = 10 := by decide +kernel
private theorem hML_v130 : buildCMid 20 20 6 94 (nmin (74 + 1) 20) 0 = cML_v130 := by decide +kernel
private theorem hRL_v130 : buildRInf 2 105 200 1 = rIL_v130 := by decide +kernel
private theorem hTS_v130 : triStatsFast 74 20 20 6 = (6825, 285460, 82705) := by decide +kernel
private theorem hTR_v130_0 : triRankChunk 54 20 20 6 75 0 0 = 110544 := by decide +kernel
private theorem hTR_v130 : triRankFastB 54 74 20 20 6 = 110544 := by
  apply triRankFastB_of_chunk
  exact hTR_v130_0
private theorem hPK_v130_0 : pluckerChunk 74 20 20 6 94 2 10 cML_v130 rIL_v130 105 40 74 0 0 = (158699, 1626250) := by decide +kernel
private theorem hPK_v130_1 : pluckerChunk 74 20 20 6 94 2 10 cML_v130 rIL_v130 105 40 34 158699 1626250 = (251860, 5074271) := by decide +kernel
private theorem hPK_v130_2 : pluckerChunk 74 20 20 6 94 2 10 cML_v130 rIL_v130 105 34 0 251860 5074271 = (252798, 5136225) := by decide +kernel
private theorem hPK_v130 : pluckerUGFast 74 20 20 6 94 2 = (252798, 5136225) := by
  apply pluckerUGFast_of_chunk hMF_v130 hsB_v130 hML_v130 hRL_v130
  rw [show 20 + 94 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v130_0]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v130_1]
  exact hPK_v130_2

theorem entry130_2901 : proved 2901 3200 sheet130 := by
  change skewCheck 2901 3200 8500000 6 ⟨54, 74, 20, 20, 6, 2, 142⟩ = true
  exact skewCheck_of_vals hTS_v130 hTR_v130 hPK_z130 hPK_v130 (by decide +kernel)

def sheet158 : Device := ⟨⟨44, 60, 18, 18, 7, 2, 107⟩, 119, 1⟩

private def cML_z158 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_z158 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_z158 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_z158 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_z158 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_z158 := by decide +kernel
private theorem hRL_z158 : buildRInf 1 96 200 1 = rIL_z158 := by decide +kernel
private theorem hPK_z158_0 : pluckerChunk 60 18 18 7 78 1 9 cML_z158 rIL_z158 96 40 56 0 0 = (115960, 1051757) := by decide +kernel
private theorem hPK_z158_1 : pluckerChunk 60 18 18 7 78 1 9 cML_z158 rIL_z158 96 40 16 115960 1051757 = (158976, 2454306) := by decide +kernel
private theorem hPK_z158_2 : pluckerChunk 60 18 18 7 78 1 9 cML_z158 rIL_z158 96 16 0 158976 2454306 = (158976, 2454306) := by decide +kernel
private theorem hPK_z158 : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk hMF_z158 hsB_z158 hML_z158 hRL_z158
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z158_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z158_1]
  exact hPK_z158_2
private def cML_v158 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_v158 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem hMF_v158 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_v158 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_v158 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_v158 := by decide +kernel
private theorem hRL_v158 : buildRInf 2 96 200 1 = rIL_v158 := by decide +kernel
private theorem hTS_v158 : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem hTR_v158_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem hTR_v158 : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact hTR_v158_0
private theorem hPK_v158_0 : pluckerChunk 60 18 18 7 78 2 9 cML_v158 rIL_v158 96 40 56 0 0 = (111618, 1173022) := by decide +kernel
private theorem hPK_v158_1 : pluckerChunk 60 18 18 7 78 2 9 cML_v158 rIL_v158 96 40 16 111618 1173022 = (148893, 2441401) := by decide +kernel
private theorem hPK_v158_2 : pluckerChunk 60 18 18 7 78 2 9 cML_v158 rIL_v158 96 16 0 148893 2441401 = (148893, 2441401) := by decide +kernel
private theorem hPK_v158 : pluckerUGFast 60 18 18 7 78 2 = (148893, 2441401) := by
  apply pluckerUGFast_of_chunk hMF_v158 hsB_v158 hML_v158 hRL_v158
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v158_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v158_1]
  exact hPK_v158_2

theorem entry158_2751 : proved 2751 2900 sheet158 := by
  change skewCheck 2751 2900 119 1 ⟨44, 60, 18, 18, 7, 2, 107⟩ = true
  exact skewCheck_of_vals hTS_v158 hTR_v158 hPK_z158 hPK_v158 (by decide +kernel)

def sheet186 : Device := ⟨⟨37, 51, 15, 15, 5, 1, 99⟩, 319, 0⟩

private def cML_z186 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_z186 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z186 : cFastB 15 15 5 66 15 15 = 66 := by decide +kernel
private theorem hsB_z186 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_z186 : buildCMid 15 15 5 66 (nmin (51 + 1) 15) 0 = cML_z186 := by decide +kernel
private theorem hRL_z186 : buildRInf 0 66 200 1 = rIL_z186 := by decide +kernel
private theorem hPK_z186_0 : pluckerChunk 51 15 15 5 66 0 8 cML_z186 rIL_z186 66 40 41 0 0 = (70352, 601546) := by decide +kernel
private theorem hPK_z186_1 : pluckerChunk 51 15 15 5 66 0 8 cML_z186 rIL_z186 66 40 1 70352 601546 = (85190, 1060912) := by decide +kernel
private theorem hPK_z186_2 : pluckerChunk 51 15 15 5 66 0 8 cML_z186 rIL_z186 66 1 0 85190 1060912 = (85190, 1060912) := by decide +kernel
private theorem hPK_z186 : pluckerUGFast 51 15 15 5 66 0 = (85190, 1060912) := by
  apply pluckerUGFast_of_chunk hMF_z186 hsB_z186 hML_z186 hRL_z186
  rw [show 15 + 66 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z186_0]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z186_1]
  exact hPK_z186_2
private def cML_v186 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_v186 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v186 : cFastB 15 15 5 66 15 15 = 66 := by decide +kernel
private theorem hsB_v186 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_v186 : buildCMid 15 15 5 66 (nmin (51 + 1) 15) 0 = cML_v186 := by decide +kernel
private theorem hRL_v186 : buildRInf 1 66 200 1 = rIL_v186 := by decide +kernel
private theorem hTS_v186 : triStatsFast 51 15 15 5 = (2937, 85481, 26960) := by decide +kernel
private theorem hTR_v186_0 : triRankChunk 37 15 15 5 52 0 0 = 32103 := by decide +kernel
private theorem hTR_v186 : triRankFastB 37 51 15 15 5 = 32103 := by
  apply triRankFastB_of_chunk
  exact hTR_v186_0
private theorem hPK_v186_0 : pluckerChunk 51 15 15 5 66 1 8 cML_v186 rIL_v186 66 40 41 0 0 = (66592, 674323) := by decide +kernel
private theorem hPK_v186_1 : pluckerChunk 51 15 15 5 66 1 8 cML_v186 rIL_v186 66 40 1 66592 674323 = (78288, 1055736) := by decide +kernel
private theorem hPK_v186_2 : pluckerChunk 51 15 15 5 66 1 8 cML_v186 rIL_v186 66 1 0 78288 1055736 = (78288, 1055736) := by decide +kernel
private theorem hPK_v186 : pluckerUGFast 51 15 15 5 66 1 = (78288, 1055736) := by
  apply pluckerUGFast_of_chunk hMF_v186 hsB_v186 hML_v186 hRL_v186
  rw [show 15 + 66 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v186_0]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v186_1]
  exact hPK_v186_2

theorem entry186_2601 : proved 2601 2750 sheet186 := by
  change skewCheck 2601 2750 319 0 ⟨37, 51, 15, 15, 5, 1, 99⟩ = true
  exact skewCheck_of_vals hTS_v186 hTR_v186 hPK_z186 hPK_v186 (by decide +kernel)

def sheet214 : Device := ⟨⟨32, 44, 12, 12, 5, 0, 72⟩, 319, 0⟩

private def cML_z214 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_z214 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z214 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem hsB_z214 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_z214 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_z214 := by decide +kernel
private theorem hRL_z214 : buildRInf 0 48 200 1 = rIL_z214 := by decide +kernel
private theorem hPK_z214_0 : pluckerChunk 44 12 12 5 56 0 6 cML_z214 rIL_z214 48 40 28 0 0 = (42743, 392643) := by decide +kernel
private theorem hPK_z214_1 : pluckerChunk 44 12 12 5 56 0 6 cML_z214 rIL_z214 48 28 0 42743 392643 = (46604, 512957) := by decide +kernel
private theorem hPK_z214 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk hMF_z214 hsB_z214 hML_z214 hRL_z214
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z214_0]
  exact hPK_z214_1
private def cML_v214 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_v214 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v214 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem hsB_v214 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_v214 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_v214 := by decide +kernel
private theorem hRL_v214 : buildRInf 0 48 200 1 = rIL_v214 := by decide +kernel
private theorem hTS_v214 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel
private theorem hTR_v214_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
private theorem hTR_v214 : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact hTR_v214_0
private theorem hPK_v214_0 : pluckerChunk 44 12 12 5 56 0 6 cML_v214 rIL_v214 48 40 28 0 0 = (42743, 392643) := by decide +kernel
private theorem hPK_v214_1 : pluckerChunk 44 12 12 5 56 0 6 cML_v214 rIL_v214 48 28 0 42743 392643 = (46604, 512957) := by decide +kernel
private theorem hPK_v214 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk hMF_v214 hsB_v214 hML_v214 hRL_v214
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v214_0]
  exact hPK_v214_1

theorem entry214_2751 : proved 2751 2900 sheet214 := by
  change skewCheck 2751 2900 319 0 ⟨32, 44, 12, 12, 5, 0, 72⟩ = true
  exact skewCheck_of_vals hTS_v214 hTR_v214 hPK_z214 hPK_v214 (by decide +kernel)


end Koala7039.Projection.Cases
