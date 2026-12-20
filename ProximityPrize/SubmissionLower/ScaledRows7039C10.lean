import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet10 : Device := ⟨⟨113, 155, 44, 44, 18, 26, 400⟩, 25000000, 18⟩

private def cML_z10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_z10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem hMF_z10 : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem hsB_z10 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_z10 : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_z10 := by decide +kernel
private theorem hRL_z10 : buildRInf 18 513 200 1 = rIL_z10 := by decide +kernel
private theorem hPK_z10_0 : pluckerChunk 155 44 44 18 199 18 22 cML_z10 rIL_z10 513 40 203 0 0 = (710428, 15652969) := by decide +kernel
private theorem hPK_z10_1 : pluckerChunk 155 44 44 18 199 18 22 cML_z10 rIL_z10 513 40 163 710428 15652969 = (2628379, 89867069) := by decide +kernel
private theorem hPK_z10_2 : pluckerChunk 155 44 44 18 199 18 22 cML_z10 rIL_z10 513 40 123 2628379 89867069 = (3748679, 176603649) := by decide +kernel
private theorem hPK_z10_3 : pluckerChunk 155 44 44 18 199 18 22 cML_z10 rIL_z10 513 40 83 3748679 176603649 = (4065654, 212417090) := by decide +kernel
private theorem hPK_z10_4 : pluckerChunk 155 44 44 18 199 18 22 cML_z10 rIL_z10 513 40 43 4065654 212417090 = (4065990, 212467105) := by decide +kernel
private theorem hPK_z10_5 : pluckerChunk 155 44 44 18 199 18 22 cML_z10 rIL_z10 513 40 3 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem hPK_z10_6 : pluckerChunk 155 44 44 18 199 18 22 cML_z10 rIL_z10 513 3 0 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem hPK_z10 : pluckerUGFast 155 44 44 18 199 18 = (4065990, 212467105) := by
  apply pluckerUGFast_of_chunk hMF_z10 hsB_z10 hML_z10 hRL_z10
  rw [show 44 + 199 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_0]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_1]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_2]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_3]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_4]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_5]
  exact hPK_z10_6
private def cML_v10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_v10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem hMF_v10 : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem hsB_v10 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_v10 : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_v10 := by decide +kernel
private theorem hRL_v10 : buildRInf 26 513 200 1 = rIL_v10 := by decide +kernel
private theorem hTS_v10 : triStatsFast 155 44 44 18 = (68742, 6060411, 1931730) := by decide +kernel
private theorem hTR_v10_0 : triRankChunk 113 44 44 18 80 76 0 = 473546 := by decide +kernel
private theorem hTR_v10_1 : triRankChunk 113 44 44 18 76 0 473546 = 2283647 := by decide +kernel
private theorem hTR_v10 : triRankFastB 113 155 44 44 18 = 2283647 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_0]
  exact hTR_v10_1
private theorem hPK_v10_0 : pluckerChunk 155 44 44 18 199 26 22 cML_v10 rIL_v10 513 40 203 0 0 = (662852, 19910169) := by decide +kernel
private theorem hPK_v10_1 : pluckerChunk 155 44 44 18 199 26 22 cML_v10 rIL_v10 513 40 163 662852 19910169 = (2415260, 101814327) := by decide +kernel
private theorem hPK_v10_2 : pluckerChunk 155 44 44 18 199 26 22 cML_v10 rIL_v10 513 40 123 2415260 101814327 = (3367960, 183048467) := by decide +kernel
private theorem hPK_v10_3 : pluckerChunk 155 44 44 18 199 26 22 cML_v10 rIL_v10 513 40 83 3367960 183048467 = (3556821, 205531742) := by decide +kernel
private theorem hPK_v10_4 : pluckerChunk 155 44 44 18 199 26 22 cML_v10 rIL_v10 513 40 43 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem hPK_v10_5 : pluckerChunk 155 44 44 18 199 26 22 cML_v10 rIL_v10 513 40 3 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem hPK_v10_6 : pluckerChunk 155 44 44 18 199 26 22 cML_v10 rIL_v10 513 3 0 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem hPK_v10 : pluckerUGFast 155 44 44 18 199 26 = (3556821, 205531742) := by
  apply pluckerUGFast_of_chunk hMF_v10 hsB_v10 hML_v10 hRL_v10
  rw [show 44 + 199 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_0]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_1]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_2]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_3]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_4]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_5]
  exact hPK_v10_6

theorem entry10_2341 : proved 2341 2600 sheet10 := by
  change skewCheck 2341 2600 25000000 18 ⟨113, 155, 44, 44, 18, 26, 400⟩ = true
  exact skewCheck_of_vals hTS_v10 hTR_v10 hPK_z10 hPK_v10 (by decide +kernel)

def sheet38 : Device := ⟨⟨80, 110, 32, 32, 13, 22, 390⟩, 239, 3⟩

private def cML_z38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z38 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem hMF_z38 : cFastB 32 32 13 142 32 32 = 280 := by decide +kernel
private theorem hsB_z38 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z38 : buildCMid 32 32 13 142 (nmin (110 + 1) 32) 0 = cML_z38 := by decide +kernel
private theorem hRL_z38 : buildRInf 3 280 200 1 = rIL_z38 := by decide +kernel
private theorem hPK_z38_0 : pluckerChunk 110 32 32 13 142 3 16 cML_z38 rIL_z38 280 40 134 0 0 = (481149, 3722116) := by decide +kernel
private theorem hPK_z38_1 : pluckerChunk 110 32 32 13 142 3 16 cML_z38 rIL_z38 280 40 94 481149 3722116 = (1197569, 24534355) := by decide +kernel
private theorem hPK_z38_2 : pluckerChunk 110 32 32 13 142 3 16 cML_z38 rIL_z38 280 40 54 1197569 24534355 = (1469384, 42325677) := by decide +kernel
private theorem hPK_z38_3 : pluckerChunk 110 32 32 13 142 3 16 cML_z38 rIL_z38 280 40 14 1469384 42325677 = (1477280, 43077363) := by decide +kernel
private theorem hPK_z38_4 : pluckerChunk 110 32 32 13 142 3 16 cML_z38 rIL_z38 280 14 0 1477280 43077363 = (1477280, 43077363) := by decide +kernel
private theorem hPK_z38 : pluckerUGFast 110 32 32 13 142 3 = (1477280, 43077363) := by
  apply pluckerUGFast_of_chunk hMF_z38 hsB_z38 hML_z38 hRL_z38
  rw [show 32 + 142 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_3]
  exact hPK_z38_4
private def cML_v38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v38 : cFastB 32 32 13 142 32 32 = 280 := by decide +kernel
private theorem hsB_v38 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v38 : buildCMid 32 32 13 142 (nmin (110 + 1) 32) 0 = cML_v38 := by decide +kernel
private theorem hRL_v38 : buildRInf 22 280 200 1 = rIL_v38 := by decide +kernel
private theorem hTS_v38 : triStatsFast 110 32 32 13 = (26600, 1668870, 541415) := by decide +kernel
private theorem hTR_v38_0 : triRankChunk 80 32 32 13 80 31 0 = 376585 := by decide +kernel
private theorem hTR_v38_1 : triRankChunk 80 32 32 13 31 0 376585 = 622964 := by decide +kernel
private theorem hTR_v38 : triRankFastB 80 110 32 32 13 = 622964 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_v38_0]
  exact hTR_v38_1
private theorem hPK_v38_0 : pluckerChunk 110 32 32 13 142 22 16 cML_v38 rIL_v38 280 40 134 0 0 = (376205, 10259134) := by decide +kernel
private theorem hPK_v38_1 : pluckerChunk 110 32 32 13 142 22 16 cML_v38 rIL_v38 280 40 94 376205 10259134 = (834005, 33703934) := by decide +kernel
private theorem hPK_v38_2 : pluckerChunk 110 32 32 13 142 22 16 cML_v38 rIL_v38 280 40 54 834005 33703934 = (897905, 39003621) := by decide +kernel
private theorem hPK_v38_3 : pluckerChunk 110 32 32 13 142 22 16 cML_v38 rIL_v38 280 40 14 897905 39003621 = (897905, 39003621) := by decide +kernel
private theorem hPK_v38_4 : pluckerChunk 110 32 32 13 142 22 16 cML_v38 rIL_v38 280 14 0 897905 39003621 = (897905, 39003621) := by decide +kernel
private theorem hPK_v38 : pluckerUGFast 110 32 32 13 142 22 = (897905, 39003621) := by
  apply pluckerUGFast_of_chunk hMF_v38 hsB_v38 hML_v38 hRL_v38
  rw [show 32 + 142 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_3]
  exact hPK_v38_4

theorem entry38_2601 : proved 2601 2750 sheet38 := by
  change skewCheck 2601 2750 239 3 ⟨80, 110, 32, 32, 13, 22, 390⟩ = true
  exact skewCheck_of_vals hTS_v38 hTR_v38 hPK_z38 hPK_v38 (by decide +kernel)

def sheet66 : Device := ⟨⟨74, 101, 30, 30, 10, 5, 113⟩, 8500000, 10⟩

private def cML_z66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_z66 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_z66 : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem hsB_z66 : Nat.sqrt 231 = 15 := by decide +kernel
private theorem hML_z66 : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_z66 := by decide +kernel
private theorem hRL_z66 : buildRInf 10 231 200 1 = rIL_z66 := by decide +kernel
private theorem hPK_z66_0 : pluckerChunk 101 30 30 10 131 10 15 cML_z66 rIL_z66 231 40 121 0 0 = (354134, 5640137) := by decide +kernel
private theorem hPK_z66_1 : pluckerChunk 101 30 30 10 131 10 15 cML_z66 rIL_z66 231 40 81 354134 5640137 = (751514, 22012897) := by decide +kernel
private theorem hPK_z66_2 : pluckerChunk 101 30 30 10 131 10 15 cML_z66 rIL_z66 231 40 41 751514 22012897 = (814934, 26659771) := by decide +kernel
private theorem hPK_z66_3 : pluckerChunk 101 30 30 10 131 10 15 cML_z66 rIL_z66 231 40 1 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem hPK_z66_4 : pluckerChunk 101 30 30 10 131 10 15 cML_z66 rIL_z66 231 1 0 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem hPK_z66 : pluckerUGFast 101 30 30 10 131 10 = (814934, 26659771) := by
  apply pluckerUGFast_of_chunk hMF_z66 hsB_z66 hML_z66 hRL_z66
  rw [show 30 + 131 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z66_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z66_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z66_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z66_3]
  exact hPK_z66_4
private def cML_v66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_v66 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem hMF_v66 : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem hsB_v66 : Nat.sqrt 231 = 15 := by decide +kernel
private theorem hML_v66 : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_v66 := by decide +kernel
private theorem hRL_v66 : buildRInf 5 231 200 1 = rIL_v66 := by decide +kernel
private theorem hTS_v66 : triStatsFast 101 30 30 10 = (20097, 1160236, 372020) := by decide +kernel
private theorem hTR_v66_0 : triRankChunk 74 30 30 10 80 22 0 = 337254 := by decide +kernel
private theorem hTR_v66_1 : triRankChunk 74 30 30 10 22 0 337254 = 439226 := by decide +kernel
private theorem hTR_v66 : triRankFastB 74 101 30 30 10 = 439226 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v66_0]
  exact hTR_v66_1
private theorem hPK_v66_0 : pluckerChunk 101 30 30 10 131 5 15 cML_v66 rIL_v66 231 40 121 0 0 = (380191, 4027386) := by decide +kernel
private theorem hPK_v66_1 : pluckerChunk 101 30 30 10 131 5 15 cML_v66 rIL_v66 231 40 81 380191 4027386 = (839321, 19999346) := by decide +kernel
private theorem hPK_v66_2 : pluckerChunk 101 30 30 10 131 5 15 cML_v66 rIL_v66 231 40 41 839321 19999346 = (944819, 27210952) := by decide +kernel
private theorem hPK_v66_3 : pluckerChunk 101 30 30 10 131 5 15 cML_v66 rIL_v66 231 40 1 944819 27210952 = (944819, 27210952) := by decide +kernel
private theorem hPK_v66_4 : pluckerChunk 101 30 30 10 131 5 15 cML_v66 rIL_v66 231 1 0 944819 27210952 = (944819, 27210952) := by decide +kernel
private theorem hPK_v66 : pluckerUGFast 101 30 30 10 131 5 = (944819, 27210952) := by
  apply pluckerUGFast_of_chunk hMF_v66 hsB_v66 hML_v66 hRL_v66
  rw [show 30 + 131 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v66_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v66_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v66_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v66_3]
  exact hPK_v66_4

theorem entry66_2751 : proved 2751 2900 sheet66 := by
  change skewCheck 2751 2900 8500000 10 ⟨74, 101, 30, 30, 10, 5, 113⟩ = true
  exact skewCheck_of_vals hTS_v66 hTR_v66 hPK_z66 hPK_v66 (by decide +kernel)

def sheet94 : Device := ⟨⟨62, 85, 24, 24, 9, 16, 165⟩, 229, 0⟩

private def cML_z94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z94 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem hMF_z94 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_z94 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z94 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_z94 := by decide +kernel
private theorem hRL_z94 : buildRInf 0 160 200 1 = rIL_z94 := by decide +kernel
private theorem hPK_z94_0 : pluckerChunk 85 24 24 9 109 0 12 cML_z94 rIL_z94 160 40 93 0 0 = (271686, 1579470) := by decide +kernel
private theorem hPK_z94_1 : pluckerChunk 85 24 24 9 109 0 12 cML_z94 rIL_z94 160 40 53 271686 1579470 = (533242, 9377822) := by decide +kernel
private theorem hPK_z94_2 : pluckerChunk 85 24 24 9 109 0 12 cML_z94 rIL_z94 160 40 13 533242 9377822 = (570966, 11673088) := by decide +kernel
private theorem hPK_z94_3 : pluckerChunk 85 24 24 9 109 0 12 cML_z94 rIL_z94 160 13 0 570966 11673088 = (570966, 11673088) := by decide +kernel
private theorem hPK_z94 : pluckerUGFast 85 24 24 9 109 0 = (570966, 11673088) := by
  apply pluckerUGFast_of_chunk hMF_z94 hsB_z94 hML_z94 hRL_z94
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z94_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z94_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z94_2]
  exact hPK_z94_3
private def cML_v94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v94 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_v94 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_v94 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v94 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_v94 := by decide +kernel
private theorem hRL_v94 : buildRInf 16 160 200 1 = rIL_v94 := by decide +kernel
private theorem hTS_v94 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem hTR_v94_0 : triRankChunk 62 24 24 9 80 6 0 = 214353 := by decide +kernel
private theorem hTR_v94_1 : triRankChunk 62 24 24 9 6 0 214353 = 217615 := by decide +kernel
private theorem hTR_v94 : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v94_0]
  exact hTR_v94_1
private theorem hPK_v94_0 : pluckerChunk 85 24 24 9 109 16 12 cML_v94 rIL_v94 160 40 93 0 0 = (199845, 4732680) := by decide +kernel
private theorem hPK_v94_1 : pluckerChunk 85 24 24 9 109 16 12 cML_v94 rIL_v94 160 40 53 199845 4732680 = (320640, 10624439) := by decide +kernel
private theorem hPK_v94_2 : pluckerChunk 85 24 24 9 109 16 12 cML_v94 rIL_v94 160 40 13 320640 10624439 = (320797, 10637052) := by decide +kernel
private theorem hPK_v94_3 : pluckerChunk 85 24 24 9 109 16 12 cML_v94 rIL_v94 160 13 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem hPK_v94 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk hMF_v94 hsB_v94 hML_v94 hRL_v94
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v94_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v94_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v94_2]
  exact hPK_v94_3

theorem entry94_2901 : proved 2901 3200 sheet94 := by
  change skewCheck 2901 3200 229 0 ⟨62, 85, 24, 24, 9, 16, 165⟩ = true
  exact skewCheck_of_vals hTS_v94 hTR_v94 hPK_z94 hPK_v94 (by decide +kernel)

def sheet122 : Device := ⟨⟨56, 77, 22, 22, 7, 3, 107⟩, 8500000, 7⟩

private def cML_z122 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_z122 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_z122 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_z122 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_z122 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_z122 := by decide +kernel
private theorem hRL_z122 : buildRInf 7 128 200 1 = rIL_z122 := by decide +kernel
private theorem hPK_z122_0 : pluckerChunk 77 22 22 7 99 7 11 cML_z122 rIL_z122 128 40 81 0 0 = (173752, 2672797) := by decide +kernel
private theorem hPK_z122_1 : pluckerChunk 77 22 22 7 99 7 11 cML_z122 rIL_z122 128 40 41 173752 2672797 = (271536, 6733639) := by decide +kernel
private theorem hPK_z122_2 : pluckerChunk 77 22 22 7 99 7 11 cML_z122 rIL_z122 128 40 1 271536 6733639 = (271695, 6745155) := by decide +kernel
private theorem hPK_z122_3 : pluckerChunk 77 22 22 7 99 7 11 cML_z122 rIL_z122 128 1 0 271695 6745155 = (271695, 6745155) := by decide +kernel
private theorem hPK_z122 : pluckerUGFast 77 22 22 7 99 7 = (271695, 6745155) := by
  apply pluckerUGFast_of_chunk hMF_z122 hsB_z122 hML_z122 hRL_z122
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z122_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z122_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z122_2]
  exact hPK_z122_3
private def cML_v122 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_v122 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126]
private theorem hMF_v122 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_v122 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_v122 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_v122 := by decide +kernel
private theorem hRL_v122 : buildRInf 3 128 200 1 = rIL_v122 := by decide +kernel
private theorem hTS_v122 : triStatsFast 77 22 22 7 = (8576, 375648, 115332) := by decide +kernel
private theorem hTR_v122_0 : triRankChunk 56 22 22 7 78 0 0 = 141968 := by decide +kernel
private theorem hTR_v122 : triRankFastB 56 77 22 22 7 = 141968 := by
  apply triRankFastB_of_chunk
  exact hTR_v122_0
private theorem hPK_v122_0 : pluckerChunk 77 22 22 7 99 3 11 cML_v122 rIL_v122 128 40 81 0 0 = (189897, 2039590) := by decide +kernel
private theorem hPK_v122_1 : pluckerChunk 77 22 22 7 99 3 11 cML_v122 rIL_v122 128 40 41 189897 2039590 = (315817, 6718937) := by decide +kernel
private theorem hPK_v122_2 : pluckerChunk 77 22 22 7 99 3 11 cML_v122 rIL_v122 128 40 1 315817 6718937 = (318294, 6883210) := by decide +kernel
private theorem hPK_v122_3 : pluckerChunk 77 22 22 7 99 3 11 cML_v122 rIL_v122 128 1 0 318294 6883210 = (318294, 6883210) := by decide +kernel
private theorem hPK_v122 : pluckerUGFast 77 22 22 7 99 3 = (318294, 6883210) := by
  apply pluckerUGFast_of_chunk hMF_v122 hsB_v122 hML_v122 hRL_v122
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v122_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v122_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v122_2]
  exact hPK_v122_3

theorem entry122_3201 : proved 3201 3429 sheet122 := by
  change skewCheck 3201 3429 8500000 7 ⟨56, 77, 22, 22, 7, 3, 107⟩ = true
  exact skewCheck_of_vals hTS_v122 hTR_v122 hPK_z122 hPK_v122 (by decide +kernel)

def sheet150 : Device := ⟨⟨47, 64, 19, 19, 8, 1, 140⟩, 179, 1⟩

private def cML_z150 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_z150 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_z150 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem hsB_z150 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_z150 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_z150 := by decide +kernel
private theorem hRL_z150 : buildRInf 1 108 200 1 = rIL_z150 := by decide +kernel
private theorem hPK_z150_0 : pluckerChunk 64 19 19 8 83 1 10 cML_z150 rIL_z150 108 40 62 0 0 = (139335, 1209379) := by decide +kernel
private theorem hPK_z150_1 : pluckerChunk 64 19 19 8 83 1 10 cML_z150 rIL_z150 108 40 22 139335 1209379 = (204335, 3347453) := by decide +kernel
private theorem hPK_z150_2 : pluckerChunk 64 19 19 8 83 1 10 cML_z150 rIL_z150 108 22 0 204335 3347453 = (204336, 3347517) := by decide +kernel
private theorem hPK_z150 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk hMF_z150 hsB_z150 hML_z150 hRL_z150
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z150_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z150_1]
  exact hPK_z150_2
private def cML_v150 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_v150 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_v150 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem hsB_v150 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_v150 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_v150 := by decide +kernel
private theorem hRL_v150 : buildRInf 1 108 200 1 = rIL_v150 := by decide +kernel
private theorem hTS_v150 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem hTR_v150_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem hTR_v150 : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact hTR_v150_0
private theorem hPK_v150_0 : pluckerChunk 64 19 19 8 83 1 10 cML_v150 rIL_v150 108 40 62 0 0 = (139335, 1209379) := by decide +kernel
private theorem hPK_v150_1 : pluckerChunk 64 19 19 8 83 1 10 cML_v150 rIL_v150 108 40 22 139335 1209379 = (204335, 3347453) := by decide +kernel
private theorem hPK_v150_2 : pluckerChunk 64 19 19 8 83 1 10 cML_v150 rIL_v150 108 22 0 204335 3347453 = (204336, 3347517) := by decide +kernel
private theorem hPK_v150 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk hMF_v150 hsB_v150 hML_v150 hRL_v150
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v150_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v150_1]
  exact hPK_v150_2

theorem entry150_2031 : proved 2031 2340 sheet150 := by
  change skewCheck 2031 2340 179 1 ⟨47, 64, 19, 19, 8, 1, 140⟩ = true
  exact skewCheck_of_vals hTS_v150 hTR_v150 hPK_z150 hPK_v150 (by decide +kernel)

def sheet178 : Device := ⟨⟨39, 53, 16, 16, 6, 0, 70⟩, 89, 0⟩

private def cML_z178 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z178 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_z178 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem hsB_z178 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z178 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_z178 := by decide +kernel
private theorem hRL_z178 : buildRInf 0 77 200 1 = rIL_z178 := by decide +kernel
private theorem hPK_z178_0 : pluckerChunk 53 16 16 6 69 0 8 cML_z178 rIL_z178 77 40 45 0 0 = (85025, 690402) := by decide +kernel
private theorem hPK_z178_1 : pluckerChunk 53 16 16 6 69 0 8 cML_z178 rIL_z178 77 40 5 85025 690402 = (107360, 1371795) := by decide +kernel
private theorem hPK_z178_2 : pluckerChunk 53 16 16 6 69 0 8 cML_z178 rIL_z178 77 5 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem hPK_z178 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk hMF_z178 hsB_z178 hML_z178 hRL_z178
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z178_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z178_1]
  exact hPK_z178_2
private def cML_v178 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v178 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_v178 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem hsB_v178 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v178 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_v178 := by decide +kernel
private theorem hRL_v178 : buildRInf 0 77 200 1 = rIL_v178 := by decide +kernel
private theorem hTS_v178 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem hTR_v178_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem hTR_v178 : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact hTR_v178_0
private theorem hPK_v178_0 : pluckerChunk 53 16 16 6 69 0 8 cML_v178 rIL_v178 77 40 45 0 0 = (85025, 690402) := by decide +kernel
private theorem hPK_v178_1 : pluckerChunk 53 16 16 6 69 0 8 cML_v178 rIL_v178 77 40 5 85025 690402 = (107360, 1371795) := by decide +kernel
private theorem hPK_v178_2 : pluckerChunk 53 16 16 6 69 0 8 cML_v178 rIL_v178 77 5 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem hPK_v178 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk hMF_v178 hsB_v178 hML_v178 hRL_v178
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v178_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v178_1]
  exact hPK_v178_2

theorem entry178_2601 : proved 2601 2750 sheet178 := by
  change skewCheck 2601 2750 89 0 ⟨39, 53, 16, 16, 6, 0, 70⟩ = true
  exact skewCheck_of_vals hTS_v178 hTR_v178 hPK_z178 hPK_v178 (by decide +kernel)

def sheet206 : Device := ⟨⟨33, 45, 13, 13, 4, 0, 67⟩, 319, 0⟩

private def cML_z206 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_z206 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z206 : cFastB 13 13 4 58 13 13 = 50 := by decide +kernel
private theorem hsB_z206 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem hML_z206 : buildCMid 13 13 4 58 (nmin (45 + 1) 13) 0 = cML_z206 := by decide +kernel
private theorem hRL_z206 : buildRInf 0 50 200 1 = rIL_z206 := by decide +kernel
private theorem hPK_z206_0 : pluckerChunk 45 13 13 4 58 0 7 cML_z206 rIL_z206 50 40 31 0 0 = (45546, 412810) := by decide +kernel
private theorem hPK_z206_1 : pluckerChunk 45 13 13 4 58 0 7 cML_z206 rIL_z206 50 31 0 45546 412810 = (50344, 561403) := by decide +kernel
private theorem hPK_z206 : pluckerUGFast 45 13 13 4 58 0 = (50344, 561403) := by
  apply pluckerUGFast_of_chunk hMF_z206 hsB_z206 hML_z206 hRL_z206
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z206_0]
  exact hPK_z206_1
private def cML_v206 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_v206 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v206 : cFastB 13 13 4 58 13 13 = 50 := by decide +kernel
private theorem hsB_v206 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem hML_v206 : buildCMid 13 13 4 58 (nmin (45 + 1) 13) 0 = cML_v206 := by decide +kernel
private theorem hRL_v206 : buildRInf 0 50 200 1 = rIL_v206 := by decide +kernel
private theorem hTS_v206 : triStatsFast 45 13 13 4 = (1975, 50600, 15485) := by decide +kernel
private theorem hTR_v206_0 : triRankChunk 33 13 13 4 46 0 0 = 19650 := by decide +kernel
private theorem hTR_v206 : triRankFastB 33 45 13 13 4 = 19650 := by
  apply triRankFastB_of_chunk
  exact hTR_v206_0
private theorem hPK_v206_0 : pluckerChunk 45 13 13 4 58 0 7 cML_v206 rIL_v206 50 40 31 0 0 = (45546, 412810) := by decide +kernel
private theorem hPK_v206_1 : pluckerChunk 45 13 13 4 58 0 7 cML_v206 rIL_v206 50 31 0 45546 412810 = (50344, 561403) := by decide +kernel
private theorem hPK_v206 : pluckerUGFast 45 13 13 4 58 0 = (50344, 561403) := by
  apply pluckerUGFast_of_chunk hMF_v206 hsB_v206 hML_v206 hRL_v206
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v206_0]
  exact hPK_v206_1

theorem entry206_2901 : proved 2901 3200 sheet206 := by
  change skewCheck 2901 3200 319 0 ⟨33, 45, 13, 13, 4, 0, 67⟩ = true
  exact skewCheck_of_vals hTS_v206 hTR_v206 hPK_z206 hPK_v206 (by decide +kernel)


end Koala7039.Projection.Cases
