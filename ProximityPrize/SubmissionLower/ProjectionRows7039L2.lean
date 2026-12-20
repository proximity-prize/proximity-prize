import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device32 : Device := ⟨⟨126, 172, 53, 53, 24, 53, 278⟩, 399, 4⟩

private def cML_z32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_z32 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem hMF_z32 : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem hsB_z32 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_z32 : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_z32 := by decide +kernel
private theorem hRL_z32 : buildRInf 4 750 200 1 = rIL_z32 := by decide +kernel
private theorem hPK_z32_0 : pluckerChunk 172 53 53 24 225 4 27 cML_z32 rIL_z32 750 40 238 0 0 = (895251, 7177140) := by decide +kernel
private theorem hPK_z32_1 : pluckerChunk 172 53 53 24 225 4 27 cML_z32 rIL_z32 750 40 198 895251 7177140 = (4527522, 66723952) := by decide +kernel
private theorem hPK_z32_2 : pluckerChunk 172 53 53 24 225 4 27 cML_z32 rIL_z32 750 40 158 4527522 66723952 = (7448791, 206071183) := by decide +kernel
private theorem hPK_z32_3 : pluckerChunk 172 53 53 24 225 4 27 cML_z32 rIL_z32 750 40 118 7448791 206071183 = (9171871, 355292643) := by decide +kernel
private theorem hPK_z32_4 : pluckerChunk 172 53 53 24 225 4 27 cML_z32 rIL_z32 750 40 78 9171871 355292643 = (9736736, 424583516) := by decide +kernel
private theorem hPK_z32_5 : pluckerChunk 172 53 53 24 225 4 27 cML_z32 rIL_z32 750 40 38 9736736 424583516 = (9750960, 426779976) := by decide +kernel
private theorem hPK_z32_6 : pluckerChunk 172 53 53 24 225 4 27 cML_z32 rIL_z32 750 38 0 9750960 426779976 = (9750960, 426779976) := by decide +kernel
private theorem hPK_z32 : pluckerUGFast 172 53 53 24 225 4 = (9750960, 426779976) := by
  apply pluckerUGFast_of_chunk hMF_z32 hsB_z32 hML_z32 hRL_z32
  rw [show 53 + 225 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_5]
  exact hPK_z32_6
private def cML_v32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_v32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem hMF_v32 : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem hsB_v32 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_v32 : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_v32 := by decide +kernel
private theorem hRL_v32 : buildRInf 53 750 200 1 = rIL_v32 := by decide +kernel
private theorem hTS_v32 : triStatsFast 172 53 53 24 = (109875, 10857500, 3754100) := by decide +kernel
private theorem hTR_v32_0 : triRankChunk 126 53 53 24 80 93 0 = 653633 := by decide +kernel
private theorem hTR_v32_1 : triRankChunk 126 53 53 24 80 13 653633 = 3980074 := by decide +kernel
private theorem hTR_v32_2 : triRankChunk 126 53 53 24 13 0 3980074 = 4033309 := by decide +kernel
private theorem hTR_v32 : triRankFastB 126 172 53 53 24 = 4033309 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_v32_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_v32_1]
  exact hTR_v32_2
private theorem hPK_v32_0 : pluckerChunk 172 53 53 24 225 53 27 cML_v32 rIL_v32 750 40 238 0 0 = (603701, 34433978) := by decide +kernel
private theorem hPK_v32_1 : pluckerChunk 172 53 53 24 225 53 27 cML_v32 rIL_v32 750 40 198 603701 34433978 = (2777198, 183004331) := by decide +kernel
private theorem hPK_v32_2 : pluckerChunk 172 53 53 24 225 53 27 cML_v32 rIL_v32 750 40 158 2777198 183004331 = (3979558, 308030065) := by decide +kernel
private theorem hPK_v32_3 : pluckerChunk 172 53 53 24 225 53 27 cML_v32 rIL_v32 750 40 118 3979558 308030065 = (4151548, 331683483) := by decide +kernel
private theorem hPK_v32_4 : pluckerChunk 172 53 53 24 225 53 27 cML_v32 rIL_v32 750 40 78 4151548 331683483 = (4151548, 331683483) := by decide +kernel
private theorem hPK_v32_5 : pluckerChunk 172 53 53 24 225 53 27 cML_v32 rIL_v32 750 40 38 4151548 331683483 = (4151548, 331683483) := by decide +kernel
private theorem hPK_v32_6 : pluckerChunk 172 53 53 24 225 53 27 cML_v32 rIL_v32 750 38 0 4151548 331683483 = (4151548, 331683483) := by decide +kernel
private theorem hPK_v32 : pluckerUGFast 172 53 53 24 225 53 = (4151548, 331683483) := by
  apply pluckerUGFast_of_chunk hMF_v32 hsB_v32 hML_v32 hRL_v32
  rw [show 53 + 225 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_5]
  exact hPK_v32_6

theorem checked32_2031 : proved 2031 2600 device32 := by
  change skewCheck 2031 2600 399 4 ⟨126, 172, 53, 53, 24, 53, 278⟩ = true
  exact skewCheck_of_vals hTS_v32 hTR_v32 hPK_z32 hPK_v32 (by decide +kernel)

def device35 : Device := ⟨⟨79, 108, 32, 32, 12, 5, 135⟩, 8500000, 12⟩

private def cML_z35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_z35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem hMF_z35 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem hsB_z35 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem hML_z35 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_z35 := by decide +kernel
private theorem hRL_z35 : buildRInf 12 273 200 1 = rIL_z35 := by decide +kernel
private theorem hPK_z35_0 : pluckerChunk 108 32 32 12 140 12 16 cML_z35 rIL_z35 273 40 132 0 0 = (413112, 7144772) := by decide +kernel
private theorem hPK_z35_1 : pluckerChunk 108 32 32 12 140 12 16 cML_z35 rIL_z35 273 40 92 413112 7144772 = (947252, 29390972) := by decide +kernel
private theorem hPK_z35_2 : pluckerChunk 108 32 32 12 140 12 16 cML_z35 rIL_z35 273 40 52 947252 29390972 = (1064388, 38191634) := by decide +kernel
private theorem hPK_z35_3 : pluckerChunk 108 32 32 12 140 12 16 cML_z35 rIL_z35 273 40 12 1064388 38191634 = (1064388, 38191634) := by decide +kernel
private theorem hPK_z35_4 : pluckerChunk 108 32 32 12 140 12 16 cML_z35 rIL_z35 273 12 0 1064388 38191634 = (1064388, 38191634) := by decide +kernel
private theorem hPK_z35 : pluckerUGFast 108 32 32 12 140 12 = (1064388, 38191634) := by
  apply pluckerUGFast_of_chunk hMF_z35 hsB_z35 hML_z35 hRL_z35
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_3]
  exact hPK_z35_4
private def cML_v35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_v35 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261]
private theorem hMF_v35 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem hsB_v35 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem hML_v35 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_v35 := by decide +kernel
private theorem hRL_v35 : buildRInf 5 273 200 1 = rIL_v35 := by decide +kernel
private theorem hTS_v35 : triStatsFast 108 32 32 12 = (25389, 1567202, 510874) := by decide +kernel
private theorem hTR_v35_0 : triRankChunk 79 32 32 12 80 29 0 = 380518 := by decide +kernel
private theorem hTR_v35_1 : triRankChunk 79 32 32 12 29 0 380518 = 590222 := by decide +kernel
private theorem hTR_v35 : triRankFastB 79 108 32 32 12 = 590222 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v35_0]
  exact hTR_v35_1
private theorem hPK_v35_0 : pluckerChunk 108 32 32 12 140 5 16 cML_v35 rIL_v35 273 40 132 0 0 = (451898, 4511184) := by decide +kernel
private theorem hPK_v35_1 : pluckerChunk 108 32 32 12 140 5 16 cML_v35 rIL_v35 273 40 92 451898 4511184 = (1086922, 25269228) := by decide +kernel
private theorem hPK_v35_2 : pluckerChunk 108 32 32 12 140 5 16 cML_v35 rIL_v35 273 40 52 1086922 25269228 = (1290207, 39150901) := by decide +kernel
private theorem hPK_v35_3 : pluckerChunk 108 32 32 12 140 5 16 cML_v35 rIL_v35 273 40 12 1290207 39150901 = (1291471, 39276305) := by decide +kernel
private theorem hPK_v35_4 : pluckerChunk 108 32 32 12 140 5 16 cML_v35 rIL_v35 273 12 0 1291471 39276305 = (1291471, 39276305) := by decide +kernel
private theorem hPK_v35 : pluckerUGFast 108 32 32 12 140 5 = (1291471, 39276305) := by
  apply pluckerUGFast_of_chunk hMF_v35 hsB_v35 hML_v35 hRL_v35
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_3]
  exact hPK_v35_4

theorem checked35_2031 : proved 2031 2600 device35 := by
  change skewCheck 2031 2600 8500000 12 ⟨79, 108, 32, 32, 12, 5, 135⟩ = true
  exact skewCheck_of_vals hTS_v35 hTR_v35 hPK_z35 hPK_v35 (by decide +kernel)

def device38 : Device := ⟨⟨54, 74, 22, 22, 8, 1, 274⟩, 8500000, 8⟩

private def cML_z38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_z38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z38 : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem hsB_z38 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_z38 : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_z38 := by decide +kernel
private theorem hRL_z38 : buildRInf 8 135 200 1 = rIL_z38 := by decide +kernel
private theorem hPK_z38_0 : pluckerChunk 74 22 22 8 96 8 11 cML_z38 rIL_z38 135 40 78 0 0 = (167491, 2723590) := by decide +kernel
private theorem hPK_z38_1 : pluckerChunk 74 22 22 8 96 8 11 cML_z38 rIL_z38 135 40 38 167491 2723590 = (251437, 6181094) := by decide +kernel
private theorem hPK_z38_2 : pluckerChunk 74 22 22 8 96 8 11 cML_z38 rIL_z38 135 38 0 251437 6181094 = (251437, 6181094) := by decide +kernel
private theorem hPK_z38 : pluckerUGFast 74 22 22 8 96 8 = (251437, 6181094) := by
  apply pluckerUGFast_of_chunk hMF_z38 hsB_z38 hML_z38 hRL_z38
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_1]
  exact hPK_z38_2
private def cML_v38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_v38 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_v38 : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem hsB_v38 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_v38 : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_v38 := by decide +kernel
private theorem hRL_v38 : buildRInf 1 135 200 1 = rIL_v38 := by decide +kernel
private theorem hTS_v38 : triStatsFast 74 22 22 8 = (8640, 365490, 118500) := by decide +kernel
private theorem hTR_v38_0 : triRankChunk 54 22 22 8 75 0 0 = 137519 := by decide +kernel
private theorem hTR_v38 : triRankFastB 54 74 22 22 8 = 137519 := by
  apply triRankFastB_of_chunk
  exact hTR_v38_0
private theorem hPK_v38_0 : pluckerChunk 74 22 22 8 96 1 11 cML_v38 rIL_v38 135 40 78 0 0 = (198335, 1551534) := by decide +kernel
private theorem hPK_v38_1 : pluckerChunk 74 22 22 8 96 1 11 cML_v38 rIL_v38 135 40 38 198335 1551534 = (338750, 6166448) := by decide +kernel
private theorem hPK_v38_2 : pluckerChunk 74 22 22 8 96 1 11 cML_v38 rIL_v38 135 38 0 338750 6166448 = (342880, 6420973) := by decide +kernel
private theorem hPK_v38 : pluckerUGFast 74 22 22 8 96 1 = (342880, 6420973) := by
  apply pluckerUGFast_of_chunk hMF_v38 hsB_v38 hML_v38 hRL_v38
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_1]
  exact hPK_v38_2

theorem checked38_2031 : proved 2031 2600 device38 := by
  change skewCheck 2031 2600 8500000 8 ⟨54, 74, 22, 22, 8, 1, 274⟩ = true
  exact skewCheck_of_vals hTS_v38 hTR_v38 hPK_z38 hPK_v38 (by decide +kernel)


end Koala7039.Projection
