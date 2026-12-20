import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet2 : Device := ⟨⟨135, 185, 53, 53, 18, 35, 352⟩, 25000000, 18⟩

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 494, 513, 531, 548, 564, 579, 593, 606, 618, 629, 639, 648, 656, 663, 669, 674, 678, 681, 683]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677]
private theorem hMF_z2 : cFastB 53 53 18 238 53 53 = 684 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 684 = 26 := by decide +kernel
private theorem hML_z2 : buildCMid 53 53 18 238 (nmin (185 + 1) 53) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 18 684 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 40 251 0 0 = (888838, 19574029) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 40 211 888838 19574029 = (4114844, 129631865) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 40 171 4114844 129631865 = (6512004, 299391025) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 40 131 6512004 299391025 = (7814764, 442590185) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 40 91 7814764 442590185 = (8095424, 483249566) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 40 51 8095424 483249566 = (8095424, 483249566) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 40 11 8095424 483249566 = (8095424, 483249566) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 185 53 53 18 238 18 26 cML_z2 rIL_z2 684 11 0 8095424 483249566 = (8095424, 483249566) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 185 53 53 18 238 18 = (8095424, 483249566) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 53 + 238 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 494, 513, 531, 548, 564, 579, 593, 606, 618, 629, 639, 648, 656, 663, 669, 674, 678, 681, 683]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem hMF_v2 : cFastB 53 53 18 238 53 53 = 684 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 684 = 26 := by decide +kernel
private theorem hML_v2 : buildCMid 53 53 18 238 (nmin (185 + 1) 53) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 35 684 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 185 53 53 18 = (109098, 11489946, 3596814) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 135 53 53 18 80 106 0 = 510618 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 135 53 53 18 80 26 510618 = 3957791 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 135 53 53 18 26 0 3957791 = 4329260 := by decide +kernel
private theorem hTR_v2 : triRankFastB 135 185 53 53 18 = 4329260 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 40 251 0 0 = (787739, 30743658) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 40 211 787739 30743658 = (3570339, 173583955) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 40 171 3570339 173583955 = (5489019, 342606235) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 40 131 5489019 342606235 = (6313924, 446869354) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 40 91 6313924 446869354 = (6365664, 455137850) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 40 51 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 40 11 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 185 53 53 18 238 35 26 cML_v2 rIL_v2 684 11 0 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 185 53 53 18 238 35 = (6365664, 455137850) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 53 + 238 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem entry2_2601 : proved 2601 2750 sheet2 := by
  change skewCheck 2601 2750 25000000 18 ⟨135, 185, 53, 53, 18, 35, 352⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

def sheet30 : Device := ⟨⟨92, 126, 37, 37, 13, 12, 155⟩, 8500000, 13⟩

private def cML_z30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_z30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem hMF_z30 : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem hsB_z30 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem hML_z30 : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_z30 := by decide +kernel
private theorem hRL_z30 : buildRInf 13 350 200 1 = rIL_z30 := by decide +kernel
private theorem hPK_z30_0 : pluckerChunk 126 37 37 13 163 13 18 cML_z30 rIL_z30 350 40 160 0 0 = (543850, 9470062) := by decide +kernel
private theorem hPK_z30_1 : pluckerChunk 126 37 37 13 163 13 18 cML_z30 rIL_z30 350 40 120 543850 9470062 = (1491624, 46548414) := by decide +kernel
private theorem hPK_z30_2 : pluckerChunk 126 37 37 13 163 13 18 cML_z30 rIL_z30 350 40 80 1491624 46548414 = (1879614, 76302462) := by decide +kernel
private theorem hPK_z30_3 : pluckerChunk 126 37 37 13 163 13 18 cML_z30 rIL_z30 350 40 40 1879614 76302462 = (1894960, 77959797) := by decide +kernel
private theorem hPK_z30_4 : pluckerChunk 126 37 37 13 163 13 18 cML_z30 rIL_z30 350 40 0 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem hPK_z30 : pluckerUGFast 126 37 37 13 163 13 = (1894960, 77959797) := by
  apply pluckerUGFast_of_chunk hMF_z30 hsB_z30 hML_z30 hRL_z30
  rw [show 37 + 163 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_0]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_1]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_2]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_3]
  exact hPK_z30_4
private def cML_v30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_v30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem hMF_v30 : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem hsB_v30 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem hML_v30 : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_v30 := by decide +kernel
private theorem hRL_v30 : buildRInf 12 350 200 1 = rIL_v30 := by decide +kernel
private theorem hTS_v30 : triStatsFast 126 37 37 13 = (37975, 2731750, 876120) := by decide +kernel
private theorem hTR_v30_0 : triRankChunk 92 37 37 13 80 47 0 = 418211 := by decide +kernel
private theorem hTR_v30_1 : triRankChunk 92 37 37 13 47 0 418211 = 1026161 := by decide +kernel
private theorem hTR_v30 : triRankFastB 92 126 37 37 13 = 1026161 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_v30_0]
  exact hTR_v30_1
private theorem hPK_v30_0 : pluckerChunk 126 37 37 13 163 12 18 cML_v30 rIL_v30 350 40 160 0 0 = (549581, 9017617) := by decide +kernel
private theorem hPK_v30_1 : pluckerChunk 126 37 37 13 163 12 18 cML_v30 rIL_v30 350 40 120 549581 9017617 = (1513377, 45640577) := by decide +kernel
private theorem hPK_v30_2 : pluckerChunk 126 37 37 13 163 12 18 cML_v30 rIL_v30 350 40 80 1513377 45640577 = (1917418, 76215370) := by decide +kernel
private theorem hPK_v30_3 : pluckerChunk 126 37 37 13 163 12 18 cML_v30 rIL_v30 350 40 40 1917418 76215370 = (1936440, 78248901) := by decide +kernel
private theorem hPK_v30_4 : pluckerChunk 126 37 37 13 163 12 18 cML_v30 rIL_v30 350 40 0 1936440 78248901 = (1936440, 78248901) := by decide +kernel
private theorem hPK_v30 : pluckerUGFast 126 37 37 13 163 12 = (1936440, 78248901) := by
  apply pluckerUGFast_of_chunk hMF_v30 hsB_v30 hML_v30 hRL_v30
  rw [show 37 + 163 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_0]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_1]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_2]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_3]
  exact hPK_v30_4

theorem entry30_2751 : proved 2751 2900 sheet30 := by
  change skewCheck 2751 2900 8500000 13 ⟨92, 126, 37, 37, 13, 12, 155⟩ = true
  exact skewCheck_of_vals hTS_v30 hTR_v30 hPK_z30 hPK_v30 (by decide +kernel)

def sheet58 : Device := ⟨⟨76, 104, 32, 32, 15, 10, 109⟩, 179, 2⟩

private def cML_z58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_z58 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem hMF_z58 : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem hsB_z58 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_z58 : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_z58 := by decide +kernel
private theorem hRL_z58 : buildRInf 2 288 200 1 = rIL_z58 := by decide +kernel
private theorem hPK_z58_0 : pluckerChunk 104 32 32 15 136 2 16 cML_z58 rIL_z58 288 40 128 0 0 = (461781, 3024930) := by decide +kernel
private theorem hPK_z58_1 : pluckerChunk 104 32 32 15 136 2 16 cML_z58 rIL_z58 288 40 88 461781 3024930 = (1156401, 21500054) := by decide +kernel
private theorem hPK_z58_2 : pluckerChunk 104 32 32 15 136 2 16 cML_z58 rIL_z58 288 40 48 1156401 21500054 = (1397702, 36498694) := by decide +kernel
private theorem hPK_z58_3 : pluckerChunk 104 32 32 15 136 2 16 cML_z58 rIL_z58 288 40 8 1397702 36498694 = (1401675, 36863424) := by decide +kernel
private theorem hPK_z58_4 : pluckerChunk 104 32 32 15 136 2 16 cML_z58 rIL_z58 288 8 0 1401675 36863424 = (1401675, 36863424) := by decide +kernel
private theorem hPK_z58 : pluckerUGFast 104 32 32 15 136 2 = (1401675, 36863424) := by
  apply pluckerUGFast_of_chunk hMF_z58 hsB_z58 hML_z58 hRL_z58
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z58_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z58_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z58_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z58_3]
  exact hPK_z58_4
private def cML_v58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_v58 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem hMF_v58 : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem hsB_v58 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_v58 : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_v58 := by decide +kernel
private theorem hRL_v58 : buildRInf 10 288 200 1 = rIL_v58 := by decide +kernel
private theorem hTS_v58 : triStatsFast 104 32 32 15 = (25632, 1530984, 527960) := by decide +kernel
private theorem hTR_v58_0 : triRankChunk 76 32 32 15 80 25 0 = 412264 := by decide +kernel
private theorem hTR_v58_1 : triRankChunk 76 32 32 15 25 0 412264 = 568510 := by decide +kernel
private theorem hTR_v58 : triRankFastB 76 104 32 32 15 = 568510 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v58_0]
  exact hTR_v58_1
private theorem hPK_v58_0 : pluckerChunk 104 32 32 15 136 10 16 cML_v58 rIL_v58 288 40 128 0 0 = (415211, 6256391) := by decide +kernel
private theorem hPK_v58_1 : pluckerChunk 104 32 32 15 136 10 16 cML_v58 rIL_v58 288 40 88 415211 6256391 = (963926, 27542733) := by decide +kernel
private theorem hPK_v58_2 : pluckerChunk 104 32 32 15 136 10 16 cML_v58 rIL_v58 288 40 48 963926 27542733 = (1077716, 35726261) := by decide +kernel
private theorem hPK_v58_3 : pluckerChunk 104 32 32 15 136 10 16 cML_v58 rIL_v58 288 40 8 1077716 35726261 = (1077716, 35726261) := by decide +kernel
private theorem hPK_v58_4 : pluckerChunk 104 32 32 15 136 10 16 cML_v58 rIL_v58 288 8 0 1077716 35726261 = (1077716, 35726261) := by decide +kernel
private theorem hPK_v58 : pluckerUGFast 104 32 32 15 136 10 = (1077716, 35726261) := by
  apply pluckerUGFast_of_chunk hMF_v58 hsB_v58 hML_v58 hRL_v58
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v58_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v58_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v58_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v58_3]
  exact hPK_v58_4

theorem entry58_2341 : proved 2341 2600 sheet58 := by
  change skewCheck 2341 2600 179 2 ⟨76, 104, 32, 32, 15, 10, 109⟩ = true
  exact skewCheck_of_vals hTS_v58 hTR_v58 hPK_z58 hPK_v58 (by decide +kernel)

def sheet86 : Device := ⟨⟨67, 92, 26, 26, 9, 3, 143⟩, 8500000, 9⟩

private def cML_z86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_z86 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem hMF_z86 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem hsB_z86 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_z86 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_z86 := by decide +kernel
private theorem hRL_z86 : buildRInf 9 180 200 1 = rIL_z86 := by decide +kernel
private theorem hPK_z86_0 : pluckerChunk 92 26 26 9 118 9 13 cML_z86 rIL_z86 180 40 104 0 0 = (274254, 4411176) := by decide +kernel
private theorem hPK_z86_1 : pluckerChunk 92 26 26 9 118 9 13 cML_z86 rIL_z86 180 40 64 274254 4411176 = (515934, 14744496) := by decide +kernel
private theorem hPK_z86_2 : pluckerChunk 92 26 26 9 118 9 13 cML_z86 rIL_z86 180 40 24 515934 14744496 = (533868, 16051702) := by decide +kernel
private theorem hPK_z86_3 : pluckerChunk 92 26 26 9 118 9 13 cML_z86 rIL_z86 180 24 0 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem hPK_z86 : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk hMF_z86 hsB_z86 hML_z86 hRL_z86
  rw [show 26 + 118 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z86_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z86_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z86_2]
  exact hPK_z86_3
private def cML_v86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_v86 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem hMF_v86 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem hsB_v86 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_v86 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_v86 := by decide +kernel
private theorem hRL_v86 : buildRInf 3 180 200 1 = rIL_v86 := by decide +kernel
private theorem hTS_v86 : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel
private theorem hTR_v86_0 : triRankChunk 67 26 26 9 80 13 0 = 259435 := by decide +kernel
private theorem hTR_v86_1 : triRankChunk 67 26 26 9 13 0 259435 = 285270 := by decide +kernel
private theorem hTR_v86 : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_v86_0]
  exact hTR_v86_1
private theorem hPK_v86_0 : pluckerChunk 92 26 26 9 118 3 13 cML_v86 rIL_v86 180 40 104 0 0 = (303348, 2827351) := by decide +kernel
private theorem hPK_v86_1 : pluckerChunk 92 26 26 9 118 3 13 cML_v86 rIL_v86 180 40 64 303348 2827351 = (606258, 13377445) := by decide +kernel
private theorem hPK_v86_2 : pluckerChunk 92 26 26 9 118 3 13 cML_v86 rIL_v86 180 40 24 606258 13377445 = (652727, 16460773) := by decide +kernel
private theorem hPK_v86_3 : pluckerChunk 92 26 26 9 118 3 13 cML_v86 rIL_v86 180 24 0 652727 16460773 = (652727, 16460773) := by decide +kernel
private theorem hPK_v86 : pluckerUGFast 92 26 26 9 118 3 = (652727, 16460773) := by
  apply pluckerUGFast_of_chunk hMF_v86 hsB_v86 hML_v86 hRL_v86
  rw [show 26 + 118 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v86_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v86_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v86_2]
  exact hPK_v86_3

theorem entry86_2341 : proved 2341 2600 sheet86 := by
  change skewCheck 2341 2600 8500000 9 ⟨67, 92, 26, 26, 9, 3, 143⟩ = true
  exact skewCheck_of_vals hTS_v86 hTR_v86 hPK_z86 hPK_v86 (by decide +kernel)

def sheet114 : Device := ⟨⟨57, 78, 24, 24, 9, 5, 100⟩, 179, 2⟩

private def cML_z114 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z114 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem hMF_z114 : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem hsB_z114 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z114 : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_z114 := by decide +kernel
private theorem hRL_z114 : buildRInf 2 160 200 1 = rIL_z114 := by decide +kernel
private theorem hPK_z114_0 : pluckerChunk 78 24 24 9 102 2 12 cML_z114 rIL_z114 160 40 86 0 0 = (232971, 1985145) := by decide +kernel
private theorem hPK_z114_1 : pluckerChunk 78 24 24 9 102 2 12 cML_z114 rIL_z114 160 40 46 232971 1985145 = (419146, 8191864) := by decide +kernel
private theorem hPK_z114_2 : pluckerChunk 78 24 24 9 102 2 12 cML_z114 rIL_z114 160 40 6 419146 8191864 = (428038, 8747934) := by decide +kernel
private theorem hPK_z114_3 : pluckerChunk 78 24 24 9 102 2 12 cML_z114 rIL_z114 160 6 0 428038 8747934 = (428038, 8747934) := by decide +kernel
private theorem hPK_z114 : pluckerUGFast 78 24 24 9 102 2 = (428038, 8747934) := by
  apply pluckerUGFast_of_chunk hMF_z114 hsB_z114 hML_z114 hRL_z114
  rw [show 24 + 102 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z114_0]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z114_1]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z114_2]
  exact hPK_z114_3
private def cML_v114 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v114 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem hMF_v114 : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem hsB_v114 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v114 : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_v114 := by decide +kernel
private theorem hRL_v114 : buildRInf 5 160 200 1 = rIL_v114 := by decide +kernel
private theorem hTS_v114 : triStatsFast 78 24 24 9 = (10720, 480040, 161105) := by decide +kernel
private theorem hTR_v114_0 : triRankChunk 57 24 24 9 79 0 0 = 179211 := by decide +kernel
private theorem hTR_v114 : triRankFastB 57 78 24 24 9 = 179211 := by
  apply triRankFastB_of_chunk
  exact hTR_v114_0
private theorem hPK_v114_0 : pluckerChunk 78 24 24 9 102 5 12 cML_v114 rIL_v114 160 40 86 0 0 = (217854, 2661592) := by decide +kernel
private theorem hPK_v114_1 : pluckerChunk 78 24 24 9 102 5 12 cML_v114 rIL_v114 160 40 46 217854 2661592 = (371004, 8442580) := by decide +kernel
private theorem hPK_v114_2 : pluckerChunk 78 24 24 9 102 5 12 cML_v114 rIL_v114 160 40 6 371004 8442580 = (373609, 8617667) := by decide +kernel
private theorem hPK_v114_3 : pluckerChunk 78 24 24 9 102 5 12 cML_v114 rIL_v114 160 6 0 373609 8617667 = (373609, 8617667) := by decide +kernel
private theorem hPK_v114 : pluckerUGFast 78 24 24 9 102 5 = (373609, 8617667) := by
  apply pluckerUGFast_of_chunk hMF_v114 hsB_v114 hML_v114 hRL_v114
  rw [show 24 + 102 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v114_0]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v114_1]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v114_2]
  exact hPK_v114_3

theorem entry114_2751 : proved 2751 2900 sheet114 := by
  change skewCheck 2751 2900 179 2 ⟨57, 78, 24, 24, 9, 5, 100⟩ = true
  exact skewCheck_of_vals hTS_v114 hTR_v114 hPK_z114 hPK_v114 (by decide +kernel)

def sheet142 : Device := ⟨⟨49, 67, 20, 20, 8, 4, 64⟩, 319, 0⟩

private def cML_z142 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z142 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z142 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_z142 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z142 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_z142 := by decide +kernel
private theorem hRL_z142 : buildRInf 0 117 200 1 = rIL_z142 := by decide +kernel
private theorem hPK_z142_0 : pluckerChunk 67 20 20 8 87 0 10 cML_z142 rIL_z142 117 40 67 0 0 = (162668, 1111062) := by decide +kernel
private theorem hPK_z142_1 : pluckerChunk 67 20 20 8 87 0 10 cML_z142 rIL_z142 117 40 27 162668 1111062 = (259152, 4112562) := by decide +kernel
private theorem hPK_z142_2 : pluckerChunk 67 20 20 8 87 0 10 cML_z142 rIL_z142 117 27 0 259152 4112562 = (259884, 4156234) := by decide +kernel
private theorem hPK_z142 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk hMF_z142 hsB_z142 hML_z142 hRL_z142
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z142_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z142_1]
  exact hPK_z142_2
private def cML_v142 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v142 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem hMF_v142 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_v142 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v142 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_v142 := by decide +kernel
private theorem hRL_v142 : buildRInf 4 117 200 1 = rIL_v142 := by decide +kernel
private theorem hTS_v142 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem hTR_v142_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem hTR_v142 : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact hTR_v142_0
private theorem hPK_v142_0 : pluckerChunk 67 20 20 8 87 4 10 cML_v142 rIL_v142 117 40 67 0 0 = (143714, 1780449) := by decide +kernel
private theorem hPK_v142_1 : pluckerChunk 67 20 20 8 87 4 10 cML_v142 rIL_v142 117 40 27 143714 1780449 = (206024, 4077469) := by decide +kernel
private theorem hPK_v142_2 : pluckerChunk 67 20 20 8 87 4 10 cML_v142 rIL_v142 117 27 0 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem hPK_v142 : pluckerUGFast 67 20 20 8 87 4 = (206024, 4077469) := by
  apply pluckerUGFast_of_chunk hMF_v142 hsB_v142 hML_v142 hRL_v142
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v142_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v142_1]
  exact hPK_v142_2

theorem entry142_2601 : proved 2601 2750 sheet142 := by
  change skewCheck 2601 2750 319 0 ⟨49, 67, 20, 20, 8, 4, 64⟩ = true
  exact skewCheck_of_vals hTS_v142 hTR_v142 hPK_z142 hPK_v142 (by decide +kernel)

def sheet170 : Device := ⟨⟨41, 56, 17, 17, 7, 2, 71⟩, 229, 0⟩

private def cML_z170 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z170 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z170 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_z170 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z170 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_z170 := by decide +kernel
private theorem hRL_z170 : buildRInf 0 88 200 1 = rIL_z170 := by decide +kernel
private theorem hPK_z170_0 : pluckerChunk 56 17 17 7 73 0 9 cML_z170 rIL_z170 88 40 50 0 0 = (102722, 795086) := by decide +kernel
private theorem hPK_z170_1 : pluckerChunk 56 17 17 7 73 0 9 cML_z170 rIL_z170 88 40 10 102722 795086 = (136925, 1836410) := by decide +kernel
private theorem hPK_z170_2 : pluckerChunk 56 17 17 7 73 0 9 cML_z170 rIL_z170 88 10 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem hPK_z170 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk hMF_z170 hsB_z170 hML_z170 hRL_z170
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z170_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z170_1]
  exact hPK_z170_2
private def cML_v170 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v170 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem hMF_v170 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_v170 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v170 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_v170 := by decide +kernel
private theorem hRL_v170 : buildRInf 2 88 200 1 = rIL_v170 := by decide +kernel
private theorem hTS_v170 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem hTR_v170_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem hTR_v170 : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact hTR_v170_0
private theorem hPK_v170_0 : pluckerChunk 56 17 17 7 73 2 9 cML_v170 rIL_v170 88 40 50 0 0 = (93992, 1011487) := by decide +kernel
private theorem hPK_v170_1 : pluckerChunk 56 17 17 7 73 2 9 cML_v170 rIL_v170 88 40 10 93992 1011487 = (118050, 1818643) := by decide +kernel
private theorem hPK_v170_2 : pluckerChunk 56 17 17 7 73 2 9 cML_v170 rIL_v170 88 10 0 118050 1818643 = (118050, 1818643) := by decide +kernel
private theorem hPK_v170 : pluckerUGFast 56 17 17 7 73 2 = (118050, 1818643) := by
  apply pluckerUGFast_of_chunk hMF_v170 hsB_v170 hML_v170 hRL_v170
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v170_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v170_1]
  exact hPK_v170_2

theorem entry170_2601 : proved 2601 2750 sheet170 := by
  change skewCheck 2601 2750 229 0 ⟨41, 56, 17, 17, 7, 2, 71⟩ = true
  exact skewCheck_of_vals hTS_v170 hTR_v170 hPK_z170 hPK_v170 (by decide +kernel)

def sheet198 : Device := ⟨⟨35, 48, 14, 14, 5, 0, 64⟩, 319, 0⟩

private def cML_z198 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z198 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z198 : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem hsB_z198 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z198 : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_z198 := by decide +kernel
private theorem hRL_z198 : buildRInf 0 60 200 1 = rIL_z198 := by decide +kernel
private theorem hPK_z198_0 : pluckerChunk 48 14 14 5 62 0 7 cML_z198 rIL_z198 60 40 36 0 0 = (59405, 519372) := by decide +kernel
private theorem hPK_z198_1 : pluckerChunk 48 14 14 5 62 0 7 cML_z198 rIL_z198 60 36 0 59405 519372 = (68845, 809997) := by decide +kernel
private theorem hPK_z198 : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk hMF_z198 hsB_z198 hML_z198 hRL_z198
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z198_0]
  exact hPK_z198_1
private def cML_v198 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v198 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_v198 : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem hsB_v198 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v198 : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_v198 := by decide +kernel
private theorem hRL_v198 : buildRInf 0 60 200 1 = rIL_v198 := by decide +kernel
private theorem hTS_v198 : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := by decide +kernel
private theorem hTR_v198_0 : triRankChunk 35 14 14 5 49 0 0 = 26280 := by decide +kernel
private theorem hTR_v198 : triRankFastB 35 48 14 14 5 = 26280 := by
  apply triRankFastB_of_chunk
  exact hTR_v198_0
private theorem hPK_v198_0 : pluckerChunk 48 14 14 5 62 0 7 cML_v198 rIL_v198 60 40 36 0 0 = (59405, 519372) := by decide +kernel
private theorem hPK_v198_1 : pluckerChunk 48 14 14 5 62 0 7 cML_v198 rIL_v198 60 36 0 59405 519372 = (68845, 809997) := by decide +kernel
private theorem hPK_v198 : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk hMF_v198 hsB_v198 hML_v198 hRL_v198
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v198_0]
  exact hPK_v198_1

theorem entry198_2601 : proved 2601 2750 sheet198 := by
  change skewCheck 2601 2750 319 0 ⟨35, 48, 14, 14, 5, 0, 64⟩ = true
  exact skewCheck_of_vals hTS_v198 hTR_v198 hPK_z198 hPK_v198 (by decide +kernel)

def sheet226 : Device := ⟨⟨29, 40, 11, 11, 4, 0, 117⟩, 229, 0⟩

private def cML_z226 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z226 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z226 : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem hsB_z226 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z226 : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_z226 := by decide +kernel
private theorem hRL_z226 : buildRInf 0 40 200 1 = rIL_z226 := by decide +kernel
private theorem hPK_z226_0 : pluckerChunk 40 11 11 4 51 0 6 cML_z226 rIL_z226 40 40 22 0 0 = (30837, 283621) := by decide +kernel
private theorem hPK_z226_1 : pluckerChunk 40 11 11 4 51 0 6 cML_z226 rIL_z226 40 22 0 30837 283621 = (32126, 323562) := by decide +kernel
private theorem hPK_z226 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk hMF_z226 hsB_z226 hML_z226 hRL_z226
  rw [show 11 + 51 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z226_0]
  exact hPK_z226_1
private def cML_v226 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v226 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_v226 : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem hsB_v226 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v226 : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_v226 := by decide +kernel
private theorem hRL_v226 : buildRInf 0 40 200 1 = rIL_v226 := by decide +kernel
private theorem hTS_v226 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := by decide +kernel
private theorem hTR_v226_0 : triRankChunk 29 11 11 4 41 0 0 = 12350 := by decide +kernel
private theorem hTR_v226 : triRankFastB 29 40 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact hTR_v226_0
private theorem hPK_v226_0 : pluckerChunk 40 11 11 4 51 0 6 cML_v226 rIL_v226 40 40 22 0 0 = (30837, 283621) := by decide +kernel
private theorem hPK_v226_1 : pluckerChunk 40 11 11 4 51 0 6 cML_v226 rIL_v226 40 22 0 30837 283621 = (32126, 323562) := by decide +kernel
private theorem hPK_v226 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk hMF_v226 hsB_v226 hML_v226 hRL_v226
  rw [show 11 + 51 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v226_0]
  exact hPK_v226_1

theorem entry226_2901 : proved 2901 3200 sheet226 := by
  change skewCheck 2901 3200 229 0 ⟨29, 40, 11, 11, 4, 0, 117⟩ = true
  exact skewCheck_of_vals hTS_v226 hTR_v226 hPK_z226 hPK_v226 (by decide +kernel)


end Koala7039.Projection.Cases
