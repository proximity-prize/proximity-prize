import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device1 : Device := ⟨⟨121,166,47,47,16,31,385⟩, 25000000, 16⟩
private theorem w17ProjectionD11Device1_count : triStatsFast 166 47 47 16 = (78064, 7366848, 2282488) := by decide +kernel
private theorem w17ProjectionD11Device1_rank_0 : triRankChunk 121 47 47 16 70 97 0 = 296319 := by decide +kernel
private theorem w17ProjectionD11Device1_rank_1 : triRankChunk 121 47 47 16 70 27 296319 = 2430489 := by decide +kernel
private theorem w17ProjectionD11Device1_rank_2 : triRankChunk 121 47 47 16 27 0 2430489 = 2779975 := by decide +kernel
private theorem w17ProjectionD11Device1_rank : triRankFastB 121 166 47 47 16 = 2779975 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device1_rank_0]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device1_rank_1]
  exact w17ProjectionD11Device1_rank_2
private def cML_w17ProjectionD11Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 391, 408, 424, 439, 453, 466, 478, 489, 499, 508, 516, 523, 529, 534, 538, 541, 543]
private def rIL_w17ProjectionD11Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem cMF_w17ProjectionD11Device1_right : cFastB 47 47 16 213 47 47 = 544 := by decide +kernel
private theorem root_w17ProjectionD11Device1_right : Nat.sqrt 544 = 23 := by decide +kernel
private theorem cm_w17ProjectionD11Device1_right : buildCMid 47 47 16 213 (nmin (166 + 1) 47) 0 = cML_w17ProjectionD11Device1_right := by decide +kernel
private theorem rl_w17ProjectionD11Device1_right : buildRInf 31 544 200 1 = rIL_w17ProjectionD11Device1_right := by decide +kernel
private theorem w17ProjectionD11Device1_right_0 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 234 0 0 = (214172, 7246812) := by decide +kernel
private theorem w17ProjectionD11Device1_right_1 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 208 214172 7246812 = (1336831, 49225697) := by decide +kernel
private theorem w17ProjectionD11Device1_right_2 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 182 1336831 49225697 = (2580723, 118021463) := by decide +kernel
private theorem w17ProjectionD11Device1_right_3 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 156 2580723 118021463 = (3456871, 189167005) := by decide +kernel
private theorem w17ProjectionD11Device1_right_4 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 130 3456871 189167005 = (3965275, 243539635) := by decide +kernel
private theorem w17ProjectionD11Device1_right_5 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 104 3965275 243539635 = (4118090, 263652097) := by decide +kernel
private theorem w17ProjectionD11Device1_right_6 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 78 4118090 263652097 = (4119386, 263855273) := by decide +kernel
private theorem w17ProjectionD11Device1_right_7 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 52 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem w17ProjectionD11Device1_right_8 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 26 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem w17ProjectionD11Device1_right_9 : pluckerChunk 166 47 47 16 213 31 23 cML_w17ProjectionD11Device1_right rIL_w17ProjectionD11Device1_right 544 26 0 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem w17ProjectionD11Device1_right : pluckerUGFast 166 47 47 16 213 31 = (4119386, 263855273) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device1_right root_w17ProjectionD11Device1_right cm_w17ProjectionD11Device1_right rl_w17ProjectionD11Device1_right
  rw [show 47 + 213 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_0]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_1]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_2]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_3]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_4]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_5]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_6]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_7]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_right_8]
  exact w17ProjectionD11Device1_right_9
private def cML_w17ProjectionD11Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 391, 408, 424, 439, 453, 466, 478, 489, 499, 508, 516, 523, 529, 534, 538, 541, 543]
private def rIL_w17ProjectionD11Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem cMF_w17ProjectionD11Device1_left : cFastB 47 47 16 213 47 47 = 544 := by decide +kernel
private theorem root_w17ProjectionD11Device1_left : Nat.sqrt 544 = 23 := by decide +kernel
private theorem cm_w17ProjectionD11Device1_left : buildCMid 47 47 16 213 (nmin (166 + 1) 47) 0 = cML_w17ProjectionD11Device1_left := by decide +kernel
private theorem rl_w17ProjectionD11Device1_left : buildRInf 16 544 200 1 = rIL_w17ProjectionD11Device1_left := by decide +kernel
private theorem w17ProjectionD11Device1_left_0 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 234 0 0 = (240107, 4522167) := by decide +kernel
private theorem w17ProjectionD11Device1_left_1 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 208 240107 4522167 = (1516805, 33035965) := by decide +kernel
private theorem w17ProjectionD11Device1_left_2 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 182 1516805 33035965 = (2978949, 91354781) := by decide +kernel
private theorem w17ProjectionD11Device1_left_3 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 156 2978949 91354781 = (4073471, 163367241) := by decide +kernel
private theorem w17ProjectionD11Device1_left_4 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 130 4073471 163367241 = (4800249, 229962237) := by decide +kernel
private theorem w17ProjectionD11Device1_left_5 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 104 4800249 229962237 = (5159364, 272025655) := by decide +kernel
private theorem w17ProjectionD11Device1_left_6 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 78 5159364 272025655 = (5213550, 279640612) := by decide +kernel
private theorem w17ProjectionD11Device1_left_7 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 52 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem w17ProjectionD11Device1_left_8 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 26 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem w17ProjectionD11Device1_left_9 : pluckerChunk 166 47 47 16 213 16 23 cML_w17ProjectionD11Device1_left rIL_w17ProjectionD11Device1_left 544 26 0 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem w17ProjectionD11Device1_left : pluckerUGFast 166 47 47 16 213 16 = (5213550, 279640612) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device1_left root_w17ProjectionD11Device1_left cm_w17ProjectionD11Device1_left rl_w17ProjectionD11Device1_left
  rw [show 47 + 213 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_0]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_1]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_2]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_3]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_4]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_5]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_6]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_7]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device1_left_8]
  exact w17ProjectionD11Device1_left_9
theorem w17ProjectionD11Device1_ok : proved 2751 2900 w17ProjectionD11Device1 := by
  change skewCheck 2751 2900 25000000 16 ⟨121,166,47,47,16,31,385⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device1_count w17ProjectionD11Device1_rank w17ProjectionD11Device1_left w17ProjectionD11Device1_right (by decide +kernel)

def w17ProjectionD11Device2 : Device := ⟨⟨113,155,44,44,18,26,319⟩, 25000000, 18⟩
private theorem w17ProjectionD11Device2_count : triStatsFast 155 44 44 18 = (68742, 6060411, 1931730) := by decide +kernel
private theorem w17ProjectionD11Device2_rank_0 : triRankChunk 113 44 44 18 70 86 0 = 305291 := by decide +kernel
private theorem w17ProjectionD11Device2_rank_1 : triRankChunk 113 44 44 18 70 16 305291 = 2200619 := by decide +kernel
private theorem w17ProjectionD11Device2_rank_2 : triRankChunk 113 44 44 18 16 0 2200619 = 2283647 := by decide +kernel
private theorem w17ProjectionD11Device2_rank : triRankFastB 113 155 44 44 18 = 2283647 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 70 + 86 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device2_rank_0]
  rw [show 86 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device2_rank_1]
  exact w17ProjectionD11Device2_rank_2
private def cML_w17ProjectionD11Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w17ProjectionD11Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem cMF_w17ProjectionD11Device2_right : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem root_w17ProjectionD11Device2_right : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w17ProjectionD11Device2_right : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_w17ProjectionD11Device2_right := by decide +kernel
private theorem rl_w17ProjectionD11Device2_right : buildRInf 26 513 200 1 = rIL_w17ProjectionD11Device2_right := by decide +kernel
private theorem w17ProjectionD11Device2_right_0 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 217 0 0 = (203798, 5877038) := by decide +kernel
private theorem w17ProjectionD11Device2_right_1 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 191 203798 5877038 = (1259994, 40484597) := by decide +kernel
private theorem w17ProjectionD11Device2_right_2 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 165 1259994 40484597 = (2346079, 97182134) := by decide +kernel
private theorem w17ProjectionD11Device2_right_3 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 139 2346079 97182134 = (3085376, 154870011) := by decide +kernel
private theorem w17ProjectionD11Device2_right_4 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 113 3085376 154870011 = (3477885, 195515126) := by decide +kernel
private theorem w17ProjectionD11Device2_right_5 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 87 3477885 195515126 = (3556821, 205531742) := by decide +kernel
private theorem w17ProjectionD11Device2_right_6 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 61 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w17ProjectionD11Device2_right_7 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 35 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w17ProjectionD11Device2_right_8 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 26 9 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w17ProjectionD11Device2_right_9 : pluckerChunk 155 44 44 18 199 26 22 cML_w17ProjectionD11Device2_right rIL_w17ProjectionD11Device2_right 513 9 0 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w17ProjectionD11Device2_right : pluckerUGFast 155 44 44 18 199 26 = (3556821, 205531742) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device2_right root_w17ProjectionD11Device2_right cm_w17ProjectionD11Device2_right rl_w17ProjectionD11Device2_right
  rw [show 44 + 199 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_right_8]
  exact w17ProjectionD11Device2_right_9
private def cML_w17ProjectionD11Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w17ProjectionD11Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w17ProjectionD11Device2_left : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem root_w17ProjectionD11Device2_left : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w17ProjectionD11Device2_left : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_w17ProjectionD11Device2_left := by decide +kernel
private theorem rl_w17ProjectionD11Device2_left : buildRInf 18 513 200 1 = rIL_w17ProjectionD11Device2_left := by decide +kernel
private theorem w17ProjectionD11Device2_left_0 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 217 0 0 = (217630, 4534550) := by decide +kernel
private theorem w17ProjectionD11Device2_left_1 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 191 217630 4534550 = (1355793, 32663391) := by decide +kernel
private theorem w17ProjectionD11Device2_left_2 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 165 1355793 32663391 = (2550818, 85311714) := by decide +kernel
private theorem w17ProjectionD11Device2_left_3 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 139 2550818 85311714 = (3399055, 144615257) := by decide +kernel
private theorem w17ProjectionD11Device2_left_4 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 113 3399055 144615257 = (3900504, 192541044) := by decide +kernel
private theorem w17ProjectionD11Device2_left_5 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 87 3900504 192541044 = (4063310, 212081752) := by decide +kernel
private theorem w17ProjectionD11Device2_left_6 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 61 4063310 212081752 = (4065990, 212467105) := by decide +kernel
private theorem w17ProjectionD11Device2_left_7 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 35 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w17ProjectionD11Device2_left_8 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 26 9 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w17ProjectionD11Device2_left_9 : pluckerChunk 155 44 44 18 199 18 22 cML_w17ProjectionD11Device2_left rIL_w17ProjectionD11Device2_left 513 9 0 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w17ProjectionD11Device2_left : pluckerUGFast 155 44 44 18 199 18 = (4065990, 212467105) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device2_left root_w17ProjectionD11Device2_left cm_w17ProjectionD11Device2_left rl_w17ProjectionD11Device2_left
  rw [show 44 + 199 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device2_left_8]
  exact w17ProjectionD11Device2_left_9
theorem w17ProjectionD11Device2_ok : proved 2751 2900 w17ProjectionD11Device2 := by
  change skewCheck 2751 2900 25000000 18 ⟨113,155,44,44,18,26,319⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device2_count w17ProjectionD11Device2_rank w17ProjectionD11Device2_left w17ProjectionD11Device2_right (by decide +kernel)

def w17ProjectionD11Device3 : Device := ⟨⟨107,147,41,41,17,24,353⟩, 25000000, 17⟩
private theorem w17ProjectionD11Device3_count : triStatsFast 147 41 41 17 = (57375, 4787400, 1504815) := by decide +kernel
private theorem w17ProjectionD11Device3_rank_0 : triRankChunk 107 41 41 17 70 78 0 = 281834 := by decide +kernel
private theorem w17ProjectionD11Device3_rank_1 : triRankChunk 107 41 41 17 70 8 281834 = 1795044 := by decide +kernel
private theorem w17ProjectionD11Device3_rank_2 : triRankChunk 107 41 41 17 8 0 1795044 = 1807254 := by decide +kernel
private theorem w17ProjectionD11Device3_rank : triRankFastB 107 147 41 41 17 = 1807254 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 70 + 78 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device3_rank_0]
  rw [show 78 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device3_rank_1]
  exact w17ProjectionD11Device3_rank_2
private def cML_w17ProjectionD11Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_w17ProjectionD11Device3_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_w17ProjectionD11Device3_right : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_w17ProjectionD11Device3_right : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_w17ProjectionD11Device3_right : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_w17ProjectionD11Device3_right := by decide +kernel
private theorem rl_w17ProjectionD11Device3_right : buildRInf 24 450 200 1 = rIL_w17ProjectionD11Device3_right := by decide +kernel
private theorem w17ProjectionD11Device3_right_0 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 203 0 0 = (193424, 5191276) := by decide +kernel
private theorem w17ProjectionD11Device3_right_1 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 177 193424 5191276 = (1128244, 34813750) := by decide +kernel
private theorem w17ProjectionD11Device3_right_2 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 151 1128244 34813750 = (1997866, 80660551) := by decide +kernel
private theorem w17ProjectionD11Device3_right_3 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 125 1997866 80660551 = (2563288, 125032996) := by decide +kernel
private theorem w17ProjectionD11Device3_right_4 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 99 2563288 125032996 = (2824660, 152128282) := by decide +kernel
private theorem w17ProjectionD11Device3_right_5 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 73 2824660 152128282 = (2851570, 155519559) := by decide +kernel
private theorem w17ProjectionD11Device3_right_6 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 47 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w17ProjectionD11Device3_right_7 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 26 21 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w17ProjectionD11Device3_right_8 : pluckerChunk 147 41 41 17 188 24 21 cML_w17ProjectionD11Device3_right rIL_w17ProjectionD11Device3_right 450 21 0 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w17ProjectionD11Device3_right : pluckerUGFast 147 41 41 17 188 24 = (2851570, 155519559) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device3_right root_w17ProjectionD11Device3_right cm_w17ProjectionD11Device3_right rl_w17ProjectionD11Device3_right
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_right_7]
  exact w17ProjectionD11Device3_right_8
private def cML_w17ProjectionD11Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_w17ProjectionD11Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_w17ProjectionD11Device3_left : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_w17ProjectionD11Device3_left : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_w17ProjectionD11Device3_left : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_w17ProjectionD11Device3_left := by decide +kernel
private theorem rl_w17ProjectionD11Device3_left : buildRInf 17 450 200 1 = rIL_w17ProjectionD11Device3_left := by decide +kernel
private theorem w17ProjectionD11Device3_left_0 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 203 0 0 = (205527, 4077114) := by decide +kernel
private theorem w17ProjectionD11Device3_left_1 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 177 205527 4077114 = (1208062, 28769327) := by decide +kernel
private theorem w17ProjectionD11Device3_left_2 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 151 1208062 28769327 = (2161274, 72239286) := by decide +kernel
private theorem w17ProjectionD11Device3_left_3 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 125 2161274 72239286 = (2810286, 118581569) := by decide +kernel
private theorem w17ProjectionD11Device3_left_4 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 99 2810286 118581569 = (3155098, 151977755) := by decide +kernel
private theorem w17ProjectionD11Device3_left_5 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 73 3155098 151977755 = (3224061, 160246063) := by decide +kernel
private theorem w17ProjectionD11Device3_left_6 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 47 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w17ProjectionD11Device3_left_7 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 26 21 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w17ProjectionD11Device3_left_8 : pluckerChunk 147 41 41 17 188 17 21 cML_w17ProjectionD11Device3_left rIL_w17ProjectionD11Device3_left 450 21 0 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w17ProjectionD11Device3_left : pluckerUGFast 147 41 41 17 188 17 = (3224061, 160246063) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device3_left root_w17ProjectionD11Device3_left cm_w17ProjectionD11Device3_left rl_w17ProjectionD11Device3_left
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device3_left_7]
  exact w17ProjectionD11Device3_left_8
theorem w17ProjectionD11Device3_ok : proved 2751 2900 w17ProjectionD11Device3 := by
  change skewCheck 2751 2900 25000000 17 ⟨107,147,41,41,17,24,353⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device3_count w17ProjectionD11Device3_rank w17ProjectionD11Device3_left w17ProjectionD11Device3_right (by decide +kernel)

def w17ProjectionD11Device4 : Device := ⟨⟨115,157,47,47,17,16,151⟩, 8500000, 17⟩
private theorem w17ProjectionD11Device4_count : triStatsFast 157 47 47 17 = (75051, 6743523, 2211642) := by decide +kernel
private theorem w17ProjectionD11Device4_rank_0 : triRankChunk 115 47 47 17 70 88 0 = 348615 := by decide +kernel
private theorem w17ProjectionD11Device4_rank_1 : triRankChunk 115 47 47 17 70 18 348615 = 2415267 := by decide +kernel
private theorem w17ProjectionD11Device4_rank_2 : triRankChunk 115 47 47 17 18 0 2415267 = 2531832 := by decide +kernel
private theorem w17ProjectionD11Device4_rank : triRankFastB 115 157 47 47 17 = 2531832 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device4_rank_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device4_rank_1]
  exact w17ProjectionD11Device4_rank_2
private def cML_w17ProjectionD11Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_w17ProjectionD11Device4_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem cMF_w17ProjectionD11Device4_right : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_w17ProjectionD11Device4_right : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_w17ProjectionD11Device4_right : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_w17ProjectionD11Device4_right := by decide +kernel
private theorem rl_w17ProjectionD11Device4_right : buildRInf 16 558 200 1 = rIL_w17ProjectionD11Device4_right := by decide +kernel
private theorem w17ProjectionD11Device4_right_0 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 225 0 0 = (224546, 4229406) := by decide +kernel
private theorem w17ProjectionD11Device4_right_1 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 199 224546 4229406 = (1428832, 30966122) := by decide +kernel
private theorem w17ProjectionD11Device4_right_2 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 173 1428832 30966122 = (2801819, 85313053) := by decide +kernel
private theorem w17ProjectionD11Device4_right_3 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 147 2801819 85313053 = (3797749, 150508326) := by decide +kernel
private theorem w17ProjectionD11Device4_right_4 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 121 3797749 150508326 = (4416471, 206950075) := by decide +kernel
private theorem w17ProjectionD11Device4_right_5 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 95 4416471 206950075 = (4661149, 235402645) := by decide +kernel
private theorem w17ProjectionD11Device4_right_6 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 69 4661149 235402645 = (4674995, 237333674) := by decide +kernel
private theorem w17ProjectionD11Device4_right_7 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 43 4674995 237333674 = (4674995, 237333674) := by decide +kernel
private theorem w17ProjectionD11Device4_right_8 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 26 17 4674995 237333674 = (4674995, 237333674) := by decide +kernel
private theorem w17ProjectionD11Device4_right_9 : pluckerChunk 157 47 47 17 204 16 23 cML_w17ProjectionD11Device4_right rIL_w17ProjectionD11Device4_right 558 17 0 4674995 237333674 = (4674995, 237333674) := by decide +kernel
private theorem w17ProjectionD11Device4_right : pluckerUGFast 157 47 47 17 204 16 = (4674995, 237333674) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device4_right root_w17ProjectionD11Device4_right cm_w17ProjectionD11Device4_right rl_w17ProjectionD11Device4_right
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_right_8]
  exact w17ProjectionD11Device4_right_9
private def cML_w17ProjectionD11Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_w17ProjectionD11Device4_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w17ProjectionD11Device4_left : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_w17ProjectionD11Device4_left : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_w17ProjectionD11Device4_left : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_w17ProjectionD11Device4_left := by decide +kernel
private theorem rl_w17ProjectionD11Device4_left : buildRInf 17 558 200 1 = rIL_w17ProjectionD11Device4_left := by decide +kernel
private theorem w17ProjectionD11Device4_left_0 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 225 0 0 = (222817, 4419694) := by decide +kernel
private theorem w17ProjectionD11Device4_left_1 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 199 222817 4419694 = (1416603, 32129302) := by decide +kernel
private theorem w17ProjectionD11Device4_left_2 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 173 1416603 32129302 = (2773321, 87358163) := by decide +kernel
private theorem w17ProjectionD11Device4_left_3 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 147 2773321 87358163 = (3752897, 152592332) := by decide +kernel
private theorem w17ProjectionD11Device4_left_4 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 121 3752897 152592332 = (4355265, 208222569) := by decide +kernel
private theorem w17ProjectionD11Device4_left_5 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 95 4355265 208222569 = (4584521, 235129091) := by decide +kernel
private theorem w17ProjectionD11Device4_left_6 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 69 4584521 235129091 = (4595042, 236609472) := by decide +kernel
private theorem w17ProjectionD11Device4_left_7 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 43 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem w17ProjectionD11Device4_left_8 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 26 17 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem w17ProjectionD11Device4_left_9 : pluckerChunk 157 47 47 17 204 17 23 cML_w17ProjectionD11Device4_left rIL_w17ProjectionD11Device4_left 558 17 0 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem w17ProjectionD11Device4_left : pluckerUGFast 157 47 47 17 204 17 = (4595042, 236609472) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device4_left root_w17ProjectionD11Device4_left cm_w17ProjectionD11Device4_left rl_w17ProjectionD11Device4_left
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device4_left_8]
  exact w17ProjectionD11Device4_left_9
theorem w17ProjectionD11Device4_ok : proved 2751 2900 w17ProjectionD11Device4 := by
  change skewCheck 2751 2900 8500000 17 ⟨115,157,47,47,17,16,151⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device4_count w17ProjectionD11Device4_rank w17ProjectionD11Device4_left w17ProjectionD11Device4_right (by decide +kernel)

def w17ProjectionD11Device5 : Device := ⟨⟨106,145,43,43,16,13,139⟩, 8500000, 16⟩
private theorem w17ProjectionD11Device5_count : triStatsFast 145 43 43 16 = (59262, 4912320, 1604154) := by decide +kernel
private theorem w17ProjectionD11Device5_rank_0 : triRankChunk 106 43 43 16 70 76 0 = 321613 := by decide +kernel
private theorem w17ProjectionD11Device5_rank_1 : triRankChunk 106 43 43 16 70 6 321613 = 1835874 := by decide +kernel
private theorem w17ProjectionD11Device5_rank_2 : triRankChunk 106 43 43 16 6 0 1835874 = 1841600 := by decide +kernel
private theorem w17ProjectionD11Device5_rank : triRankFastB 106 145 43 43 16 = 1841600 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device5_rank_0]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device5_rank_1]
  exact w17ProjectionD11Device5_rank_2
private def cML_w17ProjectionD11Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w17ProjectionD11Device5_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem cMF_w17ProjectionD11Device5_right : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w17ProjectionD11Device5_right : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w17ProjectionD11Device5_right : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w17ProjectionD11Device5_right := by decide +kernel
private theorem rl_w17ProjectionD11Device5_right : buildRInf 13 476 200 1 = rIL_w17ProjectionD11Device5_right := by decide +kernel
private theorem w17ProjectionD11Device5_right_0 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 205 0 0 = (208985, 3309690) := by decide +kernel
private theorem w17ProjectionD11Device5_right_1 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 179 208985 3309690 = (1254273, 24258033) := by decide +kernel
private theorem w17ProjectionD11Device5_right_2 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 153 1254273 24258033 = (2300374, 65655361) := by decide +kernel
private theorem w17ProjectionD11Device5_right_3 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 127 2300374 65655361 = (3024734, 113021771) := by decide +kernel
private theorem w17ProjectionD11Device5_right_4 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 101 3024734 113021771 = (3427318, 149627612) := by decide +kernel
private theorem w17ProjectionD11Device5_right_5 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 75 3427318 149627612 = (3528367, 161215796) := by decide +kernel
private theorem w17ProjectionD11Device5_right_6 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 49 3528367 161215796 = (3528594, 161247493) := by decide +kernel
private theorem w17ProjectionD11Device5_right_7 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 26 23 3528594 161247493 = (3528594, 161247493) := by decide +kernel
private theorem w17ProjectionD11Device5_right_8 : pluckerChunk 145 43 43 16 188 13 21 cML_w17ProjectionD11Device5_right rIL_w17ProjectionD11Device5_right 476 23 0 3528594 161247493 = (3528594, 161247493) := by decide +kernel
private theorem w17ProjectionD11Device5_right : pluckerUGFast 145 43 43 16 188 13 = (3528594, 161247493) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device5_right root_w17ProjectionD11Device5_right cm_w17ProjectionD11Device5_right rl_w17ProjectionD11Device5_right
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_right_7]
  exact w17ProjectionD11Device5_right_8
private def cML_w17ProjectionD11Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w17ProjectionD11Device5_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem cMF_w17ProjectionD11Device5_left : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w17ProjectionD11Device5_left : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w17ProjectionD11Device5_left : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w17ProjectionD11Device5_left := by decide +kernel
private theorem rl_w17ProjectionD11Device5_left : buildRInf 16 476 200 1 = rIL_w17ProjectionD11Device5_left := by decide +kernel
private theorem w17ProjectionD11Device5_left_0 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 205 0 0 = (203798, 3839058) := by decide +kernel
private theorem w17ProjectionD11Device5_left_1 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 179 203798 3839058 = (1218751, 27318284) := by decide +kernel
private theorem w17ProjectionD11Device5_left_2 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 153 1218751 27318284 = (2222065, 70506598) := by decide +kernel
private theorem w17ProjectionD11Device5_left_3 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 127 2222065 70506598 = (2903603, 117439952) := by decide +kernel
private theorem w17ProjectionD11Device5_left_4 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 101 2903603 117439952 = (3263365, 151385936) := by decide +kernel
private theorem w17ProjectionD11Device5_left_5 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 75 3263365 151385936 = (3334071, 159702663) := by decide +kernel
private theorem w17ProjectionD11Device5_left_6 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 49 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w17ProjectionD11Device5_left_7 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 26 23 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w17ProjectionD11Device5_left_8 : pluckerChunk 145 43 43 16 188 16 21 cML_w17ProjectionD11Device5_left rIL_w17ProjectionD11Device5_left 476 23 0 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w17ProjectionD11Device5_left : pluckerUGFast 145 43 43 16 188 16 = (3334071, 159702663) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device5_left root_w17ProjectionD11Device5_left cm_w17ProjectionD11Device5_left rl_w17ProjectionD11Device5_left
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device5_left_7]
  exact w17ProjectionD11Device5_left_8
theorem w17ProjectionD11Device5_ok : proved 2751 2900 w17ProjectionD11Device5 := by
  change skewCheck 2751 2900 8500000 16 ⟨106,145,43,43,16,13,139⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device5_count w17ProjectionD11Device5_rank w17ProjectionD11Device5_left w17ProjectionD11Device5_right (by decide +kernel)

def w17ProjectionD11Device6 : Device := ⟨⟨95,130,38,38,13,11,143⟩, 8500000, 13⟩
private theorem w17ProjectionD11Device6_count : triStatsFast 130 38 38 13 = (40768, 3024021, 962234) := by decide +kernel
private theorem w17ProjectionD11Device6_rank_0 : triRankChunk 95 38 38 13 70 61 0 = 277991 := by decide +kernel
private theorem w17ProjectionD11Device6_rank_1 : triRankChunk 95 38 38 13 61 0 277991 = 1139680 := by decide +kernel
private theorem w17ProjectionD11Device6_rank : triRankFastB 95 130 38 38 13 = 1139680 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device6_rank_0]
  exact w17ProjectionD11Device6_rank_1
private def cML_w17ProjectionD11Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_w17ProjectionD11Device6_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354]
private theorem cMF_w17ProjectionD11Device6_right : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_w17ProjectionD11Device6_right : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_w17ProjectionD11Device6_right : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_w17ProjectionD11Device6_right := by decide +kernel
private theorem rl_w17ProjectionD11Device6_right : buildRInf 11 364 200 1 = rIL_w17ProjectionD11Device6_right := by decide +kernel
private theorem w17ProjectionD11Device6_right_0 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 26 180 0 0 = (186508, 2581228) := by decide +kernel
private theorem w17ProjectionD11Device6_right_1 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 26 154 186508 2581228 = (966469, 18096415) := by decide +kernel
private theorem w17ProjectionD11Device6_right_2 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 26 128 966469 18096415 = (1623229, 45723599) := by decide +kernel
private theorem w17ProjectionD11Device6_right_3 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 26 102 1623229 45723599 = (2033925, 73545471) := by decide +kernel
private theorem w17ProjectionD11Device6_right_4 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 26 76 2033925 73545471 = (2199472, 88856873) := by decide +kernel
private theorem w17ProjectionD11Device6_right_5 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 26 50 2199472 88856873 = (2208334, 89872251) := by decide +kernel
private theorem w17ProjectionD11Device6_right_6 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 26 24 2208334 89872251 = (2208334, 89872251) := by decide +kernel
private theorem w17ProjectionD11Device6_right_7 : pluckerChunk 130 38 38 13 168 11 19 cML_w17ProjectionD11Device6_right rIL_w17ProjectionD11Device6_right 364 24 0 2208334 89872251 = (2208334, 89872251) := by decide +kernel
private theorem w17ProjectionD11Device6_right : pluckerUGFast 130 38 38 13 168 11 = (2208334, 89872251) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device6_right root_w17ProjectionD11Device6_right cm_w17ProjectionD11Device6_right rl_w17ProjectionD11Device6_right
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_right_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_right_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_right_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_right_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_right_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_right_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_right_6]
  exact w17ProjectionD11Device6_right_7
private def cML_w17ProjectionD11Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_w17ProjectionD11Device6_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem cMF_w17ProjectionD11Device6_left : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_w17ProjectionD11Device6_left : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_w17ProjectionD11Device6_left : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_w17ProjectionD11Device6_left := by decide +kernel
private theorem rl_w17ProjectionD11Device6_left : buildRInf 13 364 200 1 = rIL_w17ProjectionD11Device6_left := by decide +kernel
private theorem w17ProjectionD11Device6_left_0 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 26 180 0 0 = (183050, 2899560) := by decide +kernel
private theorem w17ProjectionD11Device6_left_1 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 26 154 183050 2899560 = (945047, 19683123) := by decide +kernel
private theorem w17ProjectionD11Device6_left_2 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 26 128 945047 19683123 = (1579473, 47871985) := by decide +kernel
private theorem w17ProjectionD11Device6_left_3 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 26 102 1579473 47871985 = (1967835, 75094167) := by decide +kernel
private theorem w17ProjectionD11Device6_left_4 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 26 76 1967835 75094167 = (2111918, 88734056) := by decide +kernel
private theorem w17ProjectionD11Device6_left_5 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 26 50 2111918 88734056 = (2116503, 89271115) := by decide +kernel
private theorem w17ProjectionD11Device6_left_6 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 26 24 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem w17ProjectionD11Device6_left_7 : pluckerChunk 130 38 38 13 168 13 19 cML_w17ProjectionD11Device6_left rIL_w17ProjectionD11Device6_left 364 24 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem w17ProjectionD11Device6_left : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device6_left root_w17ProjectionD11Device6_left cm_w17ProjectionD11Device6_left rl_w17ProjectionD11Device6_left
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_left_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_left_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_left_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_left_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_left_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_left_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device6_left_6]
  exact w17ProjectionD11Device6_left_7
theorem w17ProjectionD11Device6_ok : proved 2751 2900 w17ProjectionD11Device6 := by
  change skewCheck 2751 2900 8500000 13 ⟨95,130,38,38,13,11,143⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device6_count w17ProjectionD11Device6_rank w17ProjectionD11Device6_left w17ProjectionD11Device6_right (by decide +kernel)

def w17ProjectionD11Device7 : Device := ⟨⟨81,111,32,32,11,7,127⟩, 8500000, 11⟩
private theorem w17ProjectionD11Device7_count : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel
private theorem w17ProjectionD11Device7_rank_0 : triRankChunk 81 32 32 11 70 42 0 = 238039 := by decide +kernel
private theorem w17ProjectionD11Device7_rank_1 : triRankChunk 81 32 32 11 42 0 238039 = 605285 := by decide +kernel
private theorem w17ProjectionD11Device7_rank : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device7_rank_0]
  exact w17ProjectionD11Device7_rank_1
private def cML_w17ProjectionD11Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w17ProjectionD11Device7_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_w17ProjectionD11Device7_right : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w17ProjectionD11Device7_right : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device7_right : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD11Device7_right := by decide +kernel
private theorem rl_w17ProjectionD11Device7_right : buildRInf 7 264 200 1 = rIL_w17ProjectionD11Device7_right := by decide +kernel
private theorem w17ProjectionD11Device7_right_0 : pluckerChunk 111 32 32 11 143 7 16 cML_w17ProjectionD11Device7_right rIL_w17ProjectionD11Device7_right 264 26 149 0 0 = (160285, 1579550) := by decide +kernel
private theorem w17ProjectionD11Device7_right_1 : pluckerChunk 111 32 32 11 143 7 16 cML_w17ProjectionD11Device7_right rIL_w17ProjectionD11Device7_right 264 26 123 160285 1579550 = (674191, 10962675) := by decide +kernel
private theorem w17ProjectionD11Device7_right_2 : pluckerChunk 111 32 32 11 143 7 16 cML_w17ProjectionD11Device7_right rIL_w17ProjectionD11Device7_right 264 26 97 674191 10962675 = (1036813, 26304313) := by decide +kernel
private theorem w17ProjectionD11Device7_right_3 : pluckerChunk 111 32 32 11 143 7 16 cML_w17ProjectionD11Device7_right rIL_w17ProjectionD11Device7_right 264 26 71 1036813 26304313 = (1220971, 38729686) := by decide +kernel
private theorem w17ProjectionD11Device7_right_4 : pluckerChunk 111 32 32 11 143 7 16 cML_w17ProjectionD11Device7_right rIL_w17ProjectionD11Device7_right 264 26 45 1220971 38729686 = (1250226, 41342083) := by decide +kernel
private theorem w17ProjectionD11Device7_right_5 : pluckerChunk 111 32 32 11 143 7 16 cML_w17ProjectionD11Device7_right rIL_w17ProjectionD11Device7_right 264 26 19 1250226 41342083 = (1250226, 41342083) := by decide +kernel
private theorem w17ProjectionD11Device7_right_6 : pluckerChunk 111 32 32 11 143 7 16 cML_w17ProjectionD11Device7_right rIL_w17ProjectionD11Device7_right 264 19 0 1250226 41342083 = (1250226, 41342083) := by decide +kernel
private theorem w17ProjectionD11Device7_right : pluckerUGFast 111 32 32 11 143 7 = (1250226, 41342083) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device7_right root_w17ProjectionD11Device7_right cm_w17ProjectionD11Device7_right rl_w17ProjectionD11Device7_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_right_5]
  exact w17ProjectionD11Device7_right_6
private def cML_w17ProjectionD11Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w17ProjectionD11Device7_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w17ProjectionD11Device7_left : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w17ProjectionD11Device7_left : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device7_left : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD11Device7_left := by decide +kernel
private theorem rl_w17ProjectionD11Device7_left : buildRInf 11 264 200 1 = rIL_w17ProjectionD11Device7_left := by decide +kernel
private theorem w17ProjectionD11Device7_left_0 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device7_left rIL_w17ProjectionD11Device7_left 264 26 149 0 0 = (153381, 2125246) := by decide +kernel
private theorem w17ProjectionD11Device7_left_1 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device7_left rIL_w17ProjectionD11Device7_left 264 26 123 153381 2125246 = (636729, 13153888) := by decide +kernel
private theorem w17ProjectionD11Device7_left_2 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device7_left rIL_w17ProjectionD11Device7_left 264 26 97 636729 13153888 = (964771, 28683402) := by decide +kernel
private theorem w17ProjectionD11Device7_left_3 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device7_left rIL_w17ProjectionD11Device7_left 264 26 71 964771 28683402 = (1114365, 39499632) := by decide +kernel
private theorem w17ProjectionD11Device7_left_4 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device7_left rIL_w17ProjectionD11Device7_left 264 26 45 1114365 39499632 = (1127483, 40729140) := by decide +kernel
private theorem w17ProjectionD11Device7_left_5 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device7_left rIL_w17ProjectionD11Device7_left 264 26 19 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w17ProjectionD11Device7_left_6 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device7_left rIL_w17ProjectionD11Device7_left 264 19 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w17ProjectionD11Device7_left : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device7_left root_w17ProjectionD11Device7_left cm_w17ProjectionD11Device7_left rl_w17ProjectionD11Device7_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device7_left_5]
  exact w17ProjectionD11Device7_left_6
theorem w17ProjectionD11Device7_ok : proved 2751 2900 w17ProjectionD11Device7 := by
  change skewCheck 2751 2900 8500000 11 ⟨81,111,32,32,11,7,127⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device7_count w17ProjectionD11Device7_rank w17ProjectionD11Device7_left w17ProjectionD11Device7_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device8 : Device := ⟨⟨69,94,28,28,10,4,109⟩, 8500000, 10⟩
private theorem w17ProjectionD11Device8_count : triStatsFast 94 28 28 10 = (16929, 909986, 295471) := by decide +kernel
private theorem w17ProjectionD11Device8_rank_0 : triRankChunk 69 28 28 10 70 25 0 = 226161 := by decide +kernel
private theorem w17ProjectionD11Device8_rank_1 : triRankChunk 69 28 28 10 25 0 226161 = 345726 := by decide +kernel
private theorem w17ProjectionD11Device8_rank : triRankFastB 69 94 28 28 10 = 345726 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device8_rank_0]
  exact w17ProjectionD11Device8_rank_1
private def cML_w17ProjectionD11Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w17ProjectionD11Device8_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195]
private theorem cMF_w17ProjectionD11Device8_right : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w17ProjectionD11Device8_right : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w17ProjectionD11Device8_right : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w17ProjectionD11Device8_right := by decide +kernel
private theorem rl_w17ProjectionD11Device8_right : buildRInf 4 209 200 1 = rIL_w17ProjectionD11Device8_right := by decide +kernel
private theorem w17ProjectionD11Device8_right_0 : pluckerChunk 94 28 28 10 122 4 14 cML_w17ProjectionD11Device8_right rIL_w17ProjectionD11Device8_right 209 26 124 0 0 = (135303, 932608) := by decide +kernel
private theorem w17ProjectionD11Device8_right_1 : pluckerChunk 94 28 28 10 122 4 14 cML_w17ProjectionD11Device8_right rIL_w17ProjectionD11Device8_right 209 26 98 135303 932608 = (479662, 6685977) := by decide +kernel
private theorem w17ProjectionD11Device8_right_2 : pluckerChunk 94 28 28 10 122 4 14 cML_w17ProjectionD11Device8_right rIL_w17ProjectionD11Device8_right 209 26 72 479662 6685977 = (688923, 15295851) := by decide +kernel
private theorem w17ProjectionD11Device8_right_3 : pluckerChunk 94 28 28 10 122 4 14 cML_w17ProjectionD11Device8_right rIL_w17ProjectionD11Device8_right 209 26 46 688923 15295851 = (758971, 19831211) := by decide +kernel
private theorem w17ProjectionD11Device8_right_4 : pluckerChunk 94 28 28 10 122 4 14 cML_w17ProjectionD11Device8_right rIL_w17ProjectionD11Device8_right 209 26 20 758971 19831211 = (760157, 19932518) := by decide +kernel
private theorem w17ProjectionD11Device8_right_5 : pluckerChunk 94 28 28 10 122 4 14 cML_w17ProjectionD11Device8_right rIL_w17ProjectionD11Device8_right 209 20 0 760157 19932518 = (760157, 19932518) := by decide +kernel
private theorem w17ProjectionD11Device8_right : pluckerUGFast 94 28 28 10 122 4 = (760157, 19932518) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device8_right root_w17ProjectionD11Device8_right cm_w17ProjectionD11Device8_right rl_w17ProjectionD11Device8_right
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_right_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_right_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_right_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_right_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_right_4]
  exact w17ProjectionD11Device8_right_5
private def cML_w17ProjectionD11Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w17ProjectionD11Device8_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem cMF_w17ProjectionD11Device8_left : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w17ProjectionD11Device8_left : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w17ProjectionD11Device8_left : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w17ProjectionD11Device8_left := by decide +kernel
private theorem rl_w17ProjectionD11Device8_left : buildRInf 10 209 200 1 = rIL_w17ProjectionD11Device8_left := by decide +kernel
private theorem w17ProjectionD11Device8_left_0 : pluckerChunk 94 28 28 10 122 10 14 cML_w17ProjectionD11Device8_left rIL_w17ProjectionD11Device8_left 209 26 124 0 0 = (125007, 1612048) := by decide +kernel
private theorem w17ProjectionD11Device8_left_1 : pluckerChunk 94 28 28 10 122 10 14 cML_w17ProjectionD11Device8_left rIL_w17ProjectionD11Device8_left 209 26 98 125007 1612048 = (428619, 8923815) := by decide +kernel
private theorem w17ProjectionD11Device8_left_2 : pluckerChunk 94 28 28 10 122 10 14 cML_w17ProjectionD11Device8_left rIL_w17ProjectionD11Device8_left 209 26 72 428619 8923815 = (593550, 17032071) := by decide +kernel
private theorem w17ProjectionD11Device8_left_3 : pluckerChunk 94 28 28 10 122 10 14 cML_w17ProjectionD11Device8_left rIL_w17ProjectionD11Device8_left 209 26 46 593550 17032071 = (626829, 19401732) := by decide +kernel
private theorem w17ProjectionD11Device8_left_4 : pluckerChunk 94 28 28 10 122 10 14 cML_w17ProjectionD11Device8_left rIL_w17ProjectionD11Device8_left 209 26 20 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem w17ProjectionD11Device8_left_5 : pluckerChunk 94 28 28 10 122 10 14 cML_w17ProjectionD11Device8_left rIL_w17ProjectionD11Device8_left 209 20 0 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem w17ProjectionD11Device8_left : pluckerUGFast 94 28 28 10 122 10 = (626829, 19401732) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device8_left root_w17ProjectionD11Device8_left cm_w17ProjectionD11Device8_left rl_w17ProjectionD11Device8_left
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_left_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_left_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_left_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_left_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device8_left_4]
  exact w17ProjectionD11Device8_left_5
theorem w17ProjectionD11Device8_ok : proved 2751 2900 w17ProjectionD11Device8 := by
  change skewCheck 2751 2900 8500000 10 ⟨69,94,28,28,10,4,109⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device8_count w17ProjectionD11Device8_rank w17ProjectionD11Device8_left w17ProjectionD11Device8_right (by decide +kernel)

def w17ProjectionD11Device9 : Device := ⟨⟨64,88,25,25,8,4,144⟩, 8500000, 8⟩
private theorem w17ProjectionD11Device9_count : triStatsFast 88 25 25 8 = (12393, 620028, 189864) := by decide +kernel
private theorem w17ProjectionD11Device9_rank_0 : triRankChunk 64 25 25 8 70 19 0 = 177721 := by decide +kernel
private theorem w17ProjectionD11Device9_rank_1 : triRankChunk 64 25 25 8 19 0 177721 = 234225 := by decide +kernel
private theorem w17ProjectionD11Device9_rank : triRankFastB 64 88 25 25 8 = 234225 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device9_rank_0]
  exact w17ProjectionD11Device9_rank_1
private def cML_w17ProjectionD11Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_w17ProjectionD11Device9_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_w17ProjectionD11Device9_right : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem root_w17ProjectionD11Device9_right : Nat.sqrt 162 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device9_right : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_w17ProjectionD11Device9_right := by decide +kernel
private theorem rl_w17ProjectionD11Device9_right : buildRInf 4 162 200 1 = rIL_w17ProjectionD11Device9_right := by decide +kernel
private theorem w17ProjectionD11Device9_right_0 : pluckerChunk 88 25 25 8 113 4 12 cML_w17ProjectionD11Device9_right rIL_w17ProjectionD11Device9_right 162 26 112 0 0 = (120707, 852070) := by decide +kernel
private theorem w17ProjectionD11Device9_right_1 : pluckerChunk 88 25 25 8 113 4 12 cML_w17ProjectionD11Device9_right rIL_w17ProjectionD11Device9_right 162 26 86 120707 852070 = (357866, 5449452) := by decide +kernel
private theorem w17ProjectionD11Device9_right_2 : pluckerChunk 88 25 25 8 113 4 12 cML_w17ProjectionD11Device9_right rIL_w17ProjectionD11Device9_right 162 26 60 357866 5449452 = (486462, 11146689) := by decide +kernel
private theorem w17ProjectionD11Device9_right_3 : pluckerChunk 88 25 25 8 113 4 12 cML_w17ProjectionD11Device9_right rIL_w17ProjectionD11Device9_right 162 26 34 486462 11146689 = (513162, 12913310) := by decide +kernel
private theorem w17ProjectionD11Device9_right_4 : pluckerChunk 88 25 25 8 113 4 12 cML_w17ProjectionD11Device9_right rIL_w17ProjectionD11Device9_right 162 26 8 513162 12913310 = (513162, 12913310) := by decide +kernel
private theorem w17ProjectionD11Device9_right_5 : pluckerChunk 88 25 25 8 113 4 12 cML_w17ProjectionD11Device9_right rIL_w17ProjectionD11Device9_right 162 8 0 513162 12913310 = (513162, 12913310) := by decide +kernel
private theorem w17ProjectionD11Device9_right : pluckerUGFast 88 25 25 8 113 4 = (513162, 12913310) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device9_right root_w17ProjectionD11Device9_right cm_w17ProjectionD11Device9_right rl_w17ProjectionD11Device9_right
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_right_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_right_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_right_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_right_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_right_4]
  exact w17ProjectionD11Device9_right_5
private def cML_w17ProjectionD11Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_w17ProjectionD11Device9_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_w17ProjectionD11Device9_left : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem root_w17ProjectionD11Device9_left : Nat.sqrt 162 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device9_left : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_w17ProjectionD11Device9_left := by decide +kernel
private theorem rl_w17ProjectionD11Device9_left : buildRInf 8 162 200 1 = rIL_w17ProjectionD11Device9_left := by decide +kernel
private theorem w17ProjectionD11Device9_left_0 : pluckerChunk 88 25 25 8 113 8 12 cML_w17ProjectionD11Device9_left rIL_w17ProjectionD11Device9_left 162 26 112 0 0 = (114070, 1261823) := by decide +kernel
private theorem w17ProjectionD11Device9_left_1 : pluckerChunk 88 25 25 8 113 8 12 cML_w17ProjectionD11Device9_left rIL_w17ProjectionD11Device9_left 162 26 86 114070 1261823 = (329206, 6536429) := by decide +kernel
private theorem w17ProjectionD11Device9_left_2 : pluckerChunk 88 25 25 8 113 8 12 cML_w17ProjectionD11Device9_left rIL_w17ProjectionD11Device9_left 162 26 60 329206 6536429 = (434896, 11773050) := by decide +kernel
private theorem w17ProjectionD11Device9_left_3 : pluckerChunk 88 25 25 8 113 8 12 cML_w17ProjectionD11Device9_left rIL_w17ProjectionD11Device9_left 162 26 34 434896 11773050 = (447884, 12688439) := by decide +kernel
private theorem w17ProjectionD11Device9_left_4 : pluckerChunk 88 25 25 8 113 8 12 cML_w17ProjectionD11Device9_left rIL_w17ProjectionD11Device9_left 162 26 8 447884 12688439 = (447884, 12688439) := by decide +kernel
private theorem w17ProjectionD11Device9_left_5 : pluckerChunk 88 25 25 8 113 8 12 cML_w17ProjectionD11Device9_left rIL_w17ProjectionD11Device9_left 162 8 0 447884 12688439 = (447884, 12688439) := by decide +kernel
private theorem w17ProjectionD11Device9_left : pluckerUGFast 88 25 25 8 113 8 = (447884, 12688439) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device9_left root_w17ProjectionD11Device9_left cm_w17ProjectionD11Device9_left rl_w17ProjectionD11Device9_left
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_left_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_left_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_left_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_left_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device9_left_4]
  exact w17ProjectionD11Device9_left_5
theorem w17ProjectionD11Device9_ok : proved 2751 2900 w17ProjectionD11Device9 := by
  change skewCheck 2751 2900 8500000 8 ⟨64,88,25,25,8,4,144⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device9_count w17ProjectionD11Device9_rank w17ProjectionD11Device9_left w17ProjectionD11Device9_right (by decide +kernel)

def w17ProjectionD11Device10 : Device := ⟨⟨83,113,33,33,12,5,99⟩, 8500000, 12⟩
private theorem w17ProjectionD11Device10_count : triStatsFast 113 33 33 12 = (27885, 1797796, 576407) := by decide +kernel
private theorem w17ProjectionD11Device10_rank_0 : triRankChunk 83 33 33 12 70 44 0 = 259749 := by decide +kernel
private theorem w17ProjectionD11Device10_rank_1 : triRankChunk 83 33 33 12 44 0 259749 = 686318 := by decide +kernel
private theorem w17ProjectionD11Device10_rank : triRankFastB 83 113 33 33 12 = 686318 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device10_rank_0]
  exact w17ProjectionD11Device10_rank_1
private def cML_w17ProjectionD11Device10_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w17ProjectionD11Device10_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279]
private theorem cMF_w17ProjectionD11Device10_right : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w17ProjectionD11Device10_right : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device10_right : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w17ProjectionD11Device10_right := by decide +kernel
private theorem rl_w17ProjectionD11Device10_right : buildRInf 5 286 200 1 = rIL_w17ProjectionD11Device10_right := by decide +kernel
private theorem w17ProjectionD11Device10_right_0 : pluckerChunk 113 33 33 12 146 5 16 cML_w17ProjectionD11Device10_right rIL_w17ProjectionD11Device10_right 286 26 153 0 0 = (167489, 1313570) := by decide +kernel
private theorem w17ProjectionD11Device10_right_1 : pluckerChunk 113 33 33 12 146 5 16 cML_w17ProjectionD11Device10_right rIL_w17ProjectionD11Device10_right 286 26 127 167489 1313570 = (751756, 10118653) := by decide +kernel
private theorem w17ProjectionD11Device10_right_2 : pluckerChunk 113 33 33 12 146 5 16 cML_w17ProjectionD11Device10_right rIL_w17ProjectionD11Device10_right 286 26 101 751756 10118653 = (1187880, 26689428) := by decide +kernel
private theorem w17ProjectionD11Device10_right_3 : pluckerChunk 113 33 33 12 146 5 16 cML_w17ProjectionD11Device10_right rIL_w17ProjectionD11Device10_right 286 26 75 1187880 26689428 = (1430668, 42061655) := by decide +kernel
private theorem w17ProjectionD11Device10_right_4 : pluckerChunk 113 33 33 12 146 5 16 cML_w17ProjectionD11Device10_right rIL_w17ProjectionD11Device10_right 286 26 49 1430668 42061655 = (1491701, 47321421) := by decide +kernel
private theorem w17ProjectionD11Device10_right_5 : pluckerChunk 113 33 33 12 146 5 16 cML_w17ProjectionD11Device10_right rIL_w17ProjectionD11Device10_right 286 26 23 1491701 47321421 = (1491814, 47333724) := by decide +kernel
private theorem w17ProjectionD11Device10_right_6 : pluckerChunk 113 33 33 12 146 5 16 cML_w17ProjectionD11Device10_right rIL_w17ProjectionD11Device10_right 286 23 0 1491814 47333724 = (1491814, 47333724) := by decide +kernel
private theorem w17ProjectionD11Device10_right : pluckerUGFast 113 33 33 12 146 5 = (1491814, 47333724) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device10_right root_w17ProjectionD11Device10_right cm_w17ProjectionD11Device10_right rl_w17ProjectionD11Device10_right
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_right_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_right_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_right_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_right_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_right_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_right_5]
  exact w17ProjectionD11Device10_right_6
private def cML_w17ProjectionD11Device10_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w17ProjectionD11Device10_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w17ProjectionD11Device10_left : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w17ProjectionD11Device10_left : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device10_left : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w17ProjectionD11Device10_left := by decide +kernel
private theorem rl_w17ProjectionD11Device10_left : buildRInf 12 286 200 1 = rIL_w17ProjectionD11Device10_left := by decide +kernel
private theorem w17ProjectionD11Device10_left_0 : pluckerChunk 113 33 33 12 146 12 16 cML_w17ProjectionD11Device10_left rIL_w17ProjectionD11Device10_left 286 26 153 0 0 = (155386, 2306702) := by decide +kernel
private theorem w17ProjectionD11Device10_left_1 : pluckerChunk 113 33 33 12 146 12 16 cML_w17ProjectionD11Device10_left rIL_w17ProjectionD11Device10_left 286 26 127 155386 2306702 = (681409, 14500720) := by decide +kernel
private theorem w17ProjectionD11Device10_left_2 : pluckerChunk 113 33 33 12 146 12 16 cML_w17ProjectionD11Device10_left rIL_w17ProjectionD11Device10_left 286 26 101 681409 14500720 = (1047697, 31864937) := by decide +kernel
private theorem w17ProjectionD11Device10_left_3 : pluckerChunk 113 33 33 12 146 12 16 cML_w17ProjectionD11Device10_left rIL_w17ProjectionD11Device10_left 286 26 75 1047697 31864937 = (1220654, 44399443) := by decide +kernel
private theorem w17ProjectionD11Device10_left_4 : pluckerChunk 113 33 33 12 146 12 16 cML_w17ProjectionD11Device10_left rIL_w17ProjectionD11Device10_left 286 26 49 1220654 44399443 = (1239074, 46131740) := by decide +kernel
private theorem w17ProjectionD11Device10_left_5 : pluckerChunk 113 33 33 12 146 12 16 cML_w17ProjectionD11Device10_left rIL_w17ProjectionD11Device10_left 286 26 23 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem w17ProjectionD11Device10_left_6 : pluckerChunk 113 33 33 12 146 12 16 cML_w17ProjectionD11Device10_left rIL_w17ProjectionD11Device10_left 286 23 0 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem w17ProjectionD11Device10_left : pluckerUGFast 113 33 33 12 146 12 = (1239074, 46131740) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device10_left root_w17ProjectionD11Device10_left cm_w17ProjectionD11Device10_left rl_w17ProjectionD11Device10_left
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_left_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_left_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_left_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_left_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_left_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device10_left_5]
  exact w17ProjectionD11Device10_left_6
theorem w17ProjectionD11Device10_ok : proved 2751 2900 w17ProjectionD11Device10 := by
  change skewCheck 2751 2900 8500000 12 ⟨83,113,33,33,12,5,99⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device10_count w17ProjectionD11Device10_rank w17ProjectionD11Device10_left w17ProjectionD11Device10_right (by decide +kernel)

def w17ProjectionD11Device11 : Device := ⟨⟨89,122,35,35,12,15,242⟩, 8500000, 12⟩
private theorem w17ProjectionD11Device11_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem w17ProjectionD11Device11_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w17ProjectionD11Device11_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem w17ProjectionD11Device11_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device11_rank_0]
  exact w17ProjectionD11Device11_rank_1
private def cML_w17ProjectionD11Device11_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w17ProjectionD11Device11_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem cMF_w17ProjectionD11Device11_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w17ProjectionD11Device11_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w17ProjectionD11Device11_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w17ProjectionD11Device11_right := by decide +kernel
private theorem rl_w17ProjectionD11Device11_right : buildRInf 15 312 200 1 = rIL_w17ProjectionD11Device11_right := by decide +kernel
private theorem w17ProjectionD11Device11_right_0 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 26 166 0 0 = (165760, 2957660) := by decide +kernel
private theorem w17ProjectionD11Device11_right_1 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 26 140 165760 2957660 = (771471, 18376450) := by decide +kernel
private theorem w17ProjectionD11Device11_right_2 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 26 114 771471 18376450 = (1222961, 40576524) := by decide +kernel
private theorem w17ProjectionD11Device11_right_3 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 26 88 1222961 40576524 = (1463539, 58519150) := by decide +kernel
private theorem w17ProjectionD11Device11_right_4 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 26 62 1463539 58519150 = (1510531, 63085695) := by decide +kernel
private theorem w17ProjectionD11Device11_right_5 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 26 36 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem w17ProjectionD11Device11_right_6 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 26 10 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem w17ProjectionD11Device11_right_7 : pluckerChunk 122 35 35 12 157 15 17 cML_w17ProjectionD11Device11_right rIL_w17ProjectionD11Device11_right 312 10 0 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem w17ProjectionD11Device11_right : pluckerUGFast 122 35 35 12 157 15 = (1510531, 63085695) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device11_right root_w17ProjectionD11Device11_right cm_w17ProjectionD11Device11_right rl_w17ProjectionD11Device11_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_right_6]
  exact w17ProjectionD11Device11_right_7
private def cML_w17ProjectionD11Device11_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w17ProjectionD11Device11_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w17ProjectionD11Device11_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w17ProjectionD11Device11_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w17ProjectionD11Device11_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w17ProjectionD11Device11_left := by decide +kernel
private theorem rl_w17ProjectionD11Device11_left : buildRInf 12 312 200 1 = rIL_w17ProjectionD11Device11_left := by decide +kernel
private theorem w17ProjectionD11Device11_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w17ProjectionD11Device11_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w17ProjectionD11Device11_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w17ProjectionD11Device11_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w17ProjectionD11Device11_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w17ProjectionD11Device11_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD11Device11_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD11Device11_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device11_left rIL_w17ProjectionD11Device11_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD11Device11_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device11_left root_w17ProjectionD11Device11_left cm_w17ProjectionD11Device11_left rl_w17ProjectionD11Device11_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device11_left_6]
  exact w17ProjectionD11Device11_left_7
theorem w17ProjectionD11Device11_ok : proved 2751 2900 w17ProjectionD11Device11 := by
  change skewCheck 2751 2900 8500000 12 ⟨89,122,35,35,12,15,242⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device11_count w17ProjectionD11Device11_rank w17ProjectionD11Device11_left w17ProjectionD11Device11_right (by decide +kernel)

def w17ProjectionD11Device12 : Device := ⟨⟨89,122,35,35,12,11,161⟩, 8500000, 12⟩
private theorem w17ProjectionD11Device12_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem w17ProjectionD11Device12_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w17ProjectionD11Device12_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem w17ProjectionD11Device12_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device12_rank_0]
  exact w17ProjectionD11Device12_rank_1
private def cML_w17ProjectionD11Device12_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w17ProjectionD11Device12_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_w17ProjectionD11Device12_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w17ProjectionD11Device12_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w17ProjectionD11Device12_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w17ProjectionD11Device12_right := by decide +kernel
private theorem rl_w17ProjectionD11Device12_right : buildRInf 11 312 200 1 = rIL_w17ProjectionD11Device12_right := by decide +kernel
private theorem w17ProjectionD11Device12_right_0 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 26 166 0 0 = (172676, 2390156) := by decide +kernel
private theorem w17ProjectionD11Device12_right_1 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 26 140 172676 2390156 = (810251, 15937037) := by decide +kernel
private theorem w17ProjectionD11Device12_right_2 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 26 114 810251 15937037 = (1297569, 37754651) := by decide +kernel
private theorem w17ProjectionD11Device12_right_3 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 26 88 1297569 37754651 = (1573975, 57177873) := by decide +kernel
private theorem w17ProjectionD11Device12_right_4 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 26 62 1573975 57177873 = (1647488, 64063213) := by decide +kernel
private theorem w17ProjectionD11Device12_right_5 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 26 36 1647488 64063213 = (1647600, 64076409) := by decide +kernel
private theorem w17ProjectionD11Device12_right_6 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 26 10 1647600 64076409 = (1647600, 64076409) := by decide +kernel
private theorem w17ProjectionD11Device12_right_7 : pluckerChunk 122 35 35 12 157 11 17 cML_w17ProjectionD11Device12_right rIL_w17ProjectionD11Device12_right 312 10 0 1647600 64076409 = (1647600, 64076409) := by decide +kernel
private theorem w17ProjectionD11Device12_right : pluckerUGFast 122 35 35 12 157 11 = (1647600, 64076409) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device12_right root_w17ProjectionD11Device12_right cm_w17ProjectionD11Device12_right rl_w17ProjectionD11Device12_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_right_6]
  exact w17ProjectionD11Device12_right_7
private def cML_w17ProjectionD11Device12_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w17ProjectionD11Device12_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w17ProjectionD11Device12_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w17ProjectionD11Device12_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w17ProjectionD11Device12_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w17ProjectionD11Device12_left := by decide +kernel
private theorem rl_w17ProjectionD11Device12_left : buildRInf 12 312 200 1 = rIL_w17ProjectionD11Device12_left := by decide +kernel
private theorem w17ProjectionD11Device12_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w17ProjectionD11Device12_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w17ProjectionD11Device12_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w17ProjectionD11Device12_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w17ProjectionD11Device12_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w17ProjectionD11Device12_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD11Device12_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD11Device12_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD11Device12_left rIL_w17ProjectionD11Device12_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD11Device12_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device12_left root_w17ProjectionD11Device12_left cm_w17ProjectionD11Device12_left rl_w17ProjectionD11Device12_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device12_left_6]
  exact w17ProjectionD11Device12_left_7
theorem w17ProjectionD11Device12_ok : proved 2751 2900 w17ProjectionD11Device12 := by
  change skewCheck 2751 2900 8500000 12 ⟨89,122,35,35,12,11,161⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device12_count w17ProjectionD11Device12_rank w17ProjectionD11Device12_left w17ProjectionD11Device12_right (by decide +kernel)

def w17ProjectionD11Device13 : Device := ⟨⟨104,142,42,42,15,10,120⟩, 8500000, 15⟩
private theorem w17ProjectionD11Device13_count : triStatsFast 142 42 42 15 = (54656, 4435088, 1435984) := by decide +kernel
private theorem w17ProjectionD11Device13_rank_0 : triRankChunk 104 42 42 15 70 73 0 = 312977 := by decide +kernel
private theorem w17ProjectionD11Device13_rank_1 : triRankChunk 104 42 42 15 70 3 312977 = 1671173 := by decide +kernel
private theorem w17ProjectionD11Device13_rank_2 : triRankChunk 104 42 42 15 3 0 1671173 = 1672198 := by decide +kernel
private theorem w17ProjectionD11Device13_rank : triRankFastB 104 142 42 42 15 = 1672198 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device13_rank_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device13_rank_1]
  exact w17ProjectionD11Device13_rank_2
private def cML_w17ProjectionD11Device13_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_w17ProjectionD11Device13_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435]
private theorem cMF_w17ProjectionD11Device13_right : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem root_w17ProjectionD11Device13_right : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_w17ProjectionD11Device13_right : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_w17ProjectionD11Device13_right := by decide +kernel
private theorem rl_w17ProjectionD11Device13_right : buildRInf 10 448 200 1 = rIL_w17ProjectionD11Device13_right := by decide +kernel
private theorem w17ProjectionD11Device13_right_0 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 200 0 0 = (208985, 2682735) := by decide +kernel
private theorem w17ProjectionD11Device13_right_1 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 174 208985 2682735 = (1220455, 20167896) := by decide +kernel
private theorem w17ProjectionD11Device13_right_2 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 148 1220455 20167896 = (2207334, 56520431) := by decide +kernel
private theorem w17ProjectionD11Device13_right_3 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 122 2207334 56520431 = (2891550, 99364167) := by decide +kernel
private theorem w17ProjectionD11Device13_right_4 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 96 2891550 99364167 = (3272918, 132965631) := by decide +kernel
private theorem w17ProjectionD11Device13_right_5 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 70 3272918 132965631 = (3370809, 143908887) := by decide +kernel
private theorem w17ProjectionD11Device13_right_6 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 44 3370809 143908887 = (3371178, 143959004) := by decide +kernel
private theorem w17ProjectionD11Device13_right_7 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 26 18 3371178 143959004 = (3371178, 143959004) := by decide +kernel
private theorem w17ProjectionD11Device13_right_8 : pluckerChunk 142 42 42 15 184 10 21 cML_w17ProjectionD11Device13_right rIL_w17ProjectionD11Device13_right 448 18 0 3371178 143959004 = (3371178, 143959004) := by decide +kernel
private theorem w17ProjectionD11Device13_right : pluckerUGFast 142 42 42 15 184 10 = (3371178, 143959004) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device13_right root_w17ProjectionD11Device13_right cm_w17ProjectionD11Device13_right rl_w17ProjectionD11Device13_right
  rw [show 42 + 184 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_0]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_1]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_2]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_3]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_4]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_5]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_6]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_right_7]
  exact w17ProjectionD11Device13_right_8
private def cML_w17ProjectionD11Device13_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_w17ProjectionD11Device13_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem cMF_w17ProjectionD11Device13_left : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem root_w17ProjectionD11Device13_left : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_w17ProjectionD11Device13_left : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_w17ProjectionD11Device13_left := by decide +kernel
private theorem rl_w17ProjectionD11Device13_left : buildRInf 15 448 200 1 = rIL_w17ProjectionD11Device13_left := by decide +kernel
private theorem w17ProjectionD11Device13_left_0 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 200 0 0 = (200340, 3573660) := by decide +kernel
private theorem w17ProjectionD11Device13_left_1 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 174 200340 3573660 = (1162161, 25225023) := by decide +kernel
private theorem w17ProjectionD11Device13_left_2 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 148 1162161 25225023 = (2077829, 64584551) := by decide +kernel
private theorem w17ProjectionD11Device13_left_3 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 122 2077829 64584551 = (2690649, 106737311) := by decide +kernel
private theorem w17ProjectionD11Device13_left_4 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 96 2690649 106737311 = (3000626, 135935460) := by decide +kernel
private theorem w17ProjectionD11Device13_left_5 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 70 3000626 135935460 = (3050445, 141768969) := by decide +kernel
private theorem w17ProjectionD11Device13_left_6 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 44 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem w17ProjectionD11Device13_left_7 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 26 18 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem w17ProjectionD11Device13_left_8 : pluckerChunk 142 42 42 15 184 15 21 cML_w17ProjectionD11Device13_left rIL_w17ProjectionD11Device13_left 448 18 0 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem w17ProjectionD11Device13_left : pluckerUGFast 142 42 42 15 184 15 = (3050445, 141768969) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device13_left root_w17ProjectionD11Device13_left cm_w17ProjectionD11Device13_left rl_w17ProjectionD11Device13_left
  rw [show 42 + 184 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_0]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_1]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_2]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_3]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_4]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_5]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_6]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device13_left_7]
  exact w17ProjectionD11Device13_left_8
theorem w17ProjectionD11Device13_ok : proved 2751 2900 w17ProjectionD11Device13 := by
  change skewCheck 2751 2900 8500000 15 ⟨104,142,42,42,15,10,120⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device13_count w17ProjectionD11Device13_rank w17ProjectionD11Device13_left w17ProjectionD11Device13_right (by decide +kernel)

def w17ProjectionD11Device14 : Device := ⟨⟨57,78,22,22,8,2,114⟩, 8500000, 8⟩
private theorem w17ProjectionD11Device14_count : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel
private theorem w17ProjectionD11Device14_rank_0 : triRankChunk 57 22 22 8 70 9 0 = 147330 := by decide +kernel
private theorem w17ProjectionD11Device14_rank_1 : triRankChunk 57 22 22 8 9 0 147330 = 155745 := by decide +kernel
private theorem w17ProjectionD11Device14_rank : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device14_rank_0]
  exact w17ProjectionD11Device14_rank_1
private def cML_w17ProjectionD11Device14_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w17ProjectionD11Device14_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w17ProjectionD11Device14_right : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w17ProjectionD11Device14_right : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device14_right : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w17ProjectionD11Device14_right := by decide +kernel
private theorem rl_w17ProjectionD11Device14_right : buildRInf 2 135 200 1 = rIL_w17ProjectionD11Device14_right := by decide +kernel
private theorem w17ProjectionD11Device14_right_0 : pluckerChunk 78 22 22 8 100 2 11 cML_w17ProjectionD11Device14_right rIL_w17ProjectionD11Device14_right 135 26 96 0 0 = (104258, 541262) := by decide +kernel
private theorem w17ProjectionD11Device14_right_1 : pluckerChunk 78 22 22 8 100 2 11 cML_w17ProjectionD11Device14_right rIL_w17ProjectionD11Device14_right 135 26 70 104258 541262 = (274846, 3672544) := by decide +kernel
private theorem w17ProjectionD11Device14_right_2 : pluckerChunk 78 22 22 8 100 2 11 cML_w17ProjectionD11Device14_right rIL_w17ProjectionD11Device14_right 135 26 44 274846 3672544 = (354888, 7095047) := by decide +kernel
private theorem w17ProjectionD11Device14_right_3 : pluckerChunk 78 22 22 8 100 2 11 cML_w17ProjectionD11Device14_right rIL_w17ProjectionD11Device14_right 135 26 18 354888 7095047 = (362964, 7602700) := by decide +kernel
private theorem w17ProjectionD11Device14_right_4 : pluckerChunk 78 22 22 8 100 2 11 cML_w17ProjectionD11Device14_right rIL_w17ProjectionD11Device14_right 135 18 0 362964 7602700 = (362964, 7602700) := by decide +kernel
private theorem w17ProjectionD11Device14_right : pluckerUGFast 78 22 22 8 100 2 = (362964, 7602700) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device14_right root_w17ProjectionD11Device14_right cm_w17ProjectionD11Device14_right rl_w17ProjectionD11Device14_right
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_right_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_right_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_right_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_right_3]
  exact w17ProjectionD11Device14_right_4
private def cML_w17ProjectionD11Device14_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w17ProjectionD11Device14_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_w17ProjectionD11Device14_left : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w17ProjectionD11Device14_left : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device14_left : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w17ProjectionD11Device14_left := by decide +kernel
private theorem rl_w17ProjectionD11Device14_left : buildRInf 8 135 200 1 = rIL_w17ProjectionD11Device14_left := by decide +kernel
private theorem w17ProjectionD11Device14_left_0 : pluckerChunk 78 22 22 8 100 8 11 cML_w17ProjectionD11Device14_left rIL_w17ProjectionD11Device14_left 135 26 96 0 0 = (94329, 1071935) := by decide +kernel
private theorem w17ProjectionD11Device14_left_1 : pluckerChunk 78 22 22 8 100 8 11 cML_w17ProjectionD11Device14_left rIL_w17ProjectionD11Device14_left 135 26 70 94329 1071935 = (235105, 4825272) := by decide +kernel
private theorem w17ProjectionD11Device14_left_2 : pluckerChunk 78 22 22 8 100 8 11 cML_w17ProjectionD11Device14_left rIL_w17ProjectionD11Device14_left 135 26 44 235105 4825272 = (284878, 7336351) := by decide +kernel
private theorem w17ProjectionD11Device14_left_3 : pluckerChunk 78 22 22 8 100 8 11 cML_w17ProjectionD11Device14_left rIL_w17ProjectionD11Device14_left 135 26 18 284878 7336351 = (285455, 7377372) := by decide +kernel
private theorem w17ProjectionD11Device14_left_4 : pluckerChunk 78 22 22 8 100 8 11 cML_w17ProjectionD11Device14_left rIL_w17ProjectionD11Device14_left 135 18 0 285455 7377372 = (285455, 7377372) := by decide +kernel
private theorem w17ProjectionD11Device14_left : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device14_left root_w17ProjectionD11Device14_left cm_w17ProjectionD11Device14_left rl_w17ProjectionD11Device14_left
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_left_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_left_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_left_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device14_left_3]
  exact w17ProjectionD11Device14_left_4
theorem w17ProjectionD11Device14_ok : proved 2751 2900 w17ProjectionD11Device14 := by
  change skewCheck 2751 2900 8500000 8 ⟨57,78,22,22,8,2,114⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device14_count w17ProjectionD11Device14_rank w17ProjectionD11Device14_left w17ProjectionD11Device14_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device15 : Device := ⟨⟨54,74,21,21,7,2,140⟩, 8500000, 7⟩
private theorem w17ProjectionD11Device15_count : triStatsFast 74 21 21 7 = (7740, 325580, 100072) := by decide +kernel
private theorem w17ProjectionD11Device15_rank_0 : triRankChunk 54 21 21 7 70 5 0 = 122459 := by decide +kernel
private theorem w17ProjectionD11Device15_rank_1 : triRankChunk 54 21 21 7 5 0 122459 = 124244 := by decide +kernel
private theorem w17ProjectionD11Device15_rank : triRankFastB 54 74 21 21 7 = 124244 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device15_rank_0]
  exact w17ProjectionD11Device15_rank_1
private def cML_w17ProjectionD11Device15_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_w17ProjectionD11Device15_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_w17ProjectionD11Device15_right : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem root_w17ProjectionD11Device15_right : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device15_right : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_w17ProjectionD11Device15_right := by decide +kernel
private theorem rl_w17ProjectionD11Device15_right : buildRInf 2 120 200 1 = rIL_w17ProjectionD11Device15_right := by decide +kernel
private theorem w17ProjectionD11Device15_right_0 : pluckerChunk 74 21 21 7 95 2 10 cML_w17ProjectionD11Device15_right rIL_w17ProjectionD11Device15_right 120 26 90 0 0 = (92922, 503157) := by decide +kernel
private theorem w17ProjectionD11Device15_right_1 : pluckerChunk 74 21 21 7 95 2 10 cML_w17ProjectionD11Device15_right rIL_w17ProjectionD11Device15_right 120 26 64 92922 503157 = (229822, 3164437) := by decide +kernel
private theorem w17ProjectionD11Device15_right_2 : pluckerChunk 74 21 21 7 95 2 10 cML_w17ProjectionD11Device15_right rIL_w17ProjectionD11Device15_right 120 26 38 229822 3164437 = (286032, 5608890) := by decide +kernel
private theorem w17ProjectionD11Device15_right_3 : pluckerChunk 74 21 21 7 95 2 10 cML_w17ProjectionD11Device15_right rIL_w17ProjectionD11Device15_right 120 26 12 286032 5608890 = (288685, 5776340) := by decide +kernel
private theorem w17ProjectionD11Device15_right_4 : pluckerChunk 74 21 21 7 95 2 10 cML_w17ProjectionD11Device15_right rIL_w17ProjectionD11Device15_right 120 12 0 288685 5776340 = (288685, 5776340) := by decide +kernel
private theorem w17ProjectionD11Device15_right : pluckerUGFast 74 21 21 7 95 2 = (288685, 5776340) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device15_right root_w17ProjectionD11Device15_right cm_w17ProjectionD11Device15_right rl_w17ProjectionD11Device15_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_right_3]
  exact w17ProjectionD11Device15_right_4
private def cML_w17ProjectionD11Device15_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_w17ProjectionD11Device15_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_w17ProjectionD11Device15_left : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem root_w17ProjectionD11Device15_left : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device15_left : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_w17ProjectionD11Device15_left := by decide +kernel
private theorem rl_w17ProjectionD11Device15_left : buildRInf 7 120 200 1 = rIL_w17ProjectionD11Device15_left := by decide +kernel
private theorem w17ProjectionD11Device15_left_0 : pluckerChunk 74 21 21 7 95 7 10 cML_w17ProjectionD11Device15_left rIL_w17ProjectionD11Device15_left 120 26 90 0 0 = (84924, 903480) := by decide +kernel
private theorem w17ProjectionD11Device15_left_1 : pluckerChunk 74 21 21 7 95 7 10 cML_w17ProjectionD11Device15_left rIL_w17ProjectionD11Device15_left 120 26 64 84924 903480 = (199298, 3932818) := by decide +kernel
private theorem w17ProjectionD11Device15_left_2 : pluckerChunk 74 21 21 7 95 7 10 cML_w17ProjectionD11Device15_left rIL_w17ProjectionD11Device15_left 120 26 38 199298 3932818 = (233462, 5624680) := by decide +kernel
private theorem w17ProjectionD11Device15_left_3 : pluckerChunk 74 21 21 7 95 7 10 cML_w17ProjectionD11Device15_left rIL_w17ProjectionD11Device15_left 120 26 12 233462 5624680 = (233500, 5627388) := by decide +kernel
private theorem w17ProjectionD11Device15_left_4 : pluckerChunk 74 21 21 7 95 7 10 cML_w17ProjectionD11Device15_left rIL_w17ProjectionD11Device15_left 120 12 0 233500 5627388 = (233500, 5627388) := by decide +kernel
private theorem w17ProjectionD11Device15_left : pluckerUGFast 74 21 21 7 95 7 = (233500, 5627388) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device15_left root_w17ProjectionD11Device15_left cm_w17ProjectionD11Device15_left rl_w17ProjectionD11Device15_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device15_left_3]
  exact w17ProjectionD11Device15_left_4
theorem w17ProjectionD11Device15_ok : proved 2751 2900 w17ProjectionD11Device15 := by
  change skewCheck 2751 2900 8500000 7 ⟨54,74,21,21,7,2,140⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device15_count w17ProjectionD11Device15_rank w17ProjectionD11Device15_left w17ProjectionD11Device15_right (by decide +kernel)

def w17ProjectionD11Device16 : Device := ⟨⟨53,73,20,20,7,1,109⟩, 8500000, 7⟩
private theorem w17ProjectionD11Device16_count : triStatsFast 73 20 20 7 = (7168, 296268, 88984) := by decide +kernel
private theorem w17ProjectionD11Device16_rank_0 : triRankChunk 53 20 20 7 70 4 0 = 111797 := by decide +kernel
private theorem w17ProjectionD11Device16_rank_1 : triRankChunk 53 20 20 7 4 0 111797 = 112812 := by decide +kernel
private theorem w17ProjectionD11Device16_rank : triRankFastB 53 73 20 20 7 = 112812 := by
  apply triRankFastB_of_chunk
  rw [show 73 + 1 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device16_rank_0]
  exact w17ProjectionD11Device16_rank_1
private def cML_w17ProjectionD11Device16_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w17ProjectionD11Device16_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w17ProjectionD11Device16_right : cFastB 20 20 7 93 20 20 = 112 := by decide +kernel
private theorem root_w17ProjectionD11Device16_right : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device16_right : buildCMid 20 20 7 93 (nmin (73 + 1) 20) 0 = cML_w17ProjectionD11Device16_right := by decide +kernel
private theorem rl_w17ProjectionD11Device16_right : buildRInf 1 112 200 1 = rIL_w17ProjectionD11Device16_right := by decide +kernel
private theorem w17ProjectionD11Device16_right_0 : pluckerChunk 73 20 20 7 93 1 10 cML_w17ProjectionD11Device16_right rIL_w17ProjectionD11Device16_right 112 26 87 0 0 = (90811, 401758) := by decide +kernel
private theorem w17ProjectionD11Device16_right_1 : pluckerChunk 73 20 20 7 93 1 10 cML_w17ProjectionD11Device16_right rIL_w17ProjectionD11Device16_right 112 26 61 90811 401758 = (220374, 2774681) := by decide +kernel
private theorem w17ProjectionD11Device16_right_2 : pluckerChunk 73 20 20 7 93 1 10 cML_w17ProjectionD11Device16_right rIL_w17ProjectionD11Device16_right 112 26 35 220374 2774681 = (274728, 5075614) := by decide +kernel
private theorem w17ProjectionD11Device16_right_3 : pluckerChunk 73 20 20 7 93 1 10 cML_w17ProjectionD11Device16_right rIL_w17ProjectionD11Device16_right 112 26 9 274728 5075614 = (277683, 5258097) := by decide +kernel
private theorem w17ProjectionD11Device16_right_4 : pluckerChunk 73 20 20 7 93 1 10 cML_w17ProjectionD11Device16_right rIL_w17ProjectionD11Device16_right 112 9 0 277683 5258097 = (277683, 5258097) := by decide +kernel
private theorem w17ProjectionD11Device16_right : pluckerUGFast 73 20 20 7 93 1 = (277683, 5258097) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device16_right root_w17ProjectionD11Device16_right cm_w17ProjectionD11Device16_right rl_w17ProjectionD11Device16_right
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_right_3]
  exact w17ProjectionD11Device16_right_4
private def cML_w17ProjectionD11Device16_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w17ProjectionD11Device16_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem cMF_w17ProjectionD11Device16_left : cFastB 20 20 7 93 20 20 = 112 := by decide +kernel
private theorem root_w17ProjectionD11Device16_left : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device16_left : buildCMid 20 20 7 93 (nmin (73 + 1) 20) 0 = cML_w17ProjectionD11Device16_left := by decide +kernel
private theorem rl_w17ProjectionD11Device16_left : buildRInf 7 112 200 1 = rIL_w17ProjectionD11Device16_left := by decide +kernel
private theorem w17ProjectionD11Device16_left_0 : pluckerChunk 73 20 20 7 93 7 10 cML_w17ProjectionD11Device16_left rIL_w17ProjectionD11Device16_left 112 26 87 0 0 = (81204, 881154) := by decide +kernel
private theorem w17ProjectionD11Device16_left_1 : pluckerChunk 73 20 20 7 93 7 10 cML_w17ProjectionD11Device16_left rIL_w17ProjectionD11Device16_left 112 26 61 81204 881154 = (184034, 3684500) := by decide +kernel
private theorem w17ProjectionD11Device16_left_2 : pluckerChunk 73 20 20 7 93 7 10 cML_w17ProjectionD11Device16_left rIL_w17ProjectionD11Device16_left 112 26 35 184034 3684500 = (212433, 5101749) := by decide +kernel
private theorem w17ProjectionD11Device16_left_3 : pluckerChunk 73 20 20 7 93 7 10 cML_w17ProjectionD11Device16_left rIL_w17ProjectionD11Device16_left 112 26 9 212433 5101749 = (212433, 5101749) := by decide +kernel
private theorem w17ProjectionD11Device16_left_4 : pluckerChunk 73 20 20 7 93 7 10 cML_w17ProjectionD11Device16_left rIL_w17ProjectionD11Device16_left 112 9 0 212433 5101749 = (212433, 5101749) := by decide +kernel
private theorem w17ProjectionD11Device16_left : pluckerUGFast 73 20 20 7 93 7 = (212433, 5101749) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device16_left root_w17ProjectionD11Device16_left cm_w17ProjectionD11Device16_left rl_w17ProjectionD11Device16_left
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device16_left_3]
  exact w17ProjectionD11Device16_left_4
theorem w17ProjectionD11Device16_ok : proved 2751 2900 w17ProjectionD11Device16 := by
  change skewCheck 2751 2900 8500000 7 ⟨53,73,20,20,7,1,109⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device16_count w17ProjectionD11Device16_rank w17ProjectionD11Device16_left w17ProjectionD11Device16_right (by decide +kernel)

def w17ProjectionD11Device17 : Device := ⟨⟨56,77,21,21,6,2,170⟩, 8500000, 6⟩
private theorem w17ProjectionD11Device17_count : triStatsFast 77 21 21 6 = (7560, 329336, 95452) := by decide +kernel
private theorem w17ProjectionD11Device17_rank_0 : triRankChunk 56 21 21 6 70 8 0 = 120211 := by decide +kernel
private theorem w17ProjectionD11Device17_rank_1 : triRankChunk 56 21 21 6 8 0 120211 = 126252 := by decide +kernel
private theorem w17ProjectionD11Device17_rank : triRankFastB 56 77 21 21 6 = 126252 := by
  apply triRankFastB_of_chunk
  rw [show 77 + 1 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device17_rank_0]
  exact w17ProjectionD11Device17_rank_1
private def cML_w17ProjectionD11Device17_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w17ProjectionD11Device17_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_w17ProjectionD11Device17_right : cFastB 21 21 6 98 21 21 = 112 := by decide +kernel
private theorem root_w17ProjectionD11Device17_right : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device17_right : buildCMid 21 21 6 98 (nmin (77 + 1) 21) 0 = cML_w17ProjectionD11Device17_right := by decide +kernel
private theorem rl_w17ProjectionD11Device17_right : buildRInf 2 112 200 1 = rIL_w17ProjectionD11Device17_right := by decide +kernel
private theorem w17ProjectionD11Device17_right_0 : pluckerChunk 77 21 21 6 98 2 10 cML_w17ProjectionD11Device17_right rIL_w17ProjectionD11Device17_right 112 26 93 0 0 = (92985, 519068) := by decide +kernel
private theorem w17ProjectionD11Device17_right_1 : pluckerChunk 77 21 21 6 98 2 10 cML_w17ProjectionD11Device17_right rIL_w17ProjectionD11Device17_right 112 26 67 92985 519068 = (228205, 3219074) := by decide +kernel
private theorem w17ProjectionD11Device17_right_2 : pluckerChunk 77 21 21 6 98 2 10 cML_w17ProjectionD11Device17_right rIL_w17ProjectionD11Device17_right 112 26 41 228205 3219074 = (287984, 5871992) := by decide +kernel
private theorem w17ProjectionD11Device17_right_3 : pluckerChunk 77 21 21 6 98 2 10 cML_w17ProjectionD11Device17_right rIL_w17ProjectionD11Device17_right 112 26 15 287984 5871992 = (292205, 6143435) := by decide +kernel
private theorem w17ProjectionD11Device17_right_4 : pluckerChunk 77 21 21 6 98 2 10 cML_w17ProjectionD11Device17_right rIL_w17ProjectionD11Device17_right 112 15 0 292205 6143435 = (292205, 6143435) := by decide +kernel
private theorem w17ProjectionD11Device17_right : pluckerUGFast 77 21 21 6 98 2 = (292205, 6143435) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device17_right root_w17ProjectionD11Device17_right cm_w17ProjectionD11Device17_right rl_w17ProjectionD11Device17_right
  rw [show 21 + 98 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_right_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_right_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_right_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_right_3]
  exact w17ProjectionD11Device17_right_4
private def cML_w17ProjectionD11Device17_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w17ProjectionD11Device17_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_w17ProjectionD11Device17_left : cFastB 21 21 6 98 21 21 = 112 := by decide +kernel
private theorem root_w17ProjectionD11Device17_left : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device17_left : buildCMid 21 21 6 98 (nmin (77 + 1) 21) 0 = cML_w17ProjectionD11Device17_left := by decide +kernel
private theorem rl_w17ProjectionD11Device17_left : buildRInf 6 112 200 1 = rIL_w17ProjectionD11Device17_left := by decide +kernel
private theorem w17ProjectionD11Device17_left_0 : pluckerChunk 77 21 21 6 98 6 10 cML_w17ProjectionD11Device17_left rIL_w17ProjectionD11Device17_left 112 26 93 0 0 = (86850, 848984) := by decide +kernel
private theorem w17ProjectionD11Device17_left_1 : pluckerChunk 77 21 21 6 98 6 10 cML_w17ProjectionD11Device17_left rIL_w17ProjectionD11Device17_left 112 26 67 86850 848984 = (204785, 3890429) := by decide +kernel
private theorem w17ProjectionD11Device17_left_2 : pluckerChunk 77 21 21 6 98 6 10 cML_w17ProjectionD11Device17_left rIL_w17ProjectionD11Device17_left 112 26 41 204785 3890429 = (247159, 5994478) := by decide +kernel
private theorem w17ProjectionD11Device17_left_3 : pluckerChunk 77 21 21 6 98 6 10 cML_w17ProjectionD11Device17_left rIL_w17ProjectionD11Device17_left 112 26 15 247159 5994478 = (247716, 6033578) := by decide +kernel
private theorem w17ProjectionD11Device17_left_4 : pluckerChunk 77 21 21 6 98 6 10 cML_w17ProjectionD11Device17_left rIL_w17ProjectionD11Device17_left 112 15 0 247716 6033578 = (247716, 6033578) := by decide +kernel
private theorem w17ProjectionD11Device17_left : pluckerUGFast 77 21 21 6 98 6 = (247716, 6033578) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device17_left root_w17ProjectionD11Device17_left cm_w17ProjectionD11Device17_left rl_w17ProjectionD11Device17_left
  rw [show 21 + 98 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_left_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_left_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_left_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device17_left_3]
  exact w17ProjectionD11Device17_left_4
theorem w17ProjectionD11Device17_ok : proved 2751 2900 w17ProjectionD11Device17 := by
  change skewCheck 2751 2900 8500000 6 ⟨56,77,21,21,6,2,170⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device17_count w17ProjectionD11Device17_rank w17ProjectionD11Device17_left w17ProjectionD11Device17_right (by decide +kernel)

def w17ProjectionD11Device18 : Device := ⟨⟨105,144,40,40,16,24,382⟩, 25000000, 16⟩
private theorem w17ProjectionD11Device18_count : triStatsFast 144 40 40 16 = (53125, 4340100, 1353200) := by decide +kernel
private theorem w17ProjectionD11Device18_rank_0 : triRankChunk 105 40 40 16 70 75 0 = 275458 := by decide +kernel
private theorem w17ProjectionD11Device18_rank_1 : triRankChunk 105 40 40 16 70 5 275458 = 1644019 := by decide +kernel
private theorem w17ProjectionD11Device18_rank_2 : triRankChunk 105 40 40 16 5 0 1644019 = 1647589 := by decide +kernel
private theorem w17ProjectionD11Device18_rank : triRankFastB 105 144 40 40 16 = 1647589 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device18_rank_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device18_rank_1]
  exact w17ProjectionD11Device18_rank_2
private def cML_w17ProjectionD11Device18_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_w17ProjectionD11Device18_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_w17ProjectionD11Device18_right : cFastB 40 40 16 184 40 40 = 425 := by decide +kernel
private theorem root_w17ProjectionD11Device18_right : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_w17ProjectionD11Device18_right : buildCMid 40 40 16 184 (nmin (144 + 1) 40) 0 = cML_w17ProjectionD11Device18_right := by decide +kernel
private theorem rl_w17ProjectionD11Device18_right : buildRInf 24 425 200 1 = rIL_w17ProjectionD11Device18_right := by decide +kernel
private theorem w17ProjectionD11Device18_right_0 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 198 0 0 = (188237, 5052193) := by decide +kernel
private theorem w17ProjectionD11Device18_right_1 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 172 188237 5052193 = (1064378, 33172143) := by decide +kernel
private theorem w17ProjectionD11Device18_right_2 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 146 1064378 33172143 = (1847407, 75185907) := by decide +kernel
private theorem w17ProjectionD11Device18_right_3 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 120 1847407 75185907 = (2343136, 114534879) := by decide +kernel
private theorem w17ProjectionD11Device18_right_4 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 94 2343136 114534879 = (2552190, 136347117) := by decide +kernel
private theorem w17ProjectionD11Device18_right_5 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 68 2552190 136347117 = (2565532, 138036717) := by decide +kernel
private theorem w17ProjectionD11Device18_right_6 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 42 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem w17ProjectionD11Device18_right_7 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 26 16 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem w17ProjectionD11Device18_right_8 : pluckerChunk 144 40 40 16 184 24 20 cML_w17ProjectionD11Device18_right rIL_w17ProjectionD11Device18_right 425 16 0 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem w17ProjectionD11Device18_right : pluckerUGFast 144 40 40 16 184 24 = (2565532, 138036717) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device18_right root_w17ProjectionD11Device18_right cm_w17ProjectionD11Device18_right rl_w17ProjectionD11Device18_right
  rw [show 40 + 184 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_right_7]
  exact w17ProjectionD11Device18_right_8
private def cML_w17ProjectionD11Device18_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_w17ProjectionD11Device18_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_w17ProjectionD11Device18_left : cFastB 40 40 16 184 40 40 = 425 := by decide +kernel
private theorem root_w17ProjectionD11Device18_left : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_w17ProjectionD11Device18_left : buildCMid 40 40 16 184 (nmin (144 + 1) 40) 0 = cML_w17ProjectionD11Device18_left := by decide +kernel
private theorem rl_w17ProjectionD11Device18_left : buildRInf 16 425 200 1 = rIL_w17ProjectionD11Device18_left := by decide +kernel
private theorem w17ProjectionD11Device18_left_0 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 198 0 0 = (202069, 3806529) := by decide +kernel
private theorem w17ProjectionD11Device18_left_1 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 172 202069 3806529 = (1153253, 26655280) := by decide +kernel
private theorem w17ProjectionD11Device18_left_2 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 146 1153253 26655280 = (2026684, 66404574) := by decide +kernel
private theorem w17ProjectionD11Device18_left_3 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 120 2026684 66404574 = (2612815, 108189980) := by decide +kernel
private theorem w17ProjectionD11Device18_left_4 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 94 2612815 108189980 = (2911647, 137071883) := by decide +kernel
private theorem w17ProjectionD11Device18_left_5 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 68 2911647 137071883 = (2960713, 142924787) := by decide +kernel
private theorem w17ProjectionD11Device18_left_6 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 42 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem w17ProjectionD11Device18_left_7 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 26 16 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem w17ProjectionD11Device18_left_8 : pluckerChunk 144 40 40 16 184 16 20 cML_w17ProjectionD11Device18_left rIL_w17ProjectionD11Device18_left 425 16 0 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem w17ProjectionD11Device18_left : pluckerUGFast 144 40 40 16 184 16 = (2960713, 142924787) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device18_left root_w17ProjectionD11Device18_left cm_w17ProjectionD11Device18_left rl_w17ProjectionD11Device18_left
  rw [show 40 + 184 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device18_left_7]
  exact w17ProjectionD11Device18_left_8
theorem w17ProjectionD11Device18_ok : proved 2751 2900 w17ProjectionD11Device18 := by
  change skewCheck 2751 2900 25000000 16 ⟨105,144,40,40,16,24,382⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device18_count w17ProjectionD11Device18_rank w17ProjectionD11Device18_left w17ProjectionD11Device18_right (by decide +kernel)

def w17ProjectionD11Device19 : Device := ⟨⟨79,108,31,31,11,6,118⟩, 8500000, 11⟩
private theorem w17ProjectionD11Device19_count : triStatsFast 108 31 31 11 = (23562, 1448832, 455818) := by decide +kernel
private theorem w17ProjectionD11Device19_rank_0 : triRankChunk 79 31 31 11 70 39 0 = 235415 := by decide +kernel
private theorem w17ProjectionD11Device19_rank_1 : triRankChunk 79 31 31 11 39 0 235415 = 550961 := by decide +kernel
private theorem w17ProjectionD11Device19_rank : triRankFastB 79 108 31 31 11 = 550961 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device19_rank_0]
  exact w17ProjectionD11Device19_rank_1
private def cML_w17ProjectionD11Device19_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w17ProjectionD11Device19_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem cMF_w17ProjectionD11Device19_right : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_w17ProjectionD11Device19_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w17ProjectionD11Device19_right : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_w17ProjectionD11Device19_right := by decide +kernel
private theorem rl_w17ProjectionD11Device19_right : buildRInf 6 252 200 1 = rIL_w17ProjectionD11Device19_right := by decide +kernel
private theorem w17ProjectionD11Device19_right_0 : pluckerChunk 108 31 31 11 139 6 15 cML_w17ProjectionD11Device19_right rIL_w17ProjectionD11Device19_right 252 26 144 0 0 = (156833, 1388803) := by decide +kernel
private theorem w17ProjectionD11Device19_right_1 : pluckerChunk 108 31 31 11 139 6 15 cML_w17ProjectionD11Device19_right rIL_w17ProjectionD11Device19_right 252 26 118 156833 1388803 = (640066, 9850393) := by decide +kernel
private theorem w17ProjectionD11Device19_right_2 : pluckerChunk 108 31 31 11 139 6 15 cML_w17ProjectionD11Device19_right rIL_w17ProjectionD11Device19_right 252 26 92 640066 9850393 = (973516, 23743753) := by decide +kernel
private theorem w17ProjectionD11Device19_right_3 : pluckerChunk 108 31 31 11 139 6 15 cML_w17ProjectionD11Device19_right rIL_w17ProjectionD11Device19_right 252 26 66 973516 23743753 = (1136615, 34619510) := by decide +kernel
private theorem w17ProjectionD11Device19_right_4 : pluckerChunk 108 31 31 11 139 6 15 cML_w17ProjectionD11Device19_right rIL_w17ProjectionD11Device19_right 252 26 40 1136615 34619510 = (1158415, 36539877) := by decide +kernel
private theorem w17ProjectionD11Device19_right_5 : pluckerChunk 108 31 31 11 139 6 15 cML_w17ProjectionD11Device19_right rIL_w17ProjectionD11Device19_right 252 26 14 1158415 36539877 = (1158415, 36539877) := by decide +kernel
private theorem w17ProjectionD11Device19_right_6 : pluckerChunk 108 31 31 11 139 6 15 cML_w17ProjectionD11Device19_right rIL_w17ProjectionD11Device19_right 252 14 0 1158415 36539877 = (1158415, 36539877) := by decide +kernel
private theorem w17ProjectionD11Device19_right : pluckerUGFast 108 31 31 11 139 6 = (1158415, 36539877) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device19_right root_w17ProjectionD11Device19_right cm_w17ProjectionD11Device19_right rl_w17ProjectionD11Device19_right
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_right_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_right_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_right_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_right_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_right_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_right_5]
  exact w17ProjectionD11Device19_right_6
private def cML_w17ProjectionD11Device19_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w17ProjectionD11Device19_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w17ProjectionD11Device19_left : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_w17ProjectionD11Device19_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w17ProjectionD11Device19_left : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_w17ProjectionD11Device19_left := by decide +kernel
private theorem rl_w17ProjectionD11Device19_left : buildRInf 11 252 200 1 = rIL_w17ProjectionD11Device19_left := by decide +kernel
private theorem w17ProjectionD11Device19_left_0 : pluckerChunk 108 31 31 11 139 11 15 cML_w17ProjectionD11Device19_left rIL_w17ProjectionD11Device19_left 252 26 144 0 0 = (148203, 2053663) := by decide +kernel
private theorem w17ProjectionD11Device19_left_1 : pluckerChunk 108 31 31 11 139 11 15 cML_w17ProjectionD11Device19_left rIL_w17ProjectionD11Device19_left 252 26 118 148203 2053663 = (593919, 12442182) := by decide +kernel
private theorem w17ProjectionD11Device19_left_2 : pluckerChunk 108 31 31 11 139 11 15 cML_w17ProjectionD11Device19_left rIL_w17ProjectionD11Device19_left 252 26 92 593919 12442182 = (885301, 26448070) := by decide +kernel
private theorem w17ProjectionD11Device19_left_3 : pluckerChunk 108 31 31 11 139 11 15 cML_w17ProjectionD11Device19_left rIL_w17ProjectionD11Device19_left 252 26 66 885301 26448070 = (1006481, 35260635) := by decide +kernel
private theorem w17ProjectionD11Device19_left_4 : pluckerChunk 108 31 31 11 139 11 15 cML_w17ProjectionD11Device19_left rIL_w17ProjectionD11Device19_left 252 26 40 1006481 35260635 = (1012754, 35850298) := by decide +kernel
private theorem w17ProjectionD11Device19_left_5 : pluckerChunk 108 31 31 11 139 11 15 cML_w17ProjectionD11Device19_left rIL_w17ProjectionD11Device19_left 252 26 14 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem w17ProjectionD11Device19_left_6 : pluckerChunk 108 31 31 11 139 11 15 cML_w17ProjectionD11Device19_left rIL_w17ProjectionD11Device19_left 252 14 0 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem w17ProjectionD11Device19_left : pluckerUGFast 108 31 31 11 139 11 = (1012754, 35850298) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device19_left root_w17ProjectionD11Device19_left cm_w17ProjectionD11Device19_left rl_w17ProjectionD11Device19_left
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_left_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_left_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_left_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_left_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_left_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device19_left_5]
  exact w17ProjectionD11Device19_left_6
theorem w17ProjectionD11Device19_ok : proved 2751 2900 w17ProjectionD11Device19 := by
  change skewCheck 2751 2900 8500000 11 ⟨79,108,31,31,11,6,118⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device19_count w17ProjectionD11Device19_rank w17ProjectionD11Device19_left w17ProjectionD11Device19_right (by decide +kernel)

def w17ProjectionD11Device20 : Device := ⟨⟨81,111,32,32,11,14,322⟩, 8500000, 11⟩
private theorem w17ProjectionD11Device20_count : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel
private theorem w17ProjectionD11Device20_rank_0 : triRankChunk 81 32 32 11 70 42 0 = 238039 := by decide +kernel
private theorem w17ProjectionD11Device20_rank_1 : triRankChunk 81 32 32 11 42 0 238039 = 605285 := by decide +kernel
private theorem w17ProjectionD11Device20_rank : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device20_rank_0]
  exact w17ProjectionD11Device20_rank_1
private def cML_w17ProjectionD11Device20_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w17ProjectionD11Device20_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w17ProjectionD11Device20_right : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w17ProjectionD11Device20_right : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device20_right : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD11Device20_right := by decide +kernel
private theorem rl_w17ProjectionD11Device20_right : buildRInf 14 264 200 1 = rIL_w17ProjectionD11Device20_right := by decide +kernel
private theorem w17ProjectionD11Device20_right_0 : pluckerChunk 111 32 32 11 143 14 16 cML_w17ProjectionD11Device20_right rIL_w17ProjectionD11Device20_right 264 26 149 0 0 = (148203, 2498272) := by decide +kernel
private theorem w17ProjectionD11Device20_right_1 : pluckerChunk 111 32 32 11 143 14 16 cML_w17ProjectionD11Device20_right rIL_w17ProjectionD11Device20_right 264 26 123 148203 2498272 = (610610, 14502538) := by decide +kernel
private theorem w17ProjectionD11Device20_right_2 : pluckerChunk 111 32 32 11 143 14 16 cML_w17ProjectionD11Device20_right rIL_w17ProjectionD11Device20_right 264 26 97 610610 14502538 = (916396, 29958810) := by decide +kernel
private theorem w17ProjectionD11Device20_right_3 : pluckerChunk 111 32 32 11 143 14 16 cML_w17ProjectionD11Device20_right rIL_w17ProjectionD11Device20_right 264 26 71 916396 29958810 = (1043868, 39555100) := by decide +kernel
private theorem w17ProjectionD11Device20_right_4 : pluckerChunk 111 32 32 11 143 14 16 cML_w17ProjectionD11Device20_right rIL_w17ProjectionD11Device20_right 264 26 45 1043868 39555100 = (1050420, 40189182) := by decide +kernel
private theorem w17ProjectionD11Device20_right_5 : pluckerChunk 111 32 32 11 143 14 16 cML_w17ProjectionD11Device20_right rIL_w17ProjectionD11Device20_right 264 26 19 1050420 40189182 = (1050420, 40189182) := by decide +kernel
private theorem w17ProjectionD11Device20_right_6 : pluckerChunk 111 32 32 11 143 14 16 cML_w17ProjectionD11Device20_right rIL_w17ProjectionD11Device20_right 264 19 0 1050420 40189182 = (1050420, 40189182) := by decide +kernel
private theorem w17ProjectionD11Device20_right : pluckerUGFast 111 32 32 11 143 14 = (1050420, 40189182) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device20_right root_w17ProjectionD11Device20_right cm_w17ProjectionD11Device20_right rl_w17ProjectionD11Device20_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_right_5]
  exact w17ProjectionD11Device20_right_6
private def cML_w17ProjectionD11Device20_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w17ProjectionD11Device20_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w17ProjectionD11Device20_left : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w17ProjectionD11Device20_left : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device20_left : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD11Device20_left := by decide +kernel
private theorem rl_w17ProjectionD11Device20_left : buildRInf 11 264 200 1 = rIL_w17ProjectionD11Device20_left := by decide +kernel
private theorem w17ProjectionD11Device20_left_0 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device20_left rIL_w17ProjectionD11Device20_left 264 26 149 0 0 = (153381, 2125246) := by decide +kernel
private theorem w17ProjectionD11Device20_left_1 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device20_left rIL_w17ProjectionD11Device20_left 264 26 123 153381 2125246 = (636729, 13153888) := by decide +kernel
private theorem w17ProjectionD11Device20_left_2 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device20_left rIL_w17ProjectionD11Device20_left 264 26 97 636729 13153888 = (964771, 28683402) := by decide +kernel
private theorem w17ProjectionD11Device20_left_3 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device20_left rIL_w17ProjectionD11Device20_left 264 26 71 964771 28683402 = (1114365, 39499632) := by decide +kernel
private theorem w17ProjectionD11Device20_left_4 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device20_left rIL_w17ProjectionD11Device20_left 264 26 45 1114365 39499632 = (1127483, 40729140) := by decide +kernel
private theorem w17ProjectionD11Device20_left_5 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device20_left rIL_w17ProjectionD11Device20_left 264 26 19 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w17ProjectionD11Device20_left_6 : pluckerChunk 111 32 32 11 143 11 16 cML_w17ProjectionD11Device20_left rIL_w17ProjectionD11Device20_left 264 19 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w17ProjectionD11Device20_left : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device20_left root_w17ProjectionD11Device20_left cm_w17ProjectionD11Device20_left rl_w17ProjectionD11Device20_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device20_left_5]
  exact w17ProjectionD11Device20_left_6
theorem w17ProjectionD11Device20_ok : proved 2751 2900 w17ProjectionD11Device20 := by
  change skewCheck 2751 2900 8500000 11 ⟨81,111,32,32,11,14,322⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device20_count w17ProjectionD11Device20_rank w17ProjectionD11Device20_left w17ProjectionD11Device20_right (by decide +kernel)

def w17ProjectionD11Device21 : Device := ⟨⟨81,111,32,32,13,22,328⟩, 239, 3⟩
private theorem w17ProjectionD11Device21_count : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem w17ProjectionD11Device21_rank_0 : triRankChunk 81 32 32 13 70 42 0 = 252034 := by decide +kernel
private theorem w17ProjectionD11Device21_rank_1 : triRankChunk 81 32 32 13 42 0 252034 = 641164 := by decide +kernel
private theorem w17ProjectionD11Device21_rank : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device21_rank_0]
  exact w17ProjectionD11Device21_rank_1
private def cML_w17ProjectionD11Device21_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w17ProjectionD11Device21_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w17ProjectionD11Device21_right : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w17ProjectionD11Device21_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device21_right : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD11Device21_right := by decide +kernel
private theorem rl_w17ProjectionD11Device21_right : buildRInf 22 280 200 1 = rIL_w17ProjectionD11Device21_right := by decide +kernel
private theorem w17ProjectionD11Device21_right_0 : pluckerChunk 111 32 32 13 143 22 16 cML_w17ProjectionD11Device21_right rIL_w17ProjectionD11Device21_right 280 26 149 0 0 = (134638, 3345726) := by decide +kernel
private theorem w17ProjectionD11Device21_right_1 : pluckerChunk 111 32 32 13 143 22 16 cML_w17ProjectionD11Device21_right rIL_w17ProjectionD11Device21_right 280 26 123 134638 3345726 = (569300, 17946174) := by decide +kernel
private theorem w17ProjectionD11Device21_right_2 : pluckerChunk 111 32 32 13 143 22 16 cML_w17ProjectionD11Device21_right rIL_w17ProjectionD11Device21_right 280 26 97 569300 17946174 = (837750, 33511984) := by decide +kernel
private theorem w17ProjectionD11Device21_right_3 : pluckerChunk 111 32 32 13 143 22 16 cML_w17ProjectionD11Device21_right rIL_w17ProjectionD11Device21_right 280 26 71 837750 33511984 = (920084, 40232862) := by decide +kernel
private theorem w17ProjectionD11Device21_right_4 : pluckerChunk 111 32 32 13 143 22 16 cML_w17ProjectionD11Device21_right rIL_w17ProjectionD11Device21_right 280 26 45 920084 40232862 = (920445, 40270701) := by decide +kernel
private theorem w17ProjectionD11Device21_right_5 : pluckerChunk 111 32 32 13 143 22 16 cML_w17ProjectionD11Device21_right rIL_w17ProjectionD11Device21_right 280 26 19 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w17ProjectionD11Device21_right_6 : pluckerChunk 111 32 32 13 143 22 16 cML_w17ProjectionD11Device21_right rIL_w17ProjectionD11Device21_right 280 19 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w17ProjectionD11Device21_right : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device21_right root_w17ProjectionD11Device21_right cm_w17ProjectionD11Device21_right rl_w17ProjectionD11Device21_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_right_5]
  exact w17ProjectionD11Device21_right_6
private def cML_w17ProjectionD11Device21_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w17ProjectionD11Device21_left : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem cMF_w17ProjectionD11Device21_left : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w17ProjectionD11Device21_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device21_left : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD11Device21_left := by decide +kernel
private theorem rl_w17ProjectionD11Device21_left : buildRInf 3 280 200 1 = rIL_w17ProjectionD11Device21_left := by decide +kernel
private theorem w17ProjectionD11Device21_left_0 : pluckerChunk 111 32 32 13 143 3 16 cML_w17ProjectionD11Device21_left rIL_w17ProjectionD11Device21_left 280 26 149 0 0 = (167489, 978592) := by decide +kernel
private theorem w17ProjectionD11Device21_left_1 : pluckerChunk 111 32 32 13 143 3 16 cML_w17ProjectionD11Device21_left rIL_w17ProjectionD11Device21_left 280 26 123 167489 978592 = (750487, 8346028) := by decide +kernel
private theorem w17ProjectionD11Device21_left_2 : pluckerChunk 111 32 32 13 143 3 16 cML_w17ProjectionD11Device21_left rIL_w17ProjectionD11Device21_left 280 26 97 750487 8346028 = (1188286, 23635389) := by decide +kernel
private theorem w17ProjectionD11Device21_left_3 : pluckerChunk 111 32 32 13 143 3 16 cML_w17ProjectionD11Device21_left rIL_w17ProjectionD11Device21_left 280 26 71 1188286 23635389 = (1436820, 38598051) := by decide +kernel
private theorem w17ProjectionD11Device21_left_4 : pluckerChunk 111 32 32 13 143 3 16 cML_w17ProjectionD11Device21_left rIL_w17ProjectionD11Device21_left 280 26 45 1436820 38598051 = (1505870, 44339465) := by decide +kernel
private theorem w17ProjectionD11Device21_left_5 : pluckerChunk 111 32 32 13 143 3 16 cML_w17ProjectionD11Device21_left rIL_w17ProjectionD11Device21_left 280 26 19 1505870 44339465 = (1506334, 44387958) := by decide +kernel
private theorem w17ProjectionD11Device21_left_6 : pluckerChunk 111 32 32 13 143 3 16 cML_w17ProjectionD11Device21_left rIL_w17ProjectionD11Device21_left 280 19 0 1506334 44387958 = (1506334, 44387958) := by decide +kernel
private theorem w17ProjectionD11Device21_left : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device21_left root_w17ProjectionD11Device21_left cm_w17ProjectionD11Device21_left rl_w17ProjectionD11Device21_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device21_left_5]
  exact w17ProjectionD11Device21_left_6
theorem w17ProjectionD11Device21_ok : proved 2751 2900 w17ProjectionD11Device21 := by
  change skewCheck 2751 2900 239 3 ⟨81,111,32,32,13,22,328⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device21_count w17ProjectionD11Device21_rank w17ProjectionD11Device21_left w17ProjectionD11Device21_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device22 : Device := ⟨⟨75,102,32,32,14,9,87⟩, 179, 2⟩
private theorem w17ProjectionD11Device22_count : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := by decide +kernel
private theorem w17ProjectionD11Device22_rank_0 : triRankChunk 75 32 32 14 70 33 0 = 291514 := by decide +kernel
private theorem w17ProjectionD11Device22_rank_1 : triRankChunk 75 32 32 14 33 0 291514 = 545544 := by decide +kernel
private theorem w17ProjectionD11Device22_rank : triRankFastB 75 102 32 32 14 = 545544 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device22_rank_0]
  exact w17ProjectionD11Device22_rank_1
private def cML_w17ProjectionD11Device22_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD11Device22_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem cMF_w17ProjectionD11Device22_right : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD11Device22_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device22_right : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_w17ProjectionD11Device22_right := by decide +kernel
private theorem rl_w17ProjectionD11Device22_right : buildRInf 9 285 200 1 = rIL_w17ProjectionD11Device22_right := by decide +kernel
private theorem w17ProjectionD11Device22_right_0 : pluckerChunk 102 32 32 14 134 9 16 cML_w17ProjectionD11Device22_right rIL_w17ProjectionD11Device22_right 285 26 140 0 0 = (141554, 1677136) := by decide +kernel
private theorem w17ProjectionD11Device22_right_1 : pluckerChunk 102 32 32 14 134 9 16 cML_w17ProjectionD11Device22_right rIL_w17ProjectionD11Device22_right 285 26 114 141554 1677136 = (615753, 11177240) := by decide +kernel
private theorem w17ProjectionD11Device22_right_2 : pluckerChunk 102 32 32 14 134 9 16 cML_w17ProjectionD11Device22_right rIL_w17ProjectionD11Device22_right 285 26 88 615753 11177240 = (925348, 24834390) := by decide +kernel
private theorem w17ProjectionD11Device22_right_3 : pluckerChunk 102 32 32 14 134 9 16 cML_w17ProjectionD11Device22_right rIL_w17ProjectionD11Device22_right 285 26 62 925348 24834390 = (1043198, 32892136) := by decide +kernel
private theorem w17ProjectionD11Device22_right_4 : pluckerChunk 102 32 32 14 134 9 16 cML_w17ProjectionD11Device22_right rIL_w17ProjectionD11Device22_right 285 26 36 1043198 32892136 = (1047398, 33268212) := by decide +kernel
private theorem w17ProjectionD11Device22_right_5 : pluckerChunk 102 32 32 14 134 9 16 cML_w17ProjectionD11Device22_right rIL_w17ProjectionD11Device22_right 285 26 10 1047398 33268212 = (1047398, 33268212) := by decide +kernel
private theorem w17ProjectionD11Device22_right_6 : pluckerChunk 102 32 32 14 134 9 16 cML_w17ProjectionD11Device22_right rIL_w17ProjectionD11Device22_right 285 10 0 1047398 33268212 = (1047398, 33268212) := by decide +kernel
private theorem w17ProjectionD11Device22_right : pluckerUGFast 102 32 32 14 134 9 = (1047398, 33268212) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device22_right root_w17ProjectionD11Device22_right cm_w17ProjectionD11Device22_right rl_w17ProjectionD11Device22_right
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_right_5]
  exact w17ProjectionD11Device22_right_6
private def cML_w17ProjectionD11Device22_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD11Device22_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_w17ProjectionD11Device22_left : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD11Device22_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device22_left : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_w17ProjectionD11Device22_left := by decide +kernel
private theorem rl_w17ProjectionD11Device22_left : buildRInf 2 285 200 1 = rIL_w17ProjectionD11Device22_left := by decide +kernel
private theorem w17ProjectionD11Device22_left_0 : pluckerChunk 102 32 32 14 134 2 16 cML_w17ProjectionD11Device22_left rIL_w17ProjectionD11Device22_left 285 26 140 0 0 = (153657, 744519) := by decide +kernel
private theorem w17ProjectionD11Device22_left_1 : pluckerChunk 102 32 32 14 134 2 16 cML_w17ProjectionD11Device22_left rIL_w17ProjectionD11Device22_left 285 26 114 153657 744519 = (693254, 6712067) := by decide +kernel
private theorem w17ProjectionD11Device22_left_2 : pluckerChunk 102 32 32 14 134 2 16 cML_w17ProjectionD11Device22_left rIL_w17ProjectionD11Device22_left 285 26 88 693254 6712067 = (1089365, 19558351) := by decide +kernel
private theorem w17ProjectionD11Device22_left_3 : pluckerChunk 102 32 32 14 134 2 16 cML_w17ProjectionD11Device22_left rIL_w17ProjectionD11Device22_left 285 26 62 1089365 19558351 = (1292922, 31233049) := by decide +kernel
private theorem w17ProjectionD11Device22_left_4 : pluckerChunk 102 32 32 14 134 2 16 cML_w17ProjectionD11Device22_left rIL_w17ProjectionD11Device22_left 285 26 36 1292922 31233049 = (1330661, 34213394) := by decide +kernel
private theorem w17ProjectionD11Device22_left_5 : pluckerChunk 102 32 32 14 134 2 16 cML_w17ProjectionD11Device22_left rIL_w17ProjectionD11Device22_left 285 26 10 1330661 34213394 = (1330661, 34213394) := by decide +kernel
private theorem w17ProjectionD11Device22_left_6 : pluckerChunk 102 32 32 14 134 2 16 cML_w17ProjectionD11Device22_left rIL_w17ProjectionD11Device22_left 285 10 0 1330661 34213394 = (1330661, 34213394) := by decide +kernel
private theorem w17ProjectionD11Device22_left : pluckerUGFast 102 32 32 14 134 2 = (1330661, 34213394) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device22_left root_w17ProjectionD11Device22_left cm_w17ProjectionD11Device22_left rl_w17ProjectionD11Device22_left
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device22_left_5]
  exact w17ProjectionD11Device22_left_6
theorem w17ProjectionD11Device22_ok : proved 2751 2900 w17ProjectionD11Device22 := by
  change skewCheck 2751 2900 179 2 ⟨75,102,32,32,14,9,87⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device22_count w17ProjectionD11Device22_rank w17ProjectionD11Device22_left w17ProjectionD11Device22_right (by decide +kernel)

def w17ProjectionD11Device23 : Device := ⟨⟨60,82,25,25,10,5,86⟩, 179, 2⟩
private theorem w17ProjectionD11Device23_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w17ProjectionD11Device23_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w17ProjectionD11Device23_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w17ProjectionD11Device23_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device23_rank_0]
  exact w17ProjectionD11Device23_rank_1
private def cML_w17ProjectionD11Device23_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device23_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_w17ProjectionD11Device23_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device23_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device23_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device23_right := by decide +kernel
private theorem rl_w17ProjectionD11Device23_right : buildRInf 5 176 200 1 = rIL_w17ProjectionD11Device23_right := by decide +kernel
private theorem w17ProjectionD11Device23_right_0 : pluckerChunk 82 25 25 10 107 5 13 cML_w17ProjectionD11Device23_right rIL_w17ProjectionD11Device23_right 176 26 106 0 0 = (112995, 892632) := by decide +kernel
private theorem w17ProjectionD11Device23_right_1 : pluckerChunk 82 25 25 10 107 5 13 cML_w17ProjectionD11Device23_right rIL_w17ProjectionD11Device23_right 176 26 80 112995 892632 = (339108, 5441033) := by decide +kernel
private theorem w17ProjectionD11Device23_right_2 : pluckerChunk 82 25 25 10 107 5 13 cML_w17ProjectionD11Device23_right rIL_w17ProjectionD11Device23_right 176 26 54 339108 5441033 = (446956, 10265592) := by decide +kernel
private theorem w17ProjectionD11Device23_right_3 : pluckerChunk 82 25 25 10 107 5 13 cML_w17ProjectionD11Device23_right rIL_w17ProjectionD11Device23_right 176 26 28 446956 10265592 = (458704, 11032583) := by decide +kernel
private theorem w17ProjectionD11Device23_right_4 : pluckerChunk 82 25 25 10 107 5 13 cML_w17ProjectionD11Device23_right rIL_w17ProjectionD11Device23_right 176 26 2 458704 11032583 = (458704, 11032583) := by decide +kernel
private theorem w17ProjectionD11Device23_right_5 : pluckerChunk 82 25 25 10 107 5 13 cML_w17ProjectionD11Device23_right rIL_w17ProjectionD11Device23_right 176 2 0 458704 11032583 = (458704, 11032583) := by decide +kernel
private theorem w17ProjectionD11Device23_right : pluckerUGFast 82 25 25 10 107 5 = (458704, 11032583) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device23_right root_w17ProjectionD11Device23_right cm_w17ProjectionD11Device23_right rl_w17ProjectionD11Device23_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_right_4]
  exact w17ProjectionD11Device23_right_5
private def cML_w17ProjectionD11Device23_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device23_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w17ProjectionD11Device23_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device23_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device23_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device23_left := by decide +kernel
private theorem rl_w17ProjectionD11Device23_left : buildRInf 2 176 200 1 = rIL_w17ProjectionD11Device23_left := by decide +kernel
private theorem w17ProjectionD11Device23_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device23_left rIL_w17ProjectionD11Device23_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w17ProjectionD11Device23_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device23_left rIL_w17ProjectionD11Device23_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w17ProjectionD11Device23_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device23_left rIL_w17ProjectionD11Device23_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w17ProjectionD11Device23_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device23_left rIL_w17ProjectionD11Device23_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device23_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device23_left rIL_w17ProjectionD11Device23_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device23_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device23_left rIL_w17ProjectionD11Device23_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device23_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device23_left root_w17ProjectionD11Device23_left cm_w17ProjectionD11Device23_left rl_w17ProjectionD11Device23_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device23_left_4]
  exact w17ProjectionD11Device23_left_5
theorem w17ProjectionD11Device23_ok : proved 2751 2900 w17ProjectionD11Device23 := by
  change skewCheck 2751 2900 179 2 ⟨60,82,25,25,10,5,86⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device23_count w17ProjectionD11Device23_rank w17ProjectionD11Device23_left w17ProjectionD11Device23_right (by decide +kernel)

def w17ProjectionD11Device24 : Device := ⟨⟨49,67,20,20,8,1,61⟩, 119, 1⟩
private theorem w17ProjectionD11Device24_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem w17ProjectionD11Device24_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem w17ProjectionD11Device24_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device24_rank_0
private def cML_w17ProjectionD11Device24_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w17ProjectionD11Device24_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w17ProjectionD11Device24_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w17ProjectionD11Device24_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device24_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w17ProjectionD11Device24_right := by decide +kernel
private theorem rl_w17ProjectionD11Device24_right : buildRInf 1 117 200 1 = rIL_w17ProjectionD11Device24_right := by decide +kernel
private theorem w17ProjectionD11Device24_right_0 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_right rIL_w17ProjectionD11Device24_right 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem w17ProjectionD11Device24_right_1 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_right rIL_w17ProjectionD11Device24_right 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem w17ProjectionD11Device24_right_2 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_right rIL_w17ProjectionD11Device24_right 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem w17ProjectionD11Device24_right_3 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_right rIL_w17ProjectionD11Device24_right 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem w17ProjectionD11Device24_right_4 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_right rIL_w17ProjectionD11Device24_right 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
private theorem w17ProjectionD11Device24_right : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device24_right root_w17ProjectionD11Device24_right cm_w17ProjectionD11Device24_right rl_w17ProjectionD11Device24_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_right_3]
  exact w17ProjectionD11Device24_right_4
private def cML_w17ProjectionD11Device24_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w17ProjectionD11Device24_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w17ProjectionD11Device24_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w17ProjectionD11Device24_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device24_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w17ProjectionD11Device24_left := by decide +kernel
private theorem rl_w17ProjectionD11Device24_left : buildRInf 1 117 200 1 = rIL_w17ProjectionD11Device24_left := by decide +kernel
private theorem w17ProjectionD11Device24_left_0 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_left rIL_w17ProjectionD11Device24_left 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem w17ProjectionD11Device24_left_1 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_left rIL_w17ProjectionD11Device24_left 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem w17ProjectionD11Device24_left_2 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_left rIL_w17ProjectionD11Device24_left 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem w17ProjectionD11Device24_left_3 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_left rIL_w17ProjectionD11Device24_left 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem w17ProjectionD11Device24_left_4 : pluckerChunk 67 20 20 8 87 1 10 cML_w17ProjectionD11Device24_left rIL_w17ProjectionD11Device24_left 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
private theorem w17ProjectionD11Device24_left : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device24_left root_w17ProjectionD11Device24_left cm_w17ProjectionD11Device24_left rl_w17ProjectionD11Device24_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device24_left_3]
  exact w17ProjectionD11Device24_left_4
theorem w17ProjectionD11Device24_ok : proved 2751 2900 w17ProjectionD11Device24 := by
  change skewCheck 2751 2900 119 1 ⟨49,67,20,20,8,1,61⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device24_count w17ProjectionD11Device24_rank w17ProjectionD11Device24_left w17ProjectionD11Device24_right (by decide +kernel)

def w17ProjectionD11Device25 : Device := ⟨⟨78,107,31,31,12,21,400⟩, 239, 3⟩
private theorem w17ProjectionD11Device25_count : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel
private theorem w17ProjectionD11Device25_rank_0 : triRankChunk 78 31 31 12 70 38 0 = 242683 := by decide +kernel
private theorem w17ProjectionD11Device25_rank_1 : triRankChunk 78 31 31 12 38 0 242683 = 551563 := by decide +kernel
private theorem w17ProjectionD11Device25_rank : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device25_rank_0]
  exact w17ProjectionD11Device25_rank_1
private def cML_w17ProjectionD11Device25_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w17ProjectionD11Device25_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_w17ProjectionD11Device25_right : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w17ProjectionD11Device25_right : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device25_right : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w17ProjectionD11Device25_right := by decide +kernel
private theorem rl_w17ProjectionD11Device25_right : buildRInf 21 260 200 1 = rIL_w17ProjectionD11Device25_right := by decide +kernel
private theorem w17ProjectionD11Device25_right_0 : pluckerChunk 107 31 31 12 138 21 16 cML_w17ProjectionD11Device25_right rIL_w17ProjectionD11Device25_right 260 26 143 0 0 = (129451, 3087566) := by decide +kernel
private theorem w17ProjectionD11Device25_right_1 : pluckerChunk 107 31 31 12 138 21 16 cML_w17ProjectionD11Device25_right rIL_w17ProjectionD11Device25_right 260 26 117 129451 3087566 = (516359, 15936841) := by decide +kernel
private theorem w17ProjectionD11Device25_right_2 : pluckerChunk 107 31 31 12 138 21 16 cML_w17ProjectionD11Device25_right rIL_w17ProjectionD11Device25_right 260 26 91 516359 15936841 = (742195, 28994925) := by decide +kernel
private theorem w17ProjectionD11Device25_right_3 : pluckerChunk 107 31 31 12 138 21 16 cML_w17ProjectionD11Device25_right rIL_w17ProjectionD11Device25_right 260 26 65 742195 28994925 = (798832, 33566237) := by decide +kernel
private theorem w17ProjectionD11Device25_right_4 : pluckerChunk 107 31 31 12 138 21 16 cML_w17ProjectionD11Device25_right rIL_w17ProjectionD11Device25_right 260 26 39 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w17ProjectionD11Device25_right_5 : pluckerChunk 107 31 31 12 138 21 16 cML_w17ProjectionD11Device25_right rIL_w17ProjectionD11Device25_right 260 26 13 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w17ProjectionD11Device25_right_6 : pluckerChunk 107 31 31 12 138 21 16 cML_w17ProjectionD11Device25_right rIL_w17ProjectionD11Device25_right 260 13 0 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w17ProjectionD11Device25_right : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device25_right root_w17ProjectionD11Device25_right cm_w17ProjectionD11Device25_right rl_w17ProjectionD11Device25_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_right_5]
  exact w17ProjectionD11Device25_right_6
private def cML_w17ProjectionD11Device25_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w17ProjectionD11Device25_left : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254]
private theorem cMF_w17ProjectionD11Device25_left : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w17ProjectionD11Device25_left : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device25_left : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w17ProjectionD11Device25_left := by decide +kernel
private theorem rl_w17ProjectionD11Device25_left : buildRInf 3 260 200 1 = rIL_w17ProjectionD11Device25_left := by decide +kernel
private theorem w17ProjectionD11Device25_left_0 : pluckerChunk 107 31 31 12 138 3 16 cML_w17ProjectionD11Device25_left rIL_w17ProjectionD11Device25_left 260 26 143 0 0 = (160573, 938384) := by decide +kernel
private theorem w17ProjectionD11Device25_left_1 : pluckerChunk 107 31 31 12 138 3 16 cML_w17ProjectionD11Device25_left rIL_w17ProjectionD11Device25_left 260 26 117 160573 938384 = (680469, 7828553) := by decide +kernel
private theorem w17ProjectionD11Device25_left_2 : pluckerChunk 107 31 31 12 138 3 16 cML_w17ProjectionD11Device25_left rIL_w17ProjectionD11Device25_left 260 26 91 680469 7828553 = (1054868, 21348606) := by decide +kernel
private theorem w17ProjectionD11Device25_left_3 : pluckerChunk 107 31 31 12 138 3 16 cML_w17ProjectionD11Device25_left rIL_w17ProjectionD11Device25_left 260 26 65 1054868 21348606 = (1253508, 33509846) := by decide +kernel
private theorem w17ProjectionD11Device25_left_4 : pluckerChunk 107 31 31 12 138 3 16 cML_w17ProjectionD11Device25_left rIL_w17ProjectionD11Device25_left 260 26 39 1253508 33509846 = (1294323, 36906598) := by decide +kernel
private theorem w17ProjectionD11Device25_left_5 : pluckerChunk 107 31 31 12 138 3 16 cML_w17ProjectionD11Device25_left rIL_w17ProjectionD11Device25_left 260 26 13 1294323 36906598 = (1294323, 36906598) := by decide +kernel
private theorem w17ProjectionD11Device25_left_6 : pluckerChunk 107 31 31 12 138 3 16 cML_w17ProjectionD11Device25_left rIL_w17ProjectionD11Device25_left 260 13 0 1294323 36906598 = (1294323, 36906598) := by decide +kernel
private theorem w17ProjectionD11Device25_left : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device25_left root_w17ProjectionD11Device25_left cm_w17ProjectionD11Device25_left rl_w17ProjectionD11Device25_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device25_left_5]
  exact w17ProjectionD11Device25_left_6
theorem w17ProjectionD11Device25_ok : proved 2751 2900 w17ProjectionD11Device25 := by
  change skewCheck 2751 2900 239 3 ⟨78,107,31,31,12,21,400⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device25_count w17ProjectionD11Device25_rank w17ProjectionD11Device25_left w17ProjectionD11Device25_right (by decide +kernel)

def w17ProjectionD11Device26 : Device := ⟨⟨55,75,23,23,9,2,63⟩, 119, 1⟩
private theorem w17ProjectionD11Device26_count : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem w17ProjectionD11Device26_rank_0 : triRankChunk 55 23 23 9 70 6 0 = 154051 := by decide +kernel
private theorem w17ProjectionD11Device26_rank_1 : triRankChunk 55 23 23 9 6 0 154051 = 156921 := by decide +kernel
private theorem w17ProjectionD11Device26_rank : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device26_rank_0]
  exact w17ProjectionD11Device26_rank_1
private def cML_w17ProjectionD11Device26_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w17ProjectionD11Device26_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_w17ProjectionD11Device26_right : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w17ProjectionD11Device26_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device26_right : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w17ProjectionD11Device26_right := by decide +kernel
private theorem rl_w17ProjectionD11Device26_right : buildRInf 2 150 200 1 = rIL_w17ProjectionD11Device26_right := by decide +kernel
private theorem w17ProjectionD11Device26_right_0 : pluckerChunk 75 23 23 9 98 2 12 cML_w17ProjectionD11Device26_right rIL_w17ProjectionD11Device26_right 150 26 95 0 0 = (103110, 518550) := by decide +kernel
private theorem w17ProjectionD11Device26_right_1 : pluckerChunk 75 23 23 9 98 2 12 cML_w17ProjectionD11Device26_right rIL_w17ProjectionD11Device26_right 150 26 69 103110 518550 = (283526, 3618501) := by decide +kernel
private theorem w17ProjectionD11Device26_right_2 : pluckerChunk 75 23 23 9 98 2 12 cML_w17ProjectionD11Device26_right rIL_w17ProjectionD11Device26_right 150 26 43 283526 3618501 = (363878, 6926871) := by decide +kernel
private theorem w17ProjectionD11Device26_right_3 : pluckerChunk 75 23 23 9 98 2 12 cML_w17ProjectionD11Device26_right rIL_w17ProjectionD11Device26_right 150 26 17 363878 6926871 = (370174, 7311187) := by decide +kernel
private theorem w17ProjectionD11Device26_right_4 : pluckerChunk 75 23 23 9 98 2 12 cML_w17ProjectionD11Device26_right rIL_w17ProjectionD11Device26_right 150 17 0 370174 7311187 = (370174, 7311187) := by decide +kernel
private theorem w17ProjectionD11Device26_right : pluckerUGFast 75 23 23 9 98 2 = (370174, 7311187) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device26_right root_w17ProjectionD11Device26_right cm_w17ProjectionD11Device26_right rl_w17ProjectionD11Device26_right
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_right_3]
  exact w17ProjectionD11Device26_right_4
private def cML_w17ProjectionD11Device26_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w17ProjectionD11Device26_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_w17ProjectionD11Device26_left : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w17ProjectionD11Device26_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device26_left : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w17ProjectionD11Device26_left := by decide +kernel
private theorem rl_w17ProjectionD11Device26_left : buildRInf 1 150 200 1 = rIL_w17ProjectionD11Device26_left := by decide +kernel
private theorem w17ProjectionD11Device26_left_0 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device26_left rIL_w17ProjectionD11Device26_left 150 26 95 0 0 = (104836, 418710) := by decide +kernel
private theorem w17ProjectionD11Device26_left_1 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device26_left rIL_w17ProjectionD11Device26_left 150 26 69 104836 418710 = (292929, 3298373) := by decide +kernel
private theorem w17ProjectionD11Device26_left_2 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device26_left rIL_w17ProjectionD11Device26_left 150 26 43 292929 3298373 = (381838, 6779830) := by decide +kernel
private theorem w17ProjectionD11Device26_left_3 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device26_left rIL_w17ProjectionD11Device26_left 150 26 17 381838 6779830 = (391291, 7339971) := by decide +kernel
private theorem w17ProjectionD11Device26_left_4 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device26_left rIL_w17ProjectionD11Device26_left 150 17 0 391291 7339971 = (391291, 7339971) := by decide +kernel
private theorem w17ProjectionD11Device26_left : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device26_left root_w17ProjectionD11Device26_left cm_w17ProjectionD11Device26_left rl_w17ProjectionD11Device26_left
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device26_left_3]
  exact w17ProjectionD11Device26_left_4
theorem w17ProjectionD11Device26_ok : proved 2751 2900 w17ProjectionD11Device26 := by
  change skewCheck 2751 2900 119 1 ⟨55,75,23,23,9,2,63⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device26_count w17ProjectionD11Device26_rank w17ProjectionD11Device26_left w17ProjectionD11Device26_right (by decide +kernel)

def w17ProjectionD11Device27 : Device := ⟨⟨60,82,25,25,10,11,255⟩, 179, 2⟩
private theorem w17ProjectionD11Device27_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w17ProjectionD11Device27_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w17ProjectionD11Device27_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w17ProjectionD11Device27_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device27_rank_0]
  exact w17ProjectionD11Device27_rank_1
private def cML_w17ProjectionD11Device27_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device27_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w17ProjectionD11Device27_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device27_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device27_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device27_right := by decide +kernel
private theorem rl_w17ProjectionD11Device27_right : buildRInf 11 176 200 1 = rIL_w17ProjectionD11Device27_right := by decide +kernel
private theorem w17ProjectionD11Device27_right_0 : pluckerChunk 82 25 25 10 107 11 13 cML_w17ProjectionD11Device27_right rIL_w17ProjectionD11Device27_right 176 26 106 0 0 = (102699, 1427928) := by decide +kernel
private theorem w17ProjectionD11Device27_right_1 : pluckerChunk 82 25 25 10 107 11 13 cML_w17ProjectionD11Device27_right rIL_w17ProjectionD11Device27_right 176 26 80 102699 1427928 = (296086, 6671313) := by decide +kernel
private theorem w17ProjectionD11Device27_right_2 : pluckerChunk 82 25 25 10 107 11 13 cML_w17ProjectionD11Device27_right rIL_w17ProjectionD11Device27_right 176 26 54 296086 6671313 = (370648, 10498808) := by decide +kernel
private theorem w17ProjectionD11Device27_right_3 : pluckerChunk 82 25 25 10 107 11 13 cML_w17ProjectionD11Device27_right rIL_w17ProjectionD11Device27_right 176 26 28 370648 10498808 = (372617, 10640521) := by decide +kernel
private theorem w17ProjectionD11Device27_right_4 : pluckerChunk 82 25 25 10 107 11 13 cML_w17ProjectionD11Device27_right rIL_w17ProjectionD11Device27_right 176 26 2 372617 10640521 = (372617, 10640521) := by decide +kernel
private theorem w17ProjectionD11Device27_right_5 : pluckerChunk 82 25 25 10 107 11 13 cML_w17ProjectionD11Device27_right rIL_w17ProjectionD11Device27_right 176 2 0 372617 10640521 = (372617, 10640521) := by decide +kernel
private theorem w17ProjectionD11Device27_right : pluckerUGFast 82 25 25 10 107 11 = (372617, 10640521) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device27_right root_w17ProjectionD11Device27_right cm_w17ProjectionD11Device27_right rl_w17ProjectionD11Device27_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_right_4]
  exact w17ProjectionD11Device27_right_5
private def cML_w17ProjectionD11Device27_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device27_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w17ProjectionD11Device27_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device27_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device27_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device27_left := by decide +kernel
private theorem rl_w17ProjectionD11Device27_left : buildRInf 2 176 200 1 = rIL_w17ProjectionD11Device27_left := by decide +kernel
private theorem w17ProjectionD11Device27_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device27_left rIL_w17ProjectionD11Device27_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w17ProjectionD11Device27_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device27_left rIL_w17ProjectionD11Device27_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w17ProjectionD11Device27_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device27_left rIL_w17ProjectionD11Device27_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w17ProjectionD11Device27_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device27_left rIL_w17ProjectionD11Device27_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device27_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device27_left rIL_w17ProjectionD11Device27_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device27_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device27_left rIL_w17ProjectionD11Device27_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device27_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device27_left root_w17ProjectionD11Device27_left cm_w17ProjectionD11Device27_left rl_w17ProjectionD11Device27_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device27_left_4]
  exact w17ProjectionD11Device27_left_5
theorem w17ProjectionD11Device27_ok : proved 2751 2900 w17ProjectionD11Device27 := by
  change skewCheck 2751 2900 179 2 ⟨60,82,25,25,10,11,255⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device27_count w17ProjectionD11Device27_rank w17ProjectionD11Device27_left w17ProjectionD11Device27_right (by decide +kernel)

def w17ProjectionD11Device28 : Device := ⟨⟨60,82,25,25,10,8,135⟩, 179, 2⟩
private theorem w17ProjectionD11Device28_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w17ProjectionD11Device28_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w17ProjectionD11Device28_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w17ProjectionD11Device28_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device28_rank_0]
  exact w17ProjectionD11Device28_rank_1
private def cML_w17ProjectionD11Device28_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device28_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w17ProjectionD11Device28_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device28_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device28_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device28_right := by decide +kernel
private theorem rl_w17ProjectionD11Device28_right : buildRInf 8 176 200 1 = rIL_w17ProjectionD11Device28_right := by decide +kernel
private theorem w17ProjectionD11Device28_right_0 : pluckerChunk 82 25 25 10 107 8 13 cML_w17ProjectionD11Device28_right rIL_w17ProjectionD11Device28_right 176 26 106 0 0 = (107847, 1175724) := by decide +kernel
private theorem w17ProjectionD11Device28_right_1 : pluckerChunk 82 25 25 10 107 8 13 cML_w17ProjectionD11Device28_right rIL_w17ProjectionD11Device28_right 176 26 80 107847 1175724 = (316372, 6153765) := by decide +kernel
private theorem w17ProjectionD11Device28_right_2 : pluckerChunk 82 25 25 10 107 8 13 cML_w17ProjectionD11Device28_right rIL_w17ProjectionD11Device28_right 176 26 54 316372 6153765 = (406036, 10495259) := by decide +kernel
private theorem w17ProjectionD11Device28_right_3 : pluckerChunk 82 25 25 10 107 8 13 cML_w17ProjectionD11Device28_right rIL_w17ProjectionD11Device28_right 176 26 28 406036 10495259 = (411238, 10853086) := by decide +kernel
private theorem w17ProjectionD11Device28_right_4 : pluckerChunk 82 25 25 10 107 8 13 cML_w17ProjectionD11Device28_right rIL_w17ProjectionD11Device28_right 176 26 2 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem w17ProjectionD11Device28_right_5 : pluckerChunk 82 25 25 10 107 8 13 cML_w17ProjectionD11Device28_right rIL_w17ProjectionD11Device28_right 176 2 0 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem w17ProjectionD11Device28_right : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device28_right root_w17ProjectionD11Device28_right cm_w17ProjectionD11Device28_right rl_w17ProjectionD11Device28_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_right_4]
  exact w17ProjectionD11Device28_right_5
private def cML_w17ProjectionD11Device28_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device28_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w17ProjectionD11Device28_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device28_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device28_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device28_left := by decide +kernel
private theorem rl_w17ProjectionD11Device28_left : buildRInf 2 176 200 1 = rIL_w17ProjectionD11Device28_left := by decide +kernel
private theorem w17ProjectionD11Device28_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device28_left rIL_w17ProjectionD11Device28_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w17ProjectionD11Device28_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device28_left rIL_w17ProjectionD11Device28_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w17ProjectionD11Device28_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device28_left rIL_w17ProjectionD11Device28_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w17ProjectionD11Device28_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device28_left rIL_w17ProjectionD11Device28_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device28_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device28_left rIL_w17ProjectionD11Device28_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device28_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w17ProjectionD11Device28_left rIL_w17ProjectionD11Device28_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w17ProjectionD11Device28_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device28_left root_w17ProjectionD11Device28_left cm_w17ProjectionD11Device28_left rl_w17ProjectionD11Device28_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device28_left_4]
  exact w17ProjectionD11Device28_left_5
theorem w17ProjectionD11Device28_ok : proved 2751 2900 w17ProjectionD11Device28 := by
  change skewCheck 2751 2900 179 2 ⟨60,82,25,25,10,8,135⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device28_count w17ProjectionD11Device28_rank w17ProjectionD11Device28_left w17ProjectionD11Device28_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device29 : Device := ⟨⟨79,108,32,32,13,22,203⟩, 269, 2⟩
private theorem w17ProjectionD11Device29_count : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem w17ProjectionD11Device29_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem w17ProjectionD11Device29_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem w17ProjectionD11Device29_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device29_rank_0]
  exact w17ProjectionD11Device29_rank_1
private def cML_w17ProjectionD11Device29_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w17ProjectionD11Device29_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w17ProjectionD11Device29_right : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w17ProjectionD11Device29_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device29_right : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w17ProjectionD11Device29_right := by decide +kernel
private theorem rl_w17ProjectionD11Device29_right : buildRInf 22 280 200 1 = rIL_w17ProjectionD11Device29_right := by decide +kernel
private theorem w17ProjectionD11Device29_right_0 : pluckerChunk 108 32 32 13 140 22 16 cML_w17ProjectionD11Device29_right rIL_w17ProjectionD11Device29_right 280 26 146 0 0 = (129451, 3217017) := by decide +kernel
private theorem w17ProjectionD11Device29_right_1 : pluckerChunk 108 32 32 13 140 22 16 cML_w17ProjectionD11Device29_right rIL_w17ProjectionD11Device29_right 280 26 120 129451 3217017 = (543155, 17102574) := by decide +kernel
private theorem w17ProjectionD11Device29_right_2 : pluckerChunk 108 32 32 13 140 22 16 cML_w17ProjectionD11Device29_right rIL_w17ProjectionD11Device29_right 280 26 94 543155 17102574 = (789765, 31377094) := by decide +kernel
private theorem w17ProjectionD11Device29_right_3 : pluckerChunk 108 32 32 13 140 22 16 cML_w17ProjectionD11Device29_right rIL_w17ProjectionD11Device29_right 280 26 68 789765 31377094 = (853656, 36548022) := by decide +kernel
private theorem w17ProjectionD11Device29_right_4 : pluckerChunk 108 32 32 13 140 22 16 cML_w17ProjectionD11Device29_right rIL_w17ProjectionD11Device29_right 280 26 42 853656 36548022 = (853665, 36548981) := by decide +kernel
private theorem w17ProjectionD11Device29_right_5 : pluckerChunk 108 32 32 13 140 22 16 cML_w17ProjectionD11Device29_right rIL_w17ProjectionD11Device29_right 280 26 16 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w17ProjectionD11Device29_right_6 : pluckerChunk 108 32 32 13 140 22 16 cML_w17ProjectionD11Device29_right rIL_w17ProjectionD11Device29_right 280 16 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w17ProjectionD11Device29_right : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device29_right root_w17ProjectionD11Device29_right cm_w17ProjectionD11Device29_right rl_w17ProjectionD11Device29_right
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_right_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_right_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_right_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_right_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_right_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_right_5]
  exact w17ProjectionD11Device29_right_6
private def cML_w17ProjectionD11Device29_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w17ProjectionD11Device29_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w17ProjectionD11Device29_left : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w17ProjectionD11Device29_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device29_left : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w17ProjectionD11Device29_left := by decide +kernel
private theorem rl_w17ProjectionD11Device29_left : buildRInf 2 280 200 1 = rIL_w17ProjectionD11Device29_left := by decide +kernel
private theorem w17ProjectionD11Device29_left_0 : pluckerChunk 108 32 32 13 140 2 16 cML_w17ProjectionD11Device29_left rIL_w17ProjectionD11Device29_left 280 26 146 0 0 = (164031, 794457) := by decide +kernel
private theorem w17ProjectionD11Device29_left_1 : pluckerChunk 108 32 32 13 140 2 16 cML_w17ProjectionD11Device29_left rIL_w17ProjectionD11Device29_left 280 26 120 164031 794457 = (736296, 7209013) := by decide +kernel
private theorem w17ProjectionD11Device29_left_2 : pluckerChunk 108 32 32 13 140 2 16 cML_w17ProjectionD11Device29_left rIL_w17ProjectionD11Device29_left 280 26 94 736296 7209013 = (1167726, 21337671) := by decide +kernel
private theorem w17ProjectionD11Device29_left_3 : pluckerChunk 108 32 32 13 140 2 16 cML_w17ProjectionD11Device29_left rIL_w17ProjectionD11Device29_left 280 26 68 1167726 21337671 = (1409942, 35376007) := by decide +kernel
private theorem w17ProjectionD11Device29_left_4 : pluckerChunk 108 32 32 13 140 2 16 cML_w17ProjectionD11Device29_left rIL_w17ProjectionD11Device29_left 280 26 42 1409942 35376007 = (1474759, 40608429) := by decide +kernel
private theorem w17ProjectionD11Device29_left_5 : pluckerChunk 108 32 32 13 140 2 16 cML_w17ProjectionD11Device29_left rIL_w17ProjectionD11Device29_left 280 26 16 1474759 40608429 = (1475088, 40642038) := by decide +kernel
private theorem w17ProjectionD11Device29_left_6 : pluckerChunk 108 32 32 13 140 2 16 cML_w17ProjectionD11Device29_left rIL_w17ProjectionD11Device29_left 280 16 0 1475088 40642038 = (1475088, 40642038) := by decide +kernel
private theorem w17ProjectionD11Device29_left : pluckerUGFast 108 32 32 13 140 2 = (1475088, 40642038) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device29_left root_w17ProjectionD11Device29_left cm_w17ProjectionD11Device29_left rl_w17ProjectionD11Device29_left
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_left_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_left_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_left_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_left_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_left_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device29_left_5]
  exact w17ProjectionD11Device29_left_6
theorem w17ProjectionD11Device29_ok : proved 2751 2900 w17ProjectionD11Device29 := by
  change skewCheck 2751 2900 269 2 ⟨79,108,32,32,13,22,203⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device29_count w17ProjectionD11Device29_rank w17ProjectionD11Device29_left w17ProjectionD11Device29_right (by decide +kernel)

def w17ProjectionD11Device30 : Device := ⟨⟨76,104,32,32,14,12,90⟩, 269, 2⟩
private theorem w17ProjectionD11Device30_count : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel
private theorem w17ProjectionD11Device30_rank_0 : triRankChunk 76 32 32 14 70 35 0 = 279555 := by decide +kernel
private theorem w17ProjectionD11Device30_rank_1 : triRankChunk 76 32 32 14 35 0 279555 = 562655 := by decide +kernel
private theorem w17ProjectionD11Device30_rank : triRankFastB 76 104 32 32 14 = 562655 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device30_rank_0]
  exact w17ProjectionD11Device30_rank_1
private def cML_w17ProjectionD11Device30_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD11Device30_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w17ProjectionD11Device30_right : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD11Device30_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device30_right : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w17ProjectionD11Device30_right := by decide +kernel
private theorem rl_w17ProjectionD11Device30_right : buildRInf 12 285 200 1 = rIL_w17ProjectionD11Device30_right := by decide +kernel
private theorem w17ProjectionD11Device30_right_0 : pluckerChunk 104 32 32 14 136 12 16 cML_w17ProjectionD11Device30_right rIL_w17ProjectionD11Device30_right 285 26 142 0 0 = (139825, 2076185) := by decide +kernel
private theorem w17ProjectionD11Device30_right_1 : pluckerChunk 104 32 32 14 136 12 16 cML_w17ProjectionD11Device30_right rIL_w17ProjectionD11Device30_right 285 26 116 139825 2076185 = (604447, 12927161) := by decide +kernel
private theorem w17ProjectionD11Device30_right_2 : pluckerChunk 104 32 32 14 136 12 16 cML_w17ProjectionD11Device30_right rIL_w17ProjectionD11Device30_right 285 26 90 604447 12927161 = (902576, 27140685) := by decide +kernel
private theorem w17ProjectionD11Device30_right_3 : pluckerChunk 104 32 32 14 136 12 16 cML_w17ProjectionD11Device30_right rIL_w17ProjectionD11Device30_right 285 26 64 902576 27140685 = (1009341, 34806314) := by decide +kernel
private theorem w17ProjectionD11Device30_right_4 : pluckerChunk 104 32 32 14 136 12 16 cML_w17ProjectionD11Device30_right rIL_w17ProjectionD11Device30_right 285 26 38 1009341 34806314 = (1011611, 35018537) := by decide +kernel
private theorem w17ProjectionD11Device30_right_5 : pluckerChunk 104 32 32 14 136 12 16 cML_w17ProjectionD11Device30_right rIL_w17ProjectionD11Device30_right 285 26 12 1011611 35018537 = (1011611, 35018537) := by decide +kernel
private theorem w17ProjectionD11Device30_right_6 : pluckerChunk 104 32 32 14 136 12 16 cML_w17ProjectionD11Device30_right rIL_w17ProjectionD11Device30_right 285 12 0 1011611 35018537 = (1011611, 35018537) := by decide +kernel
private theorem w17ProjectionD11Device30_right : pluckerUGFast 104 32 32 14 136 12 = (1011611, 35018537) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device30_right root_w17ProjectionD11Device30_right cm_w17ProjectionD11Device30_right rl_w17ProjectionD11Device30_right
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_right_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_right_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_right_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_right_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_right_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_right_5]
  exact w17ProjectionD11Device30_right_6
private def cML_w17ProjectionD11Device30_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD11Device30_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_w17ProjectionD11Device30_left : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD11Device30_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device30_left : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w17ProjectionD11Device30_left := by decide +kernel
private theorem rl_w17ProjectionD11Device30_left : buildRInf 2 285 200 1 = rIL_w17ProjectionD11Device30_left := by decide +kernel
private theorem w17ProjectionD11Device30_left_0 : pluckerChunk 104 32 32 14 136 2 16 cML_w17ProjectionD11Device30_left rIL_w17ProjectionD11Device30_left 285 26 142 0 0 = (157115, 761165) := by decide +kernel
private theorem w17ProjectionD11Device30_left_1 : pluckerChunk 104 32 32 14 136 2 16 cML_w17ProjectionD11Device30_left rIL_w17ProjectionD11Device30_left 285 26 116 157115 761165 = (710904, 6888849) := by decide +kernel
private theorem w17ProjectionD11Device30_left_2 : pluckerChunk 104 32 32 14 136 2 16 cML_w17ProjectionD11Device30_left rIL_w17ProjectionD11Device30_left 285 26 90 710904 6888849 = (1121835, 20232251) := by decide +kernel
private theorem w17ProjectionD11Device30_left_3 : pluckerChunk 104 32 32 14 136 2 16 cML_w17ProjectionD11Device30_left rIL_w17ProjectionD11Device30_left 285 26 64 1121835 20232251 = (1340197, 32788114) := by decide +kernel
private theorem w17ProjectionD11Device30_left_4 : pluckerChunk 104 32 32 14 136 2 16 cML_w17ProjectionD11Device30_left rIL_w17ProjectionD11Device30_left 285 26 38 1340197 32788114 = (1386763, 36490673) := by decide +kernel
private theorem w17ProjectionD11Device30_left_5 : pluckerChunk 104 32 32 14 136 2 16 cML_w17ProjectionD11Device30_left rIL_w17ProjectionD11Device30_left 285 26 12 1386763 36490673 = (1386768, 36491188) := by decide +kernel
private theorem w17ProjectionD11Device30_left_6 : pluckerChunk 104 32 32 14 136 2 16 cML_w17ProjectionD11Device30_left rIL_w17ProjectionD11Device30_left 285 12 0 1386768 36491188 = (1386768, 36491188) := by decide +kernel
private theorem w17ProjectionD11Device30_left : pluckerUGFast 104 32 32 14 136 2 = (1386768, 36491188) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device30_left root_w17ProjectionD11Device30_left cm_w17ProjectionD11Device30_left rl_w17ProjectionD11Device30_left
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_left_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_left_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_left_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_left_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_left_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device30_left_5]
  exact w17ProjectionD11Device30_left_6
theorem w17ProjectionD11Device30_ok : proved 2751 2900 w17ProjectionD11Device30 := by
  change skewCheck 2751 2900 269 2 ⟨76,104,32,32,14,12,90⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device30_count w17ProjectionD11Device30_rank w17ProjectionD11Device30_left w17ProjectionD11Device30_right (by decide +kernel)

def w17ProjectionD11Device31 : Device := ⟨⟨52,71,21,21,9,4,79⟩, 179, 1⟩
private theorem w17ProjectionD11Device31_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem w17ProjectionD11Device31_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem w17ProjectionD11Device31_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem w17ProjectionD11Device31_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device31_rank_0]
  exact w17ProjectionD11Device31_rank_1
private def cML_w17ProjectionD11Device31_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w17ProjectionD11Device31_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_w17ProjectionD11Device31_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w17ProjectionD11Device31_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device31_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device31_right := by decide +kernel
private theorem rl_w17ProjectionD11Device31_right : buildRInf 4 130 200 1 = rIL_w17ProjectionD11Device31_right := by decide +kernel
private theorem w17ProjectionD11Device31_right_0 : pluckerChunk 71 21 21 9 92 4 11 cML_w17ProjectionD11Device31_right rIL_w17ProjectionD11Device31_right 130 26 87 0 0 = (89261, 655471) := by decide +kernel
private theorem w17ProjectionD11Device31_right_1 : pluckerChunk 71 21 21 9 92 4 11 cML_w17ProjectionD11Device31_right rIL_w17ProjectionD11Device31_right 130 26 61 89261 655471 = (217797, 3493567) := by decide +kernel
private theorem w17ProjectionD11Device31_right_2 : pluckerChunk 71 21 21 9 92 4 11 cML_w17ProjectionD11Device31_right rIL_w17ProjectionD11Device31_right 130 26 35 217797 3493567 = (259384, 5377217) := by decide +kernel
private theorem w17ProjectionD11Device31_right_3 : pluckerChunk 71 21 21 9 92 4 11 cML_w17ProjectionD11Device31_right rIL_w17ProjectionD11Device31_right 130 26 9 259384 5377217 = (259680, 5396591) := by decide +kernel
private theorem w17ProjectionD11Device31_right_4 : pluckerChunk 71 21 21 9 92 4 11 cML_w17ProjectionD11Device31_right rIL_w17ProjectionD11Device31_right 130 9 0 259680 5396591 = (259680, 5396591) := by decide +kernel
private theorem w17ProjectionD11Device31_right : pluckerUGFast 71 21 21 9 92 4 = (259680, 5396591) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device31_right root_w17ProjectionD11Device31_right cm_w17ProjectionD11Device31_right rl_w17ProjectionD11Device31_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_right_3]
  exact w17ProjectionD11Device31_right_4
private def cML_w17ProjectionD11Device31_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w17ProjectionD11Device31_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w17ProjectionD11Device31_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w17ProjectionD11Device31_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device31_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device31_left := by decide +kernel
private theorem rl_w17ProjectionD11Device31_left : buildRInf 1 130 200 1 = rIL_w17ProjectionD11Device31_left := by decide +kernel
private theorem w17ProjectionD11Device31_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device31_left rIL_w17ProjectionD11Device31_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem w17ProjectionD11Device31_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device31_left rIL_w17ProjectionD11Device31_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem w17ProjectionD11Device31_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device31_left rIL_w17ProjectionD11Device31_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem w17ProjectionD11Device31_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device31_left rIL_w17ProjectionD11Device31_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem w17ProjectionD11Device31_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device31_left rIL_w17ProjectionD11Device31_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem w17ProjectionD11Device31_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device31_left root_w17ProjectionD11Device31_left cm_w17ProjectionD11Device31_left rl_w17ProjectionD11Device31_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device31_left_3]
  exact w17ProjectionD11Device31_left_4
theorem w17ProjectionD11Device31_ok : proved 2751 2900 w17ProjectionD11Device31 := by
  change skewCheck 2751 2900 179 1 ⟨52,71,21,21,9,4,79⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device31_count w17ProjectionD11Device31_rank w17ProjectionD11Device31_left w17ProjectionD11Device31_right (by decide +kernel)

def w17ProjectionD11Device32 : Device := ⟨⟨42,57,17,17,7,1,69⟩, 179, 1⟩
private theorem w17ProjectionD11Device32_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem w17ProjectionD11Device32_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem w17ProjectionD11Device32_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device32_rank_0
private def cML_w17ProjectionD11Device32_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w17ProjectionD11Device32_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w17ProjectionD11Device32_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w17ProjectionD11Device32_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device32_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w17ProjectionD11Device32_right := by decide +kernel
private theorem rl_w17ProjectionD11Device32_right : buildRInf 1 88 200 1 = rIL_w17ProjectionD11Device32_right := by decide +kernel
private theorem w17ProjectionD11Device32_right_0 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_right rIL_w17ProjectionD11Device32_right 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem w17ProjectionD11Device32_right_1 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_right rIL_w17ProjectionD11Device32_right 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem w17ProjectionD11Device32_right_2 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_right rIL_w17ProjectionD11Device32_right 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem w17ProjectionD11Device32_right_3 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_right rIL_w17ProjectionD11Device32_right 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem w17ProjectionD11Device32_right : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device32_right root_w17ProjectionD11Device32_right cm_w17ProjectionD11Device32_right rl_w17ProjectionD11Device32_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device32_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device32_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device32_right_2]
  exact w17ProjectionD11Device32_right_3
private def cML_w17ProjectionD11Device32_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w17ProjectionD11Device32_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w17ProjectionD11Device32_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w17ProjectionD11Device32_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device32_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w17ProjectionD11Device32_left := by decide +kernel
private theorem rl_w17ProjectionD11Device32_left : buildRInf 1 88 200 1 = rIL_w17ProjectionD11Device32_left := by decide +kernel
private theorem w17ProjectionD11Device32_left_0 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_left rIL_w17ProjectionD11Device32_left 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem w17ProjectionD11Device32_left_1 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_left rIL_w17ProjectionD11Device32_left 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem w17ProjectionD11Device32_left_2 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_left rIL_w17ProjectionD11Device32_left 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem w17ProjectionD11Device32_left_3 : pluckerChunk 57 17 17 7 74 1 9 cML_w17ProjectionD11Device32_left rIL_w17ProjectionD11Device32_left 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem w17ProjectionD11Device32_left : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device32_left root_w17ProjectionD11Device32_left cm_w17ProjectionD11Device32_left rl_w17ProjectionD11Device32_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device32_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device32_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device32_left_2]
  exact w17ProjectionD11Device32_left_3
theorem w17ProjectionD11Device32_ok : proved 2751 2900 w17ProjectionD11Device32 := by
  change skewCheck 2751 2900 179 1 ⟨42,57,17,17,7,1,69⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device32_count w17ProjectionD11Device32_rank w17ProjectionD11Device32_left w17ProjectionD11Device32_right (by decide +kernel)

def w17ProjectionD11Device33 : Device := ⟨⟨35,48,14,14,6,0,75⟩, 89, 0⟩
private theorem w17ProjectionD11Device33_count : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem w17ProjectionD11Device33_rank_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem w17ProjectionD11Device33_rank : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device33_rank_0
private def cML_w17ProjectionD11Device33_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_w17ProjectionD11Device33_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w17ProjectionD11Device33_right : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem root_w17ProjectionD11Device33_right : Nat.sqrt 63 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device33_right : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_w17ProjectionD11Device33_right := by decide +kernel
private theorem rl_w17ProjectionD11Device33_right : buildRInf 0 63 200 1 = rIL_w17ProjectionD11Device33_right := by decide +kernel
private theorem w17ProjectionD11Device33_right_0 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device33_right rIL_w17ProjectionD11Device33_right 63 26 50 0 0 = (40524, 175483) := by decide +kernel
private theorem w17ProjectionD11Device33_right_1 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device33_right rIL_w17ProjectionD11Device33_right 63 26 24 40524 175483 = (71019, 794067) := by decide +kernel
private theorem w17ProjectionD11Device33_right_2 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device33_right rIL_w17ProjectionD11Device33_right 63 24 0 71019 794067 = (72429, 849039) := by decide +kernel
private theorem w17ProjectionD11Device33_right : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device33_right root_w17ProjectionD11Device33_right cm_w17ProjectionD11Device33_right rl_w17ProjectionD11Device33_right
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device33_right_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device33_right_1]
  exact w17ProjectionD11Device33_right_2
private def cML_w17ProjectionD11Device33_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_w17ProjectionD11Device33_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w17ProjectionD11Device33_left : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem root_w17ProjectionD11Device33_left : Nat.sqrt 63 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device33_left : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_w17ProjectionD11Device33_left := by decide +kernel
private theorem rl_w17ProjectionD11Device33_left : buildRInf 0 63 200 1 = rIL_w17ProjectionD11Device33_left := by decide +kernel
private theorem w17ProjectionD11Device33_left_0 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device33_left rIL_w17ProjectionD11Device33_left 63 26 50 0 0 = (40524, 175483) := by decide +kernel
private theorem w17ProjectionD11Device33_left_1 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device33_left rIL_w17ProjectionD11Device33_left 63 26 24 40524 175483 = (71019, 794067) := by decide +kernel
private theorem w17ProjectionD11Device33_left_2 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device33_left rIL_w17ProjectionD11Device33_left 63 24 0 71019 794067 = (72429, 849039) := by decide +kernel
private theorem w17ProjectionD11Device33_left : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device33_left root_w17ProjectionD11Device33_left cm_w17ProjectionD11Device33_left rl_w17ProjectionD11Device33_left
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device33_left_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device33_left_1]
  exact w17ProjectionD11Device33_left_2
theorem w17ProjectionD11Device33_ok : proved 2751 2900 w17ProjectionD11Device33 := by
  change skewCheck 2751 2900 89 0 ⟨35,48,14,14,6,0,75⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device33_count w17ProjectionD11Device33_rank w17ProjectionD11Device33_left w17ProjectionD11Device33_right (by decide +kernel)

def w17ProjectionD11Device34 : Device := ⟨⟨68,93,27,27,10,18,427⟩, 179, 1⟩
private theorem w17ProjectionD11Device34_count : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := by decide +kernel
private theorem w17ProjectionD11Device34_rank_0 : triRankChunk 68 27 27 10 70 24 0 = 212953 := by decide +kernel
private theorem w17ProjectionD11Device34_rank_1 : triRankChunk 68 27 27 10 24 0 212953 = 320473 := by decide +kernel
private theorem w17ProjectionD11Device34_rank : triRankFastB 68 93 27 27 10 = 320473 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device34_rank_0]
  exact w17ProjectionD11Device34_rank_1
private def cML_w17ProjectionD11Device34_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w17ProjectionD11Device34_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_w17ProjectionD11Device34_right : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_w17ProjectionD11Device34_right : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w17ProjectionD11Device34_right : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_w17ProjectionD11Device34_right := by decide +kernel
private theorem rl_w17ProjectionD11Device34_right : buildRInf 18 198 200 1 = rIL_w17ProjectionD11Device34_right := by decide +kernel
private theorem w17ProjectionD11Device34_right_0 : pluckerChunk 93 27 27 10 120 18 14 cML_w17ProjectionD11Device34_right rIL_w17ProjectionD11Device34_right 198 26 121 0 0 = (109563, 2289985) := by decide +kernel
private theorem w17ProjectionD11Device34_right_1 : pluckerChunk 93 27 27 10 120 18 14 cML_w17ProjectionD11Device34_right rIL_w17ProjectionD11Device34_right 198 26 95 109563 2289985 = (349921, 10167212) := by decide +kernel
private theorem w17ProjectionD11Device34_right_2 : pluckerChunk 93 27 27 10 120 18 14 cML_w17ProjectionD11Device34_right rIL_w17ProjectionD11Device34_right 198 26 69 349921 10167212 = (457124, 16331596) := by decide +kernel
private theorem w17ProjectionD11Device34_right_3 : pluckerChunk 93 27 27 10 120 18 14 cML_w17ProjectionD11Device34_right rIL_w17ProjectionD11Device34_right 198 26 43 457124 16331596 = (464621, 16918208) := by decide +kernel
private theorem w17ProjectionD11Device34_right_4 : pluckerChunk 93 27 27 10 120 18 14 cML_w17ProjectionD11Device34_right rIL_w17ProjectionD11Device34_right 198 26 17 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem w17ProjectionD11Device34_right_5 : pluckerChunk 93 27 27 10 120 18 14 cML_w17ProjectionD11Device34_right rIL_w17ProjectionD11Device34_right 198 17 0 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem w17ProjectionD11Device34_right : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device34_right root_w17ProjectionD11Device34_right cm_w17ProjectionD11Device34_right rl_w17ProjectionD11Device34_right
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_right_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_right_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_right_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_right_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_right_4]
  exact w17ProjectionD11Device34_right_5
private def cML_w17ProjectionD11Device34_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w17ProjectionD11Device34_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_w17ProjectionD11Device34_left : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_w17ProjectionD11Device34_left : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w17ProjectionD11Device34_left : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_w17ProjectionD11Device34_left := by decide +kernel
private theorem rl_w17ProjectionD11Device34_left : buildRInf 1 198 200 1 = rIL_w17ProjectionD11Device34_left := by decide +kernel
private theorem w17ProjectionD11Device34_left_0 : pluckerChunk 93 27 27 10 120 1 14 cML_w17ProjectionD11Device34_left rIL_w17ProjectionD11Device34_left 198 26 121 0 0 = (138760, 537980) := by decide +kernel
private theorem w17ProjectionD11Device34_left_1 : pluckerChunk 93 27 27 10 120 1 14 cML_w17ProjectionD11Device34_left rIL_w17ProjectionD11Device34_left 198 26 95 138760 537980 = (485548, 4889701) := by decide +kernel
private theorem w17ProjectionD11Device34_left_2 : pluckerChunk 93 27 27 10 120 1 14 cML_w17ProjectionD11Device34_left rIL_w17ProjectionD11Device34_left 198 26 69 485548 4889701 = (707796, 12885026) := by decide +kernel
private theorem w17ProjectionD11Device34_left_3 : pluckerChunk 93 27 27 10 120 1 14 cML_w17ProjectionD11Device34_left rIL_w17ProjectionD11Device34_left 198 26 43 707796 12885026 = (796997, 18242519) := by decide +kernel
private theorem w17ProjectionD11Device34_left_4 : pluckerChunk 93 27 27 10 120 1 14 cML_w17ProjectionD11Device34_left rIL_w17ProjectionD11Device34_left 198 26 17 796997 18242519 = (801967, 18640133) := by decide +kernel
private theorem w17ProjectionD11Device34_left_5 : pluckerChunk 93 27 27 10 120 1 14 cML_w17ProjectionD11Device34_left rIL_w17ProjectionD11Device34_left 198 17 0 801967 18640133 = (801967, 18640133) := by decide +kernel
private theorem w17ProjectionD11Device34_left : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device34_left root_w17ProjectionD11Device34_left cm_w17ProjectionD11Device34_left rl_w17ProjectionD11Device34_left
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_left_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_left_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_left_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_left_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device34_left_4]
  exact w17ProjectionD11Device34_left_5
theorem w17ProjectionD11Device34_ok : proved 2751 2900 w17ProjectionD11Device34 := by
  change skewCheck 2751 2900 179 1 ⟨68,93,27,27,10,18,427⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device34_count w17ProjectionD11Device34_rank w17ProjectionD11Device34_left w17ProjectionD11Device34_right (by decide +kernel)

def w17ProjectionD11Device35 : Device := ⟨⟨55,75,23,23,9,10,220⟩, 179, 1⟩
private theorem w17ProjectionD11Device35_count : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem w17ProjectionD11Device35_rank_0 : triRankChunk 55 23 23 9 70 6 0 = 154051 := by decide +kernel
private theorem w17ProjectionD11Device35_rank_1 : triRankChunk 55 23 23 9 6 0 154051 = 156921 := by decide +kernel
private theorem w17ProjectionD11Device35_rank : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device35_rank_0]
  exact w17ProjectionD11Device35_rank_1
private def cML_w17ProjectionD11Device35_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w17ProjectionD11Device35_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem cMF_w17ProjectionD11Device35_right : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w17ProjectionD11Device35_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device35_right : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w17ProjectionD11Device35_right := by decide +kernel
private theorem rl_w17ProjectionD11Device35_right : buildRInf 10 150 200 1 = rIL_w17ProjectionD11Device35_right := by decide +kernel
private theorem w17ProjectionD11Device35_right_0 : pluckerChunk 75 23 23 9 98 10 12 cML_w17ProjectionD11Device35_right rIL_w17ProjectionD11Device35_right 150 26 95 0 0 = (89589, 1177602) := by decide +kernel
private theorem w17ProjectionD11Device35_right_1 : pluckerChunk 75 23 23 9 98 10 12 cML_w17ProjectionD11Device35_right rIL_w17ProjectionD11Device35_right 150 26 69 89589 1177602 = (227961, 5002839) := by decide +kernel
private theorem w17ProjectionD11Device35_right_2 : pluckerChunk 75 23 23 9 98 10 12 cML_w17ProjectionD11Device35_right rIL_w17ProjectionD11Device35_right 150 26 43 227961 5002839 = (266717, 6958907) := by decide +kernel
private theorem w17ProjectionD11Device35_right_3 : pluckerChunk 75 23 23 9 98 10 12 cML_w17ProjectionD11Device35_right rIL_w17ProjectionD11Device35_right 150 26 17 266717 6958907 = (266726, 6959569) := by decide +kernel
private theorem w17ProjectionD11Device35_right_4 : pluckerChunk 75 23 23 9 98 10 12 cML_w17ProjectionD11Device35_right rIL_w17ProjectionD11Device35_right 150 17 0 266726 6959569 = (266726, 6959569) := by decide +kernel
private theorem w17ProjectionD11Device35_right : pluckerUGFast 75 23 23 9 98 10 = (266726, 6959569) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device35_right root_w17ProjectionD11Device35_right cm_w17ProjectionD11Device35_right rl_w17ProjectionD11Device35_right
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_right_3]
  exact w17ProjectionD11Device35_right_4
private def cML_w17ProjectionD11Device35_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w17ProjectionD11Device35_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_w17ProjectionD11Device35_left : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w17ProjectionD11Device35_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device35_left : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w17ProjectionD11Device35_left := by decide +kernel
private theorem rl_w17ProjectionD11Device35_left : buildRInf 1 150 200 1 = rIL_w17ProjectionD11Device35_left := by decide +kernel
private theorem w17ProjectionD11Device35_left_0 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device35_left rIL_w17ProjectionD11Device35_left 150 26 95 0 0 = (104836, 418710) := by decide +kernel
private theorem w17ProjectionD11Device35_left_1 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device35_left rIL_w17ProjectionD11Device35_left 150 26 69 104836 418710 = (292929, 3298373) := by decide +kernel
private theorem w17ProjectionD11Device35_left_2 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device35_left rIL_w17ProjectionD11Device35_left 150 26 43 292929 3298373 = (381838, 6779830) := by decide +kernel
private theorem w17ProjectionD11Device35_left_3 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device35_left rIL_w17ProjectionD11Device35_left 150 26 17 381838 6779830 = (391291, 7339971) := by decide +kernel
private theorem w17ProjectionD11Device35_left_4 : pluckerChunk 75 23 23 9 98 1 12 cML_w17ProjectionD11Device35_left rIL_w17ProjectionD11Device35_left 150 17 0 391291 7339971 = (391291, 7339971) := by decide +kernel
private theorem w17ProjectionD11Device35_left : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device35_left root_w17ProjectionD11Device35_left cm_w17ProjectionD11Device35_left rl_w17ProjectionD11Device35_left
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device35_left_3]
  exact w17ProjectionD11Device35_left_4
theorem w17ProjectionD11Device35_ok : proved 2751 2900 w17ProjectionD11Device35 := by
  change skewCheck 2751 2900 179 1 ⟨55,75,23,23,9,10,220⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device35_count w17ProjectionD11Device35_rank w17ProjectionD11Device35_left w17ProjectionD11Device35_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device36 : Device := ⟨⟨47,64,19,19,8,0,44⟩, 179, 1⟩
private theorem w17ProjectionD11Device36_count : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem w17ProjectionD11Device36_rank_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem w17ProjectionD11Device36_rank : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device36_rank_0
private def cML_w17ProjectionD11Device36_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w17ProjectionD11Device36_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w17ProjectionD11Device36_right : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w17ProjectionD11Device36_right : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device36_right : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w17ProjectionD11Device36_right := by decide +kernel
private theorem rl_w17ProjectionD11Device36_right : buildRInf 0 108 200 1 = rIL_w17ProjectionD11Device36_right := by decide +kernel
private theorem w17ProjectionD11Device36_right_0 : pluckerChunk 64 19 19 8 83 0 10 cML_w17ProjectionD11Device36_right rIL_w17ProjectionD11Device36_right 108 26 76 0 0 = (78727, 259931) := by decide +kernel
private theorem w17ProjectionD11Device36_right_1 : pluckerChunk 64 19 19 8 83 0 10 cML_w17ProjectionD11Device36_right rIL_w17ProjectionD11Device36_right 108 26 50 78727 259931 = (184519, 1993650) := by decide +kernel
private theorem w17ProjectionD11Device36_right_2 : pluckerChunk 64 19 19 8 83 0 10 cML_w17ProjectionD11Device36_right rIL_w17ProjectionD11Device36_right 108 26 24 184519 1993650 = (218913, 3340041) := by decide +kernel
private theorem w17ProjectionD11Device36_right_3 : pluckerChunk 64 19 19 8 83 0 10 cML_w17ProjectionD11Device36_right rIL_w17ProjectionD11Device36_right 108 24 0 218913 3340041 = (219222, 3358090) := by decide +kernel
private theorem w17ProjectionD11Device36_right : pluckerUGFast 64 19 19 8 83 0 = (219222, 3358090) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device36_right root_w17ProjectionD11Device36_right cm_w17ProjectionD11Device36_right rl_w17ProjectionD11Device36_right
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device36_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device36_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device36_right_2]
  exact w17ProjectionD11Device36_right_3
private def cML_w17ProjectionD11Device36_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w17ProjectionD11Device36_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w17ProjectionD11Device36_left : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w17ProjectionD11Device36_left : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w17ProjectionD11Device36_left : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w17ProjectionD11Device36_left := by decide +kernel
private theorem rl_w17ProjectionD11Device36_left : buildRInf 1 108 200 1 = rIL_w17ProjectionD11Device36_left := by decide +kernel
private theorem w17ProjectionD11Device36_left_0 : pluckerChunk 64 19 19 8 83 1 10 cML_w17ProjectionD11Device36_left rIL_w17ProjectionD11Device36_left 108 26 76 0 0 = (77001, 343131) := by decide +kernel
private theorem w17ProjectionD11Device36_left_1 : pluckerChunk 64 19 19 8 83 1 10 cML_w17ProjectionD11Device36_left rIL_w17ProjectionD11Device36_left 108 26 50 77001 343131 = (176127, 2189443) := by decide +kernel
private theorem w17ProjectionD11Device36_left_2 : pluckerChunk 64 19 19 8 83 1 10 cML_w17ProjectionD11Device36_left rIL_w17ProjectionD11Device36_left 108 26 24 176127 2189443 = (204290, 3344705) := by decide +kernel
private theorem w17ProjectionD11Device36_left_3 : pluckerChunk 64 19 19 8 83 1 10 cML_w17ProjectionD11Device36_left rIL_w17ProjectionD11Device36_left 108 24 0 204290 3344705 = (204336, 3347517) := by decide +kernel
private theorem w17ProjectionD11Device36_left : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device36_left root_w17ProjectionD11Device36_left cm_w17ProjectionD11Device36_left rl_w17ProjectionD11Device36_left
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device36_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device36_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device36_left_2]
  exact w17ProjectionD11Device36_left_3
theorem w17ProjectionD11Device36_ok : proved 2751 2900 w17ProjectionD11Device36 := by
  change skewCheck 2751 2900 179 1 ⟨47,64,19,19,8,0,44⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device36_count w17ProjectionD11Device36_rank w17ProjectionD11Device36_left w17ProjectionD11Device36_right (by decide +kernel)

def w17ProjectionD11Device37 : Device := ⟨⟨52,71,21,21,9,7,143⟩, 179, 1⟩
private theorem w17ProjectionD11Device37_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem w17ProjectionD11Device37_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem w17ProjectionD11Device37_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem w17ProjectionD11Device37_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device37_rank_0]
  exact w17ProjectionD11Device37_rank_1
private def cML_w17ProjectionD11Device37_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w17ProjectionD11Device37_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w17ProjectionD11Device37_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w17ProjectionD11Device37_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device37_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device37_right := by decide +kernel
private theorem rl_w17ProjectionD11Device37_right : buildRInf 7 130 200 1 = rIL_w17ProjectionD11Device37_right := by decide +kernel
private theorem w17ProjectionD11Device37_right_0 : pluckerChunk 71 21 21 9 92 7 11 cML_w17ProjectionD11Device37_right rIL_w17ProjectionD11Device37_right 130 26 87 0 0 = (84264, 881776) := by decide +kernel
private theorem w17ProjectionD11Device37_right_1 : pluckerChunk 71 21 21 9 92 7 11 cML_w17ProjectionD11Device37_right rIL_w17ProjectionD11Device37_right 130 26 61 84264 881776 = (199391, 3868316) := by decide +kernel
private theorem w17ProjectionD11Device37_right_2 : pluckerChunk 71 21 21 9 92 7 11 cML_w17ProjectionD11Device37_right rIL_w17ProjectionD11Device37_right 130 26 35 199391 3868316 = (228970, 5296604) := by decide +kernel
private theorem w17ProjectionD11Device37_right_3 : pluckerChunk 71 21 21 9 92 7 11 cML_w17ProjectionD11Device37_right rIL_w17ProjectionD11Device37_right 130 26 9 228970 5296604 = (228970, 5296604) := by decide +kernel
private theorem w17ProjectionD11Device37_right_4 : pluckerChunk 71 21 21 9 92 7 11 cML_w17ProjectionD11Device37_right rIL_w17ProjectionD11Device37_right 130 9 0 228970 5296604 = (228970, 5296604) := by decide +kernel
private theorem w17ProjectionD11Device37_right : pluckerUGFast 71 21 21 9 92 7 = (228970, 5296604) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device37_right root_w17ProjectionD11Device37_right cm_w17ProjectionD11Device37_right rl_w17ProjectionD11Device37_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_right_3]
  exact w17ProjectionD11Device37_right_4
private def cML_w17ProjectionD11Device37_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w17ProjectionD11Device37_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w17ProjectionD11Device37_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w17ProjectionD11Device37_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device37_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device37_left := by decide +kernel
private theorem rl_w17ProjectionD11Device37_left : buildRInf 1 130 200 1 = rIL_w17ProjectionD11Device37_left := by decide +kernel
private theorem w17ProjectionD11Device37_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device37_left rIL_w17ProjectionD11Device37_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem w17ProjectionD11Device37_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device37_left rIL_w17ProjectionD11Device37_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem w17ProjectionD11Device37_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device37_left rIL_w17ProjectionD11Device37_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem w17ProjectionD11Device37_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device37_left rIL_w17ProjectionD11Device37_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem w17ProjectionD11Device37_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_w17ProjectionD11Device37_left rIL_w17ProjectionD11Device37_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem w17ProjectionD11Device37_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device37_left root_w17ProjectionD11Device37_left cm_w17ProjectionD11Device37_left rl_w17ProjectionD11Device37_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device37_left_3]
  exact w17ProjectionD11Device37_left_4
theorem w17ProjectionD11Device37_ok : proved 2751 2900 w17ProjectionD11Device37 := by
  change skewCheck 2751 2900 179 1 ⟨52,71,21,21,9,7,143⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device37_count w17ProjectionD11Device37_rank w17ProjectionD11Device37_left w17ProjectionD11Device37_right (by decide +kernel)

def w17ProjectionD11Device38 : Device := ⟨⟨76,104,31,31,12,21,159⟩, 279, 1⟩
private theorem w17ProjectionD11Device38_count : triStatsFast 104 31 31 12 = (23270, 1384240, 455442) := by decide +kernel
private theorem w17ProjectionD11Device38_rank_0 : triRankChunk 76 31 31 12 70 35 0 = 253340 := by decide +kernel
private theorem w17ProjectionD11Device38_rank_1 : triRankChunk 76 31 31 12 35 0 253340 = 519320 := by decide +kernel
private theorem w17ProjectionD11Device38_rank : triRankFastB 76 104 31 31 12 = 519320 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device38_rank_0]
  exact w17ProjectionD11Device38_rank_1
private def cML_w17ProjectionD11Device38_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w17ProjectionD11Device38_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_w17ProjectionD11Device38_right : cFastB 31 31 12 135 31 31 = 260 := by decide +kernel
private theorem root_w17ProjectionD11Device38_right : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device38_right : buildCMid 31 31 12 135 (nmin (104 + 1) 31) 0 = cML_w17ProjectionD11Device38_right := by decide +kernel
private theorem rl_w17ProjectionD11Device38_right : buildRInf 21 260 200 1 = rIL_w17ProjectionD11Device38_right := by decide +kernel
private theorem w17ProjectionD11Device38_right_0 : pluckerChunk 104 31 31 12 135 21 16 cML_w17ProjectionD11Device38_right rIL_w17ProjectionD11Device38_right 260 26 140 0 0 = (124264, 2964044) := by decide +kernel
private theorem w17ProjectionD11Device38_right_1 : pluckerChunk 104 31 31 12 135 21 16 cML_w17ProjectionD11Device38_right rIL_w17ProjectionD11Device38_right 260 26 114 124264 2964044 = (491477, 15147478) := by decide +kernel
private theorem w17ProjectionD11Device38_right_2 : pluckerChunk 104 31 31 12 135 21 16 cML_w17ProjectionD11Device38_right rIL_w17ProjectionD11Device38_right 260 26 88 491477 15147478 = (697033, 27007170) := by decide +kernel
private theorem w17ProjectionD11Device38_right_3 : pluckerChunk 104 31 31 12 135 21 16 cML_w17ProjectionD11Device38_right rIL_w17ProjectionD11Device38_right 260 26 62 697033 27007170 = (738922, 30357246) := by decide +kernel
private theorem w17ProjectionD11Device38_right_4 : pluckerChunk 104 31 31 12 135 21 16 cML_w17ProjectionD11Device38_right rIL_w17ProjectionD11Device38_right 260 26 36 738922 30357246 = (738922, 30357246) := by decide +kernel
private theorem w17ProjectionD11Device38_right_5 : pluckerChunk 104 31 31 12 135 21 16 cML_w17ProjectionD11Device38_right rIL_w17ProjectionD11Device38_right 260 26 10 738922 30357246 = (738922, 30357246) := by decide +kernel
private theorem w17ProjectionD11Device38_right_6 : pluckerChunk 104 31 31 12 135 21 16 cML_w17ProjectionD11Device38_right rIL_w17ProjectionD11Device38_right 260 10 0 738922 30357246 = (738922, 30357246) := by decide +kernel
private theorem w17ProjectionD11Device38_right : pluckerUGFast 104 31 31 12 135 21 = (738922, 30357246) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device38_right root_w17ProjectionD11Device38_right cm_w17ProjectionD11Device38_right rl_w17ProjectionD11Device38_right
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_right_5]
  exact w17ProjectionD11Device38_right_6
private def cML_w17ProjectionD11Device38_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w17ProjectionD11Device38_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w17ProjectionD11Device38_left : cFastB 31 31 12 135 31 31 = 260 := by decide +kernel
private theorem root_w17ProjectionD11Device38_left : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device38_left : buildCMid 31 31 12 135 (nmin (104 + 1) 31) 0 = cML_w17ProjectionD11Device38_left := by decide +kernel
private theorem rl_w17ProjectionD11Device38_left : buildRInf 1 260 200 1 = rIL_w17ProjectionD11Device38_left := by decide +kernel
private theorem w17ProjectionD11Device38_left_0 : pluckerChunk 104 31 31 12 135 1 16 cML_w17ProjectionD11Device38_left rIL_w17ProjectionD11Device38_left 260 26 140 0 0 = (158844, 610644) := by decide +kernel
private theorem w17ProjectionD11Device38_left_1 : pluckerChunk 104 31 31 12 135 1 16 cML_w17ProjectionD11Device38_left rIL_w17ProjectionD11Device38_left 260 26 114 158844 610644 = (679230, 5956707) := by decide +kernel
private theorem w17ProjectionD11Device38_left_2 : pluckerChunk 104 31 31 12 135 1 16 cML_w17ProjectionD11Device38_left rIL_w17ProjectionD11Device38_left 260 26 88 679230 5956707 = (1063518, 18101563) := by decide +kernel
private theorem w17ProjectionD11Device38_left_3 : pluckerChunk 104 31 31 12 135 1 16 cML_w17ProjectionD11Device38_left rIL_w17ProjectionD11Device38_left 260 26 62 1063518 18101563 = (1272142, 29928781) := by decide +kernel
private theorem w17ProjectionD11Device38_left_4 : pluckerChunk 104 31 31 12 135 1 16 cML_w17ProjectionD11Device38_left rIL_w17ProjectionD11Device38_left 260 26 36 1272142 29928781 = (1320671, 33759840) := by decide +kernel
private theorem w17ProjectionD11Device38_left_5 : pluckerChunk 104 31 31 12 135 1 16 cML_w17ProjectionD11Device38_left rIL_w17ProjectionD11Device38_left 260 26 10 1320671 33759840 = (1320708, 33763587) := by decide +kernel
private theorem w17ProjectionD11Device38_left_6 : pluckerChunk 104 31 31 12 135 1 16 cML_w17ProjectionD11Device38_left rIL_w17ProjectionD11Device38_left 260 10 0 1320708 33763587 = (1320708, 33763587) := by decide +kernel
private theorem w17ProjectionD11Device38_left : pluckerUGFast 104 31 31 12 135 1 = (1320708, 33763587) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device38_left root_w17ProjectionD11Device38_left cm_w17ProjectionD11Device38_left rl_w17ProjectionD11Device38_left
  rw [show 31 + 135 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device38_left_5]
  exact w17ProjectionD11Device38_left_6
theorem w17ProjectionD11Device38_ok : proved 2751 2900 w17ProjectionD11Device38 := by
  change skewCheck 2751 2900 279 1 ⟨76,104,31,31,12,21,159⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device38_count w17ProjectionD11Device38_rank w17ProjectionD11Device38_left w17ProjectionD11Device38_right (by decide +kernel)

def w17ProjectionD11Device39 : Device := ⟨⟨76,104,32,32,13,14,88⟩, 279, 1⟩
private theorem w17ProjectionD11Device39_count : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := by decide +kernel
private theorem w17ProjectionD11Device39_rank_0 : triRankChunk 76 32 32 13 70 35 0 = 274705 := by decide +kernel
private theorem w17ProjectionD11Device39_rank_1 : triRankChunk 76 32 32 13 35 0 274705 = 552955 := by decide +kernel
private theorem w17ProjectionD11Device39_rank : triRankFastB 76 104 32 32 13 = 552955 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device39_rank_0]
  exact w17ProjectionD11Device39_rank_1
private def cML_w17ProjectionD11Device39_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w17ProjectionD11Device39_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w17ProjectionD11Device39_right : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_w17ProjectionD11Device39_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device39_right : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_w17ProjectionD11Device39_right := by decide +kernel
private theorem rl_w17ProjectionD11Device39_right : buildRInf 14 280 200 1 = rIL_w17ProjectionD11Device39_right := by decide +kernel
private theorem w17ProjectionD11Device39_right_0 : pluckerChunk 104 32 32 13 136 14 16 cML_w17ProjectionD11Device39_right rIL_w17ProjectionD11Device39_right 280 26 142 0 0 = (136367, 2297693) := by decide +kernel
private theorem w17ProjectionD11Device39_right_1 : pluckerChunk 104 32 32 13 136 14 16 cML_w17ProjectionD11Device39_right rIL_w17ProjectionD11Device39_right 280 26 116 136367 2297693 = (578385, 13589638) := by decide +kernel
private theorem w17ProjectionD11Device39_right_2 : pluckerChunk 104 32 32 13 136 14 16 cML_w17ProjectionD11Device39_right rIL_w17ProjectionD11Device39_right 280 26 90 578385 13589638 = (854635, 27384068) := by decide +kernel
private theorem w17ProjectionD11Device39_right_3 : pluckerChunk 104 32 32 13 136 14 16 cML_w17ProjectionD11Device39_right rIL_w17ProjectionD11Device39_right 280 26 64 854635 27384068 = (944006, 33975685) := by decide +kernel
private theorem w17ProjectionD11Device39_right_4 : pluckerChunk 104 32 32 13 136 14 16 cML_w17ProjectionD11Device39_right rIL_w17ProjectionD11Device39_right 280 26 38 944006 33975685 = (944760, 34048319) := by decide +kernel
private theorem w17ProjectionD11Device39_right_5 : pluckerChunk 104 32 32 13 136 14 16 cML_w17ProjectionD11Device39_right rIL_w17ProjectionD11Device39_right 280 26 12 944760 34048319 = (944760, 34048319) := by decide +kernel
private theorem w17ProjectionD11Device39_right_6 : pluckerChunk 104 32 32 13 136 14 16 cML_w17ProjectionD11Device39_right rIL_w17ProjectionD11Device39_right 280 12 0 944760 34048319 = (944760, 34048319) := by decide +kernel
private theorem w17ProjectionD11Device39_right : pluckerUGFast 104 32 32 13 136 14 = (944760, 34048319) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device39_right root_w17ProjectionD11Device39_right cm_w17ProjectionD11Device39_right rl_w17ProjectionD11Device39_right
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_right_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_right_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_right_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_right_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_right_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_right_5]
  exact w17ProjectionD11Device39_right_6
private def cML_w17ProjectionD11Device39_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w17ProjectionD11Device39_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w17ProjectionD11Device39_left : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_w17ProjectionD11Device39_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device39_left : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_w17ProjectionD11Device39_left := by decide +kernel
private theorem rl_w17ProjectionD11Device39_left : buildRInf 1 280 200 1 = rIL_w17ProjectionD11Device39_left := by decide +kernel
private theorem w17ProjectionD11Device39_left_0 : pluckerChunk 104 32 32 13 136 1 16 cML_w17ProjectionD11Device39_left rIL_w17ProjectionD11Device39_left 280 26 142 0 0 = (158844, 610644) := by decide +kernel
private theorem w17ProjectionD11Device39_left_1 : pluckerChunk 104 32 32 13 136 1 16 cML_w17ProjectionD11Device39_left rIL_w17ProjectionD11Device39_left 280 26 116 158844 610644 = (713742, 6013934) := by decide +kernel
private theorem w17ProjectionD11Device39_left_2 : pluckerChunk 104 32 32 13 136 1 16 cML_w17ProjectionD11Device39_left rIL_w17ProjectionD11Device39_left 280 26 90 713742 6013934 = (1133275, 18737389) := by decide +kernel
private theorem w17ProjectionD11Device39_left_3 : pluckerChunk 104 32 32 13 136 1 16 cML_w17ProjectionD11Device39_left rIL_w17ProjectionD11Device39_left 280 26 64 1133275 18737389 = (1363765, 31508199) := by decide +kernel
private theorem w17ProjectionD11Device39_left_4 : pluckerChunk 104 32 32 13 136 1 16 cML_w17ProjectionD11Device39_left rIL_w17ProjectionD11Device39_left 280 26 38 1363765 31508199 = (1420640, 35936113) := by decide +kernel
private theorem w17ProjectionD11Device39_left_5 : pluckerChunk 104 32 32 13 136 1 16 cML_w17ProjectionD11Device39_left rIL_w17ProjectionD11Device39_left 280 26 12 1420640 35936113 = (1420770, 35949075) := by decide +kernel
private theorem w17ProjectionD11Device39_left_6 : pluckerChunk 104 32 32 13 136 1 16 cML_w17ProjectionD11Device39_left rIL_w17ProjectionD11Device39_left 280 12 0 1420770 35949075 = (1420770, 35949075) := by decide +kernel
private theorem w17ProjectionD11Device39_left : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device39_left root_w17ProjectionD11Device39_left cm_w17ProjectionD11Device39_left rl_w17ProjectionD11Device39_left
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_left_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_left_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_left_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_left_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_left_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device39_left_5]
  exact w17ProjectionD11Device39_left_6
theorem w17ProjectionD11Device39_ok : proved 2751 2900 w17ProjectionD11Device39 := by
  change skewCheck 2751 2900 279 1 ⟨76,104,32,32,13,14,88⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device39_count w17ProjectionD11Device39_rank w17ProjectionD11Device39_left w17ProjectionD11Device39_right (by decide +kernel)

def w17ProjectionD11Device40 : Device := ⟨⟨52,71,21,21,8,4,73⟩, 139, 0⟩
private theorem w17ProjectionD11Device40_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w17ProjectionD11Device40_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w17ProjectionD11Device40_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w17ProjectionD11Device40_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device40_rank_0]
  exact w17ProjectionD11Device40_rank_1
private def cML_w17ProjectionD11Device40_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device40_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_w17ProjectionD11Device40_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device40_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device40_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device40_right := by decide +kernel
private theorem rl_w17ProjectionD11Device40_right : buildRInf 4 126 200 1 = rIL_w17ProjectionD11Device40_right := by decide +kernel
private theorem w17ProjectionD11Device40_right_0 : pluckerChunk 71 21 21 8 92 4 11 cML_w17ProjectionD11Device40_right rIL_w17ProjectionD11Device40_right 126 26 87 0 0 = (87738, 650401) := by decide +kernel
private theorem w17ProjectionD11Device40_right_1 : pluckerChunk 71 21 21 8 92 4 11 cML_w17ProjectionD11Device40_right rIL_w17ProjectionD11Device40_right 126 26 61 87738 650401 = (211666, 3412402) := by decide +kernel
private theorem w17ProjectionD11Device40_right_2 : pluckerChunk 71 21 21 8 92 4 11 cML_w17ProjectionD11Device40_right rIL_w17ProjectionD11Device40_right 126 26 35 211666 3412402 = (251329, 5216691) := by decide +kernel
private theorem w17ProjectionD11Device40_right_3 : pluckerChunk 71 21 21 8 92 4 11 cML_w17ProjectionD11Device40_right rIL_w17ProjectionD11Device40_right 126 26 9 251329 5216691 = (251565, 5232228) := by decide +kernel
private theorem w17ProjectionD11Device40_right_4 : pluckerChunk 71 21 21 8 92 4 11 cML_w17ProjectionD11Device40_right rIL_w17ProjectionD11Device40_right 126 9 0 251565 5232228 = (251565, 5232228) := by decide +kernel
private theorem w17ProjectionD11Device40_right : pluckerUGFast 71 21 21 8 92 4 = (251565, 5232228) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device40_right root_w17ProjectionD11Device40_right cm_w17ProjectionD11Device40_right rl_w17ProjectionD11Device40_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_right_3]
  exact w17ProjectionD11Device40_right_4
private def cML_w17ProjectionD11Device40_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device40_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w17ProjectionD11Device40_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device40_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device40_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device40_left := by decide +kernel
private theorem rl_w17ProjectionD11Device40_left : buildRInf 0 126 200 1 = rIL_w17ProjectionD11Device40_left := by decide +kernel
private theorem w17ProjectionD11Device40_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device40_left rIL_w17ProjectionD11Device40_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w17ProjectionD11Device40_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device40_left rIL_w17ProjectionD11Device40_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w17ProjectionD11Device40_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device40_left rIL_w17ProjectionD11Device40_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w17ProjectionD11Device40_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device40_left rIL_w17ProjectionD11Device40_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w17ProjectionD11Device40_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device40_left rIL_w17ProjectionD11Device40_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w17ProjectionD11Device40_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device40_left root_w17ProjectionD11Device40_left cm_w17ProjectionD11Device40_left rl_w17ProjectionD11Device40_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device40_left_3]
  exact w17ProjectionD11Device40_left_4
theorem w17ProjectionD11Device40_ok : proved 2751 2900 w17ProjectionD11Device40 := by
  change skewCheck 2751 2900 139 0 ⟨52,71,21,21,8,4,73⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device40_count w17ProjectionD11Device40_rank w17ProjectionD11Device40_left w17ProjectionD11Device40_right (by decide +kernel)

def w17ProjectionD11Device41 : Device := ⟨⟨36,49,15,15,6,1,85⟩, 139, 0⟩
private theorem w17ProjectionD11Device41_count : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem w17ProjectionD11Device41_rank_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem w17ProjectionD11Device41_rank : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device41_rank_0
private def cML_w17ProjectionD11Device41_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w17ProjectionD11Device41_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w17ProjectionD11Device41_right : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w17ProjectionD11Device41_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device41_right : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w17ProjectionD11Device41_right := by decide +kernel
private theorem rl_w17ProjectionD11Device41_right : buildRInf 1 70 200 1 = rIL_w17ProjectionD11Device41_right := by decide +kernel
private theorem w17ProjectionD11Device41_right_0 : pluckerChunk 49 15 15 6 64 1 8 cML_w17ProjectionD11Device41_right rIL_w17ProjectionD11Device41_right 70 26 53 0 0 = (42855, 233986) := by decide +kernel
private theorem w17ProjectionD11Device41_right_1 : pluckerChunk 49 15 15 6 64 1 8 cML_w17ProjectionD11Device41_right rIL_w17ProjectionD11Device41_right 70 26 27 42855 233986 = (75265, 931360) := by decide +kernel
private theorem w17ProjectionD11Device41_right_2 : pluckerChunk 49 15 15 6 64 1 8 cML_w17ProjectionD11Device41_right rIL_w17ProjectionD11Device41_right 70 26 1 75265 931360 = (76510, 981611) := by decide +kernel
private theorem w17ProjectionD11Device41_right_3 : pluckerChunk 49 15 15 6 64 1 8 cML_w17ProjectionD11Device41_right rIL_w17ProjectionD11Device41_right 70 1 0 76510 981611 = (76510, 981611) := by decide +kernel
private theorem w17ProjectionD11Device41_right : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device41_right root_w17ProjectionD11Device41_right cm_w17ProjectionD11Device41_right rl_w17ProjectionD11Device41_right
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device41_right_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device41_right_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device41_right_2]
  exact w17ProjectionD11Device41_right_3
private def cML_w17ProjectionD11Device41_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w17ProjectionD11Device41_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w17ProjectionD11Device41_left : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w17ProjectionD11Device41_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device41_left : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w17ProjectionD11Device41_left := by decide +kernel
private theorem rl_w17ProjectionD11Device41_left : buildRInf 0 70 200 1 = rIL_w17ProjectionD11Device41_left := by decide +kernel
private theorem w17ProjectionD11Device41_left_0 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD11Device41_left rIL_w17ProjectionD11Device41_left 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem w17ProjectionD11Device41_left_1 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD11Device41_left rIL_w17ProjectionD11Device41_left 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem w17ProjectionD11Device41_left_2 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD11Device41_left rIL_w17ProjectionD11Device41_left 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem w17ProjectionD11Device41_left_3 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD11Device41_left rIL_w17ProjectionD11Device41_left 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem w17ProjectionD11Device41_left : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device41_left root_w17ProjectionD11Device41_left cm_w17ProjectionD11Device41_left rl_w17ProjectionD11Device41_left
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device41_left_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device41_left_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device41_left_2]
  exact w17ProjectionD11Device41_left_3
theorem w17ProjectionD11Device41_ok : proved 2751 2900 w17ProjectionD11Device41 := by
  change skewCheck 2751 2900 139 0 ⟨36,49,15,15,6,1,85⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device41_count w17ProjectionD11Device41_rank w17ProjectionD11Device41_left w17ProjectionD11Device41_right (by decide +kernel)

def w17ProjectionD11Device42 : Device := ⟨⟨32,44,12,12,5,0,112⟩, 130, 0⟩
private theorem w17ProjectionD11Device42_count : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel
private theorem w17ProjectionD11Device42_rank_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
private theorem w17ProjectionD11Device42_rank : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device42_rank_0
private def cML_w17ProjectionD11Device42_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_w17ProjectionD11Device42_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device42_right : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_w17ProjectionD11Device42_right : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device42_right : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_w17ProjectionD11Device42_right := by decide +kernel
private theorem rl_w17ProjectionD11Device42_right : buildRInf 0 48 200 1 = rIL_w17ProjectionD11Device42_right := by decide +kernel
private theorem w17ProjectionD11Device42_right_0 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device42_right rIL_w17ProjectionD11Device42_right 48 26 42 0 0 = (29793, 148931) := by decide +kernel
private theorem w17ProjectionD11Device42_right_1 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device42_right rIL_w17ProjectionD11Device42_right 48 26 16 29793 148931 = (46485, 508195) := by decide +kernel
private theorem w17ProjectionD11Device42_right_2 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device42_right rIL_w17ProjectionD11Device42_right 48 16 0 46485 508195 = (46604, 512957) := by decide +kernel
private theorem w17ProjectionD11Device42_right : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device42_right root_w17ProjectionD11Device42_right cm_w17ProjectionD11Device42_right rl_w17ProjectionD11Device42_right
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device42_right_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device42_right_1]
  exact w17ProjectionD11Device42_right_2
private def cML_w17ProjectionD11Device42_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_w17ProjectionD11Device42_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device42_left : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_w17ProjectionD11Device42_left : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device42_left : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_w17ProjectionD11Device42_left := by decide +kernel
private theorem rl_w17ProjectionD11Device42_left : buildRInf 0 48 200 1 = rIL_w17ProjectionD11Device42_left := by decide +kernel
private theorem w17ProjectionD11Device42_left_0 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device42_left rIL_w17ProjectionD11Device42_left 48 26 42 0 0 = (29793, 148931) := by decide +kernel
private theorem w17ProjectionD11Device42_left_1 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device42_left rIL_w17ProjectionD11Device42_left 48 26 16 29793 148931 = (46485, 508195) := by decide +kernel
private theorem w17ProjectionD11Device42_left_2 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device42_left rIL_w17ProjectionD11Device42_left 48 16 0 46485 508195 = (46604, 512957) := by decide +kernel
private theorem w17ProjectionD11Device42_left : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device42_left root_w17ProjectionD11Device42_left cm_w17ProjectionD11Device42_left rl_w17ProjectionD11Device42_left
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device42_left_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device42_left_1]
  exact w17ProjectionD11Device42_left_2
theorem w17ProjectionD11Device42_ok : proved 2751 2900 w17ProjectionD11Device42 := by
  change skewCheck 2751 2900 130 0 ⟨32,44,12,12,5,0,112⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device42_count w17ProjectionD11Device42_rank w17ProjectionD11Device42_left w17ProjectionD11Device42_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device43 : Device := ⟨⟨62,85,24,24,9,16,362⟩, 279, 1⟩
private theorem w17ProjectionD11Device43_count : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem w17ProjectionD11Device43_rank_0 : triRankChunk 62 24 24 9 70 16 0 = 178905 := by decide +kernel
private theorem w17ProjectionD11Device43_rank_1 : triRankChunk 62 24 24 9 16 0 178905 = 217615 := by decide +kernel
private theorem w17ProjectionD11Device43_rank : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device43_rank_0]
  exact w17ProjectionD11Device43_rank_1
private def cML_w17ProjectionD11Device43_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w17ProjectionD11Device43_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w17ProjectionD11Device43_right : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w17ProjectionD11Device43_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device43_right : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w17ProjectionD11Device43_right := by decide +kernel
private theorem rl_w17ProjectionD11Device43_right : buildRInf 16 160 200 1 = rIL_w17ProjectionD11Device43_right := by decide +kernel
private theorem w17ProjectionD11Device43_right_0 : pluckerChunk 85 24 24 9 109 16 12 cML_w17ProjectionD11Device43_right rIL_w17ProjectionD11Device43_right 160 26 107 0 0 = (97407, 1853930) := by decide +kernel
private theorem w17ProjectionD11Device43_right_1 : pluckerChunk 85 24 24 9 109 16 12 cML_w17ProjectionD11Device43_right rIL_w17ProjectionD11Device43_right 160 26 81 97407 1853930 = (262689, 7319884) := by decide +kernel
private theorem w17ProjectionD11Device43_right_2 : pluckerChunk 85 24 24 9 109 16 12 cML_w17ProjectionD11Device43_right rIL_w17ProjectionD11Device43_right 160 26 55 262689 7319884 = (320221, 10592118) := by decide +kernel
private theorem w17ProjectionD11Device43_right_3 : pluckerChunk 85 24 24 9 109 16 12 cML_w17ProjectionD11Device43_right rIL_w17ProjectionD11Device43_right 160 26 29 320221 10592118 = (320797, 10637052) := by decide +kernel
private theorem w17ProjectionD11Device43_right_4 : pluckerChunk 85 24 24 9 109 16 12 cML_w17ProjectionD11Device43_right rIL_w17ProjectionD11Device43_right 160 26 3 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem w17ProjectionD11Device43_right_5 : pluckerChunk 85 24 24 9 109 16 12 cML_w17ProjectionD11Device43_right rIL_w17ProjectionD11Device43_right 160 3 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem w17ProjectionD11Device43_right : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device43_right root_w17ProjectionD11Device43_right cm_w17ProjectionD11Device43_right rl_w17ProjectionD11Device43_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_right_4]
  exact w17ProjectionD11Device43_right_5
private def cML_w17ProjectionD11Device43_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w17ProjectionD11Device43_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem cMF_w17ProjectionD11Device43_left : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w17ProjectionD11Device43_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device43_left : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w17ProjectionD11Device43_left := by decide +kernel
private theorem rl_w17ProjectionD11Device43_left : buildRInf 1 160 200 1 = rIL_w17ProjectionD11Device43_left := by decide +kernel
private theorem w17ProjectionD11Device43_left_0 : pluckerChunk 85 24 24 9 109 1 12 cML_w17ProjectionD11Device43_left rIL_w17ProjectionD11Device43_left 160 26 107 0 0 = (122816, 484900) := by decide +kernel
private theorem w17ProjectionD11Device43_left_1 : pluckerChunk 85 24 24 9 109 1 12 cML_w17ProjectionD11Device43_left rIL_w17ProjectionD11Device43_left 160 26 81 122816 484900 = (366380, 4070321) := by decide +kernel
private theorem w17ProjectionD11Device43_left_2 : pluckerChunk 85 24 24 9 109 1 12 cML_w17ProjectionD11Device43_left rIL_w17ProjectionD11Device43_left 160 26 55 366380 4070321 = (504986, 9467765) := by decide +kernel
private theorem w17ProjectionD11Device43_left_3 : pluckerChunk 85 24 24 9 109 1 12 cML_w17ProjectionD11Device43_left rIL_w17ProjectionD11Device43_left 160 26 29 504986 9467765 = (540587, 11649105) := by decide +kernel
private theorem w17ProjectionD11Device43_left_4 : pluckerChunk 85 24 24 9 109 1 12 cML_w17ProjectionD11Device43_left rIL_w17ProjectionD11Device43_left 160 26 3 540587 11649105 = (540620, 11651825) := by decide +kernel
private theorem w17ProjectionD11Device43_left_5 : pluckerChunk 85 24 24 9 109 1 12 cML_w17ProjectionD11Device43_left rIL_w17ProjectionD11Device43_left 160 3 0 540620 11651825 = (540620, 11651825) := by decide +kernel
private theorem w17ProjectionD11Device43_left : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device43_left root_w17ProjectionD11Device43_left cm_w17ProjectionD11Device43_left rl_w17ProjectionD11Device43_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device43_left_4]
  exact w17ProjectionD11Device43_left_5
theorem w17ProjectionD11Device43_ok : proved 2751 2900 w17ProjectionD11Device43 := by
  change skewCheck 2751 2900 279 1 ⟨62,85,24,24,9,16,362⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device43_count w17ProjectionD11Device43_rank w17ProjectionD11Device43_left w17ProjectionD11Device43_right (by decide +kernel)

def w17ProjectionD11Device44 : Device := ⟨⟨35,48,14,14,6,0,59⟩, 130, 0⟩
private theorem w17ProjectionD11Device44_count : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem w17ProjectionD11Device44_rank_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem w17ProjectionD11Device44_rank : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device44_rank_0
private def cML_w17ProjectionD11Device44_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_w17ProjectionD11Device44_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w17ProjectionD11Device44_right : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem root_w17ProjectionD11Device44_right : Nat.sqrt 63 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device44_right : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_w17ProjectionD11Device44_right := by decide +kernel
private theorem rl_w17ProjectionD11Device44_right : buildRInf 0 63 200 1 = rIL_w17ProjectionD11Device44_right := by decide +kernel
private theorem w17ProjectionD11Device44_right_0 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device44_right rIL_w17ProjectionD11Device44_right 63 26 50 0 0 = (40524, 175483) := by decide +kernel
private theorem w17ProjectionD11Device44_right_1 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device44_right rIL_w17ProjectionD11Device44_right 63 26 24 40524 175483 = (71019, 794067) := by decide +kernel
private theorem w17ProjectionD11Device44_right_2 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device44_right rIL_w17ProjectionD11Device44_right 63 24 0 71019 794067 = (72429, 849039) := by decide +kernel
private theorem w17ProjectionD11Device44_right : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device44_right root_w17ProjectionD11Device44_right cm_w17ProjectionD11Device44_right rl_w17ProjectionD11Device44_right
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device44_right_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device44_right_1]
  exact w17ProjectionD11Device44_right_2
private def cML_w17ProjectionD11Device44_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_w17ProjectionD11Device44_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w17ProjectionD11Device44_left : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem root_w17ProjectionD11Device44_left : Nat.sqrt 63 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device44_left : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_w17ProjectionD11Device44_left := by decide +kernel
private theorem rl_w17ProjectionD11Device44_left : buildRInf 0 63 200 1 = rIL_w17ProjectionD11Device44_left := by decide +kernel
private theorem w17ProjectionD11Device44_left_0 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device44_left rIL_w17ProjectionD11Device44_left 63 26 50 0 0 = (40524, 175483) := by decide +kernel
private theorem w17ProjectionD11Device44_left_1 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device44_left rIL_w17ProjectionD11Device44_left 63 26 24 40524 175483 = (71019, 794067) := by decide +kernel
private theorem w17ProjectionD11Device44_left_2 : pluckerChunk 48 14 14 6 62 0 7 cML_w17ProjectionD11Device44_left rIL_w17ProjectionD11Device44_left 63 24 0 71019 794067 = (72429, 849039) := by decide +kernel
private theorem w17ProjectionD11Device44_left : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device44_left root_w17ProjectionD11Device44_left cm_w17ProjectionD11Device44_left rl_w17ProjectionD11Device44_left
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device44_left_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device44_left_1]
  exact w17ProjectionD11Device44_left_2
theorem w17ProjectionD11Device44_ok : proved 2751 2900 w17ProjectionD11Device44 := by
  change skewCheck 2751 2900 130 0 ⟨35,48,14,14,6,0,59⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device44_count w17ProjectionD11Device44_rank w17ProjectionD11Device44_left w17ProjectionD11Device44_right (by decide +kernel)

def w17ProjectionD11Device45 : Device := ⟨⟨52,71,21,21,8,9,196⟩, 139, 0⟩
private theorem w17ProjectionD11Device45_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w17ProjectionD11Device45_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w17ProjectionD11Device45_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w17ProjectionD11Device45_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device45_rank_0]
  exact w17ProjectionD11Device45_rank_1
private def cML_w17ProjectionD11Device45_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device45_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_w17ProjectionD11Device45_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device45_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device45_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device45_right := by decide +kernel
private theorem rl_w17ProjectionD11Device45_right : buildRInf 9 126 200 1 = rIL_w17ProjectionD11Device45_right := by decide +kernel
private theorem w17ProjectionD11Device45_right_0 : pluckerChunk 71 21 21 8 92 9 11 cML_w17ProjectionD11Device45_right rIL_w17ProjectionD11Device45_right 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem w17ProjectionD11Device45_right_1 : pluckerChunk 71 21 21 8 92 9 11 cML_w17ProjectionD11Device45_right rIL_w17ProjectionD11Device45_right 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem w17ProjectionD11Device45_right_2 : pluckerChunk 71 21 21 8 92 9 11 cML_w17ProjectionD11Device45_right rIL_w17ProjectionD11Device45_right 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem w17ProjectionD11Device45_right_3 : pluckerChunk 71 21 21 8 92 9 11 cML_w17ProjectionD11Device45_right rIL_w17ProjectionD11Device45_right 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem w17ProjectionD11Device45_right_4 : pluckerChunk 71 21 21 8 92 9 11 cML_w17ProjectionD11Device45_right rIL_w17ProjectionD11Device45_right 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem w17ProjectionD11Device45_right : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device45_right root_w17ProjectionD11Device45_right cm_w17ProjectionD11Device45_right rl_w17ProjectionD11Device45_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_right_3]
  exact w17ProjectionD11Device45_right_4
private def cML_w17ProjectionD11Device45_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device45_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w17ProjectionD11Device45_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device45_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device45_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device45_left := by decide +kernel
private theorem rl_w17ProjectionD11Device45_left : buildRInf 0 126 200 1 = rIL_w17ProjectionD11Device45_left := by decide +kernel
private theorem w17ProjectionD11Device45_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device45_left rIL_w17ProjectionD11Device45_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w17ProjectionD11Device45_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device45_left rIL_w17ProjectionD11Device45_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w17ProjectionD11Device45_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device45_left rIL_w17ProjectionD11Device45_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w17ProjectionD11Device45_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device45_left rIL_w17ProjectionD11Device45_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w17ProjectionD11Device45_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device45_left rIL_w17ProjectionD11Device45_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w17ProjectionD11Device45_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device45_left root_w17ProjectionD11Device45_left cm_w17ProjectionD11Device45_left rl_w17ProjectionD11Device45_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device45_left_3]
  exact w17ProjectionD11Device45_left_4
theorem w17ProjectionD11Device45_ok : proved 2751 2900 w17ProjectionD11Device45 := by
  change skewCheck 2751 2900 139 0 ⟨52,71,21,21,8,9,196⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device45_count w17ProjectionD11Device45_rank w17ProjectionD11Device45_left w17ProjectionD11Device45_right (by decide +kernel)

def w17ProjectionD11Device46 : Device := ⟨⟨43,59,18,18,7,6,347⟩, 139, 0⟩
private theorem w17ProjectionD11Device46_count : triStatsFast 59 18 18 7 = (4896, 165640, 55268) := by decide +kernel
private theorem w17ProjectionD11Device46_rank_0 : triRankChunk 43 18 18 7 60 0 0 = 61911 := by decide +kernel
private theorem w17ProjectionD11Device46_rank : triRankFastB 43 59 18 18 7 = 61911 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device46_rank_0
private def cML_w17ProjectionD11Device46_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device46_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w17ProjectionD11Device46_right : cFastB 18 18 7 77 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device46_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device46_right : buildCMid 18 18 7 77 (nmin (59 + 1) 18) 0 = cML_w17ProjectionD11Device46_right := by decide +kernel
private theorem rl_w17ProjectionD11Device46_right : buildRInf 6 96 200 1 = rIL_w17ProjectionD11Device46_right := by decide +kernel
private theorem w17ProjectionD11Device46_right_0 : pluckerChunk 59 18 18 7 77 6 9 cML_w17ProjectionD11Device46_right rIL_w17ProjectionD11Device46_right 96 26 69 0 0 = (57589, 593380) := by decide +kernel
private theorem w17ProjectionD11Device46_right_1 : pluckerChunk 59 18 18 7 77 6 9 cML_w17ProjectionD11Device46_right rIL_w17ProjectionD11Device46_right 96 26 43 57589 593380 = (111929, 2051694) := by decide +kernel
private theorem w17ProjectionD11Device46_right_2 : pluckerChunk 59 18 18 7 77 6 9 cML_w17ProjectionD11Device46_right rIL_w17ProjectionD11Device46_right 96 26 17 111929 2051694 = (116024, 2242282) := by decide +kernel
private theorem w17ProjectionD11Device46_right_3 : pluckerChunk 59 18 18 7 77 6 9 cML_w17ProjectionD11Device46_right rIL_w17ProjectionD11Device46_right 96 17 0 116024 2242282 = (116024, 2242282) := by decide +kernel
private theorem w17ProjectionD11Device46_right : pluckerUGFast 59 18 18 7 77 6 = (116024, 2242282) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device46_right root_w17ProjectionD11Device46_right cm_w17ProjectionD11Device46_right rl_w17ProjectionD11Device46_right
  rw [show 18 + 77 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device46_right_0]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device46_right_1]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device46_right_2]
  exact w17ProjectionD11Device46_right_3
private def cML_w17ProjectionD11Device46_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device46_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w17ProjectionD11Device46_left : cFastB 18 18 7 77 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device46_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device46_left : buildCMid 18 18 7 77 (nmin (59 + 1) 18) 0 = cML_w17ProjectionD11Device46_left := by decide +kernel
private theorem rl_w17ProjectionD11Device46_left : buildRInf 0 96 200 1 = rIL_w17ProjectionD11Device46_left := by decide +kernel
private theorem w17ProjectionD11Device46_left_0 : pluckerChunk 59 18 18 7 77 0 9 cML_w17ProjectionD11Device46_left rIL_w17ProjectionD11Device46_left 96 26 69 0 0 = (67166, 234527) := by decide +kernel
private theorem w17ProjectionD11Device46_left_1 : pluckerChunk 59 18 18 7 77 0 9 cML_w17ProjectionD11Device46_left rIL_w17ProjectionD11Device46_left 96 26 43 67166 234527 = (146983, 1614169) := by decide +kernel
private theorem w17ProjectionD11Device46_left_2 : pluckerChunk 59 18 18 7 77 0 9 cML_w17ProjectionD11Device46_left rIL_w17ProjectionD11Device46_left 96 26 17 146983 1614169 = (165493, 2331571) := by decide +kernel
private theorem w17ProjectionD11Device46_left_3 : pluckerChunk 59 18 18 7 77 0 9 cML_w17ProjectionD11Device46_left rIL_w17ProjectionD11Device46_left 96 17 0 165493 2331571 = (165493, 2331571) := by decide +kernel
private theorem w17ProjectionD11Device46_left : pluckerUGFast 59 18 18 7 77 0 = (165493, 2331571) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device46_left root_w17ProjectionD11Device46_left cm_w17ProjectionD11Device46_left rl_w17ProjectionD11Device46_left
  rw [show 18 + 77 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device46_left_0]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device46_left_1]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device46_left_2]
  exact w17ProjectionD11Device46_left_3
theorem w17ProjectionD11Device46_ok : proved 2751 2900 w17ProjectionD11Device46 := by
  change skewCheck 2751 2900 139 0 ⟨43,59,18,18,7,6,347⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device46_count w17ProjectionD11Device46_rank w17ProjectionD11Device46_left w17ProjectionD11Device46_right (by decide +kernel)

def w17ProjectionD11Device47 : Device := ⟨⟨42,57,17,17,7,0,42⟩, 139, 0⟩
private theorem w17ProjectionD11Device47_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem w17ProjectionD11Device47_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem w17ProjectionD11Device47_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device47_rank_0
private def cML_w17ProjectionD11Device47_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w17ProjectionD11Device47_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w17ProjectionD11Device47_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w17ProjectionD11Device47_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device47_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w17ProjectionD11Device47_right := by decide +kernel
private theorem rl_w17ProjectionD11Device47_right : buildRInf 0 88 200 1 = rIL_w17ProjectionD11Device47_right := by decide +kernel
private theorem w17ProjectionD11Device47_right_0 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_right rIL_w17ProjectionD11Device47_right 88 26 65 0 0 = (61622, 224013) := by decide +kernel
private theorem w17ProjectionD11Device47_right_1 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_right rIL_w17ProjectionD11Device47_right 88 26 39 61622 224013 = (129066, 1444024) := by decide +kernel
private theorem w17ProjectionD11Device47_right_2 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_right rIL_w17ProjectionD11Device47_right 88 26 13 129066 1444024 = (141940, 1945571) := by decide +kernel
private theorem w17ProjectionD11Device47_right_3 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_right rIL_w17ProjectionD11Device47_right 88 13 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem w17ProjectionD11Device47_right : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device47_right root_w17ProjectionD11Device47_right cm_w17ProjectionD11Device47_right rl_w17ProjectionD11Device47_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device47_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device47_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device47_right_2]
  exact w17ProjectionD11Device47_right_3
private def cML_w17ProjectionD11Device47_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w17ProjectionD11Device47_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w17ProjectionD11Device47_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w17ProjectionD11Device47_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device47_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w17ProjectionD11Device47_left := by decide +kernel
private theorem rl_w17ProjectionD11Device47_left : buildRInf 0 88 200 1 = rIL_w17ProjectionD11Device47_left := by decide +kernel
private theorem w17ProjectionD11Device47_left_0 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_left rIL_w17ProjectionD11Device47_left 88 26 65 0 0 = (61622, 224013) := by decide +kernel
private theorem w17ProjectionD11Device47_left_1 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_left rIL_w17ProjectionD11Device47_left 88 26 39 61622 224013 = (129066, 1444024) := by decide +kernel
private theorem w17ProjectionD11Device47_left_2 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_left rIL_w17ProjectionD11Device47_left 88 26 13 129066 1444024 = (141940, 1945571) := by decide +kernel
private theorem w17ProjectionD11Device47_left_3 : pluckerChunk 57 17 17 7 74 0 9 cML_w17ProjectionD11Device47_left rIL_w17ProjectionD11Device47_left 88 13 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem w17ProjectionD11Device47_left : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device47_left root_w17ProjectionD11Device47_left cm_w17ProjectionD11Device47_left rl_w17ProjectionD11Device47_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device47_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device47_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device47_left_2]
  exact w17ProjectionD11Device47_left_3
theorem w17ProjectionD11Device47_ok : proved 2751 2900 w17ProjectionD11Device47 := by
  change skewCheck 2751 2900 139 0 ⟨42,57,17,17,7,0,42⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device47_count w17ProjectionD11Device47_rank w17ProjectionD11Device47_left w17ProjectionD11Device47_right (by decide +kernel)

def w17ProjectionD11Device48 : Device := ⟨⟨63,86,25,25,10,17,176⟩, 233, 0⟩
private theorem w17ProjectionD11Device48_count : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel
private theorem w17ProjectionD11Device48_rank_0 : triRankChunk 63 25 25 10 70 17 0 = 198255 := by decide +kernel
private theorem w17ProjectionD11Device48_rank_1 : triRankChunk 63 25 25 10 17 0 198255 = 244925 := by decide +kernel
private theorem w17ProjectionD11Device48_rank : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device48_rank_0]
  exact w17ProjectionD11Device48_rank_1
private def cML_w17ProjectionD11Device48_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device48_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w17ProjectionD11Device48_right : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device48_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device48_right : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w17ProjectionD11Device48_right := by decide +kernel
private theorem rl_w17ProjectionD11Device48_right : buildRInf 17 176 200 1 = rIL_w17ProjectionD11Device48_right := by decide +kernel
private theorem w17ProjectionD11Device48_right_0 : pluckerChunk 86 25 25 10 111 17 13 cML_w17ProjectionD11Device48_right rIL_w17ProjectionD11Device48_right 176 26 110 0 0 = (99267, 1975972) := by decide +kernel
private theorem w17ProjectionD11Device48_right_1 : pluckerChunk 86 25 25 10 111 17 13 cML_w17ProjectionD11Device48_right rIL_w17ProjectionD11Device48_right 176 26 84 99267 1975972 = (283247, 8068878) := by decide +kernel
private theorem w17ProjectionD11Device48_right_2 : pluckerChunk 86 25 25 10 111 17 13 cML_w17ProjectionD11Device48_right rIL_w17ProjectionD11Device48_right 176 26 58 283247 8068878 = (348657, 11799208) := by decide +kernel
private theorem w17ProjectionD11Device48_right_3 : pluckerChunk 86 25 25 10 111 17 13 cML_w17ProjectionD11Device48_right rIL_w17ProjectionD11Device48_right 176 26 32 348657 11799208 = (349515, 11866227) := by decide +kernel
private theorem w17ProjectionD11Device48_right_4 : pluckerChunk 86 25 25 10 111 17 13 cML_w17ProjectionD11Device48_right rIL_w17ProjectionD11Device48_right 176 26 6 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w17ProjectionD11Device48_right_5 : pluckerChunk 86 25 25 10 111 17 13 cML_w17ProjectionD11Device48_right rIL_w17ProjectionD11Device48_right 176 6 0 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w17ProjectionD11Device48_right : pluckerUGFast 86 25 25 10 111 17 = (349515, 11866227) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device48_right root_w17ProjectionD11Device48_right cm_w17ProjectionD11Device48_right rl_w17ProjectionD11Device48_right
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_right_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_right_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_right_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_right_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_right_4]
  exact w17ProjectionD11Device48_right_5
private def cML_w17ProjectionD11Device48_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device48_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_w17ProjectionD11Device48_left : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device48_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device48_left : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w17ProjectionD11Device48_left := by decide +kernel
private theorem rl_w17ProjectionD11Device48_left : buildRInf 0 176 200 1 = rIL_w17ProjectionD11Device48_left := by decide +kernel
private theorem w17ProjectionD11Device48_left_0 : pluckerChunk 86 25 25 10 111 0 13 cML_w17ProjectionD11Device48_left rIL_w17ProjectionD11Device48_left 176 26 110 0 0 = (128477, 369017) := by decide +kernel
private theorem w17ProjectionD11Device48_left_1 : pluckerChunk 86 25 25 10 111 0 13 cML_w17ProjectionD11Device48_left rIL_w17ProjectionD11Device48_left 176 26 84 128477 369017 = (412804, 3729720) := by decide +kernel
private theorem w17ProjectionD11Device48_left_2 : pluckerChunk 86 25 25 10 111 0 13 cML_w17ProjectionD11Device48_left rIL_w17ProjectionD11Device48_left 176 26 58 412804 3729720 = (585366, 9802462) := by decide +kernel
private theorem w17ProjectionD11Device48_left_3 : pluckerChunk 86 25 25 10 111 0 13 cML_w17ProjectionD11Device48_left rIL_w17ProjectionD11Device48_left 176 26 32 585366 9802462 = (641637, 13088972) := by decide +kernel
private theorem w17ProjectionD11Device48_left_4 : pluckerChunk 86 25 25 10 111 0 13 cML_w17ProjectionD11Device48_left rIL_w17ProjectionD11Device48_left 176 26 6 641637 13088972 = (642515, 13157639) := by decide +kernel
private theorem w17ProjectionD11Device48_left_5 : pluckerChunk 86 25 25 10 111 0 13 cML_w17ProjectionD11Device48_left rIL_w17ProjectionD11Device48_left 176 6 0 642515 13157639 = (642515, 13157639) := by decide +kernel
private theorem w17ProjectionD11Device48_left : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device48_left root_w17ProjectionD11Device48_left cm_w17ProjectionD11Device48_left rl_w17ProjectionD11Device48_left
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_left_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_left_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_left_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_left_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device48_left_4]
  exact w17ProjectionD11Device48_left_5
theorem w17ProjectionD11Device48_ok : proved 2751 2900 w17ProjectionD11Device48 := by
  change skewCheck 2751 2900 233 0 ⟨63,86,25,25,10,17,176⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device48_count w17ProjectionD11Device48_rank w17ProjectionD11Device48_left w17ProjectionD11Device48_right (by decide +kernel)

def w17ProjectionD11Device49 : Device := ⟨⟨106,144,46,46,20,30,120⟩, 211, 0⟩
private theorem w17ProjectionD11Device49_count : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := by decide +kernel
private theorem w17ProjectionD11Device49_rank_0 : triRankChunk 106 46 46 20 70 75 0 = 415908 := by decide +kernel
private theorem w17ProjectionD11Device49_rank_1 : triRankChunk 106 46 46 20 70 5 415908 = 2136232 := by decide +kernel
private theorem w17ProjectionD11Device49_rank_2 : triRankChunk 106 46 46 20 5 0 2136232 = 2139837 := by decide +kernel
private theorem w17ProjectionD11Device49_rank : triRankFastB 106 144 46 46 20 = 2139837 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device49_rank_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device49_rank_1]
  exact w17ProjectionD11Device49_rank_2
private def cML_w17ProjectionD11Device49_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_w17ProjectionD11Device49_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_w17ProjectionD11Device49_right : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_w17ProjectionD11Device49_right : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_w17ProjectionD11Device49_right : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_w17ProjectionD11Device49_right := by decide +kernel
private theorem rl_w17ProjectionD11Device49_right : buildRInf 30 567 200 1 = rIL_w17ProjectionD11Device49_right := by decide +kernel
private theorem w17ProjectionD11Device49_right_0 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 210 0 0 = (177863, 5841205) := by decide +kernel
private theorem w17ProjectionD11Device49_right_1 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 184 177863 5841205 = (1118654, 39912344) := by decide +kernel
private theorem w17ProjectionD11Device49_right_2 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 158 1118654 39912344 = (2111191, 93753313) := by decide +kernel
private theorem w17ProjectionD11Device49_right_3 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 132 2111191 93753313 = (2720436, 142478990) := by decide +kernel
private theorem w17ProjectionD11Device49_right_4 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 106 2720436 142478990 = (2950485, 166605871) := by decide +kernel
private theorem w17ProjectionD11Device49_right_5 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 80 2950485 166605871 = (2959815, 167801326) := by decide +kernel
private theorem w17ProjectionD11Device49_right_6 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 54 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w17ProjectionD11Device49_right_7 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 28 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w17ProjectionD11Device49_right_8 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 26 2 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w17ProjectionD11Device49_right_9 : pluckerChunk 144 46 46 20 190 30 23 cML_w17ProjectionD11Device49_right rIL_w17ProjectionD11Device49_right 567 2 0 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w17ProjectionD11Device49_right : pluckerUGFast 144 46 46 20 190 30 = (2959815, 167801326) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device49_right root_w17ProjectionD11Device49_right cm_w17ProjectionD11Device49_right rl_w17ProjectionD11Device49_right
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_right_8]
  exact w17ProjectionD11Device49_right_9
private def cML_w17ProjectionD11Device49_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_w17ProjectionD11Device49_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem cMF_w17ProjectionD11Device49_left : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_w17ProjectionD11Device49_left : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_w17ProjectionD11Device49_left : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_w17ProjectionD11Device49_left := by decide +kernel
private theorem rl_w17ProjectionD11Device49_left : buildRInf 0 567 200 1 = rIL_w17ProjectionD11Device49_left := by decide +kernel
private theorem w17ProjectionD11Device49_left_0 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 210 0 0 = (229733, 651265) := by decide +kernel
private theorem w17ProjectionD11Device49_left_1 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 184 229733 651265 = (1493996, 7798183) := by decide +kernel
private theorem w17ProjectionD11Device49_left_2 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 158 1493996 7798183 = (3057969, 32411781) := by decide +kernel
private theorem w17ProjectionD11Device49_left_3 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 132 3057969 32411781 = (4291738, 78667900) := by decide +kernel
private theorem w17ProjectionD11Device49_left_4 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 106 4291738 78667900 = (5143251, 132326531) := by decide +kernel
private theorem w17ProjectionD11Device49_left_5 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 80 5143251 132326531 = (5612053, 173596444) := by decide +kernel
private theorem w17ProjectionD11Device49_left_6 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 54 5612053 173596444 = (5744471, 188329537) := by decide +kernel
private theorem w17ProjectionD11Device49_left_7 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 28 5744471 188329537 = (5746897, 188652840) := by decide +kernel
private theorem w17ProjectionD11Device49_left_8 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 26 2 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem w17ProjectionD11Device49_left_9 : pluckerChunk 144 46 46 20 190 0 23 cML_w17ProjectionD11Device49_left rIL_w17ProjectionD11Device49_left 567 2 0 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem w17ProjectionD11Device49_left : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device49_left root_w17ProjectionD11Device49_left cm_w17ProjectionD11Device49_left rl_w17ProjectionD11Device49_left
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device49_left_8]
  exact w17ProjectionD11Device49_left_9
theorem w17ProjectionD11Device49_ok : proved 2751 2900 w17ProjectionD11Device49 := by
  change skewCheck 2751 2900 211 0 ⟨106,144,46,46,20,30,120⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device49_count w17ProjectionD11Device49_rank w17ProjectionD11Device49_left w17ProjectionD11Device49_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device50 : Device := ⟨⟨76,104,32,32,14,16,84⟩, 459, 1⟩
private theorem w17ProjectionD11Device50_count : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel
private theorem w17ProjectionD11Device50_rank_0 : triRankChunk 76 32 32 14 70 35 0 = 279555 := by decide +kernel
private theorem w17ProjectionD11Device50_rank_1 : triRankChunk 76 32 32 14 35 0 279555 = 562655 := by decide +kernel
private theorem w17ProjectionD11Device50_rank : triRankFastB 76 104 32 32 14 = 562655 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device50_rank_0]
  exact w17ProjectionD11Device50_rank_1
private def cML_w17ProjectionD11Device50_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD11Device50_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268]
private theorem cMF_w17ProjectionD11Device50_right : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD11Device50_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device50_right : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w17ProjectionD11Device50_right := by decide +kernel
private theorem rl_w17ProjectionD11Device50_right : buildRInf 16 285 200 1 = rIL_w17ProjectionD11Device50_right := by decide +kernel
private theorem w17ProjectionD11Device50_right_0 : pluckerChunk 104 32 32 14 136 16 16 cML_w17ProjectionD11Device50_right rIL_w17ProjectionD11Device50_right 285 26 142 0 0 = (132909, 2505369) := by decide +kernel
private theorem w17ProjectionD11Device50_right_1 : pluckerChunk 104 32 32 14 136 16 16 cML_w17ProjectionD11Device50_right rIL_w17ProjectionD11Device50_right 285 26 116 132909 2505369 = (568004, 14460710) := by decide +kernel
private theorem w17ProjectionD11Device50_right_2 : pluckerChunk 104 32 32 14 136 16 16 cML_w17ProjectionD11Device50_right rIL_w17ProjectionD11Device50_right 285 26 90 568004 14460710 = (834803, 28282700) := by decide +kernel
private theorem w17ProjectionD11Device50_right_3 : pluckerChunk 104 32 32 14 136 16 16 cML_w17ProjectionD11Device50_right rIL_w17ProjectionD11Device50_right 285 26 64 834803 28282700 = (913038, 34171037) := by decide +kernel
private theorem w17ProjectionD11Device50_right_4 : pluckerChunk 104 32 32 14 136 16 16 cML_w17ProjectionD11Device50_right rIL_w17ProjectionD11Device50_right 285 26 38 913038 34171037 = (913243, 34191299) := by decide +kernel
private theorem w17ProjectionD11Device50_right_5 : pluckerChunk 104 32 32 14 136 16 16 cML_w17ProjectionD11Device50_right rIL_w17ProjectionD11Device50_right 285 26 12 913243 34191299 = (913243, 34191299) := by decide +kernel
private theorem w17ProjectionD11Device50_right_6 : pluckerChunk 104 32 32 14 136 16 16 cML_w17ProjectionD11Device50_right rIL_w17ProjectionD11Device50_right 285 12 0 913243 34191299 = (913243, 34191299) := by decide +kernel
private theorem w17ProjectionD11Device50_right : pluckerUGFast 104 32 32 14 136 16 = (913243, 34191299) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device50_right root_w17ProjectionD11Device50_right cm_w17ProjectionD11Device50_right rl_w17ProjectionD11Device50_right
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_right_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_right_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_right_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_right_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_right_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_right_5]
  exact w17ProjectionD11Device50_right_6
private def cML_w17ProjectionD11Device50_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD11Device50_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w17ProjectionD11Device50_left : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD11Device50_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD11Device50_left : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w17ProjectionD11Device50_left := by decide +kernel
private theorem rl_w17ProjectionD11Device50_left : buildRInf 1 285 200 1 = rIL_w17ProjectionD11Device50_left := by decide +kernel
private theorem w17ProjectionD11Device50_left_0 : pluckerChunk 104 32 32 14 136 1 16 cML_w17ProjectionD11Device50_left rIL_w17ProjectionD11Device50_left 285 26 142 0 0 = (158844, 610644) := by decide +kernel
private theorem w17ProjectionD11Device50_left_1 : pluckerChunk 104 32 32 14 136 1 16 cML_w17ProjectionD11Device50_left rIL_w17ProjectionD11Device50_left 285 26 116 158844 610644 = (723345, 6034994) := by decide +kernel
private theorem w17ProjectionD11Device50_left_2 : pluckerChunk 104 32 32 14 136 1 16 cML_w17ProjectionD11Device50_left rIL_w17ProjectionD11Device50_left 285 26 90 723345 6034994 = (1151783, 18941017) := by decide +kernel
private theorem w17ProjectionD11Device50_left_3 : pluckerChunk 104 32 32 14 136 1 16 cML_w17ProjectionD11Device50_left rIL_w17ProjectionD11Device50_left 285 26 64 1151783 18941017 = (1387798, 31968707) := by decide +kernel
private theorem w17ProjectionD11Device50_left_4 : pluckerChunk 104 32 32 14 136 1 16 cML_w17ProjectionD11Device50_left rIL_w17ProjectionD11Device50_left 285 26 38 1387798 31968707 = (1446818, 36551707) := by decide +kernel
private theorem w17ProjectionD11Device50_left_5 : pluckerChunk 104 32 32 14 136 1 16 cML_w17ProjectionD11Device50_left rIL_w17ProjectionD11Device50_left 285 26 12 1446818 36551707 = (1446978, 36567602) := by decide +kernel
private theorem w17ProjectionD11Device50_left_6 : pluckerChunk 104 32 32 14 136 1 16 cML_w17ProjectionD11Device50_left rIL_w17ProjectionD11Device50_left 285 12 0 1446978 36567602 = (1446978, 36567602) := by decide +kernel
private theorem w17ProjectionD11Device50_left : pluckerUGFast 104 32 32 14 136 1 = (1446978, 36567602) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device50_left root_w17ProjectionD11Device50_left cm_w17ProjectionD11Device50_left rl_w17ProjectionD11Device50_left
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_left_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_left_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_left_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_left_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_left_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device50_left_5]
  exact w17ProjectionD11Device50_left_6
theorem w17ProjectionD11Device50_ok : proved 2751 2900 w17ProjectionD11Device50 := by
  change skewCheck 2751 2900 459 1 ⟨76,104,32,32,14,16,84⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device50_count w17ProjectionD11Device50_rank w17ProjectionD11Device50_left w17ProjectionD11Device50_right (by decide +kernel)

def w17ProjectionD11Device51 : Device := ⟨⟨52,71,22,22,9,5,64⟩, 211, 0⟩
private theorem w17ProjectionD11Device51_count : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem w17ProjectionD11Device51_rank_0 : triRankChunk 52 22 22 9 70 2 0 = 130391 := by decide +kernel
private theorem w17ProjectionD11Device51_rank_1 : triRankChunk 52 22 22 9 2 0 130391 = 130596 := by decide +kernel
private theorem w17ProjectionD11Device51_rank : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device51_rank_0]
  exact w17ProjectionD11Device51_rank_1
private def cML_w17ProjectionD11Device51_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w17ProjectionD11Device51_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137]
private theorem cMF_w17ProjectionD11Device51_right : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w17ProjectionD11Device51_right : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device51_right : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w17ProjectionD11Device51_right := by decide +kernel
private theorem rl_w17ProjectionD11Device51_right : buildRInf 5 140 200 1 = rIL_w17ProjectionD11Device51_right := by decide +kernel
private theorem w17ProjectionD11Device51_right_0 : pluckerChunk 71 22 22 9 93 5 11 cML_w17ProjectionD11Device51_right rIL_w17ProjectionD11Device51_right 140 26 89 0 0 = (89746, 737654) := by decide +kernel
private theorem w17ProjectionD11Device51_right_1 : pluckerChunk 71 22 22 9 93 5 11 cML_w17ProjectionD11Device51_right rIL_w17ProjectionD11Device51_right 140 26 63 89746 737654 = (224500, 3781140) := by decide +kernel
private theorem w17ProjectionD11Device51_right_2 : pluckerChunk 71 22 22 9 93 5 11 cML_w17ProjectionD11Device51_right rIL_w17ProjectionD11Device51_right 140 26 37 224500 3781140 = (265922, 5671947) := by decide +kernel
private theorem w17ProjectionD11Device51_right_3 : pluckerChunk 71 22 22 9 93 5 11 cML_w17ProjectionD11Device51_right rIL_w17ProjectionD11Device51_right 140 26 11 265922 5671947 = (266081, 5682514) := by decide +kernel
private theorem w17ProjectionD11Device51_right_4 : pluckerChunk 71 22 22 9 93 5 11 cML_w17ProjectionD11Device51_right rIL_w17ProjectionD11Device51_right 140 11 0 266081 5682514 = (266081, 5682514) := by decide +kernel
private theorem w17ProjectionD11Device51_right : pluckerUGFast 71 22 22 9 93 5 = (266081, 5682514) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device51_right root_w17ProjectionD11Device51_right cm_w17ProjectionD11Device51_right rl_w17ProjectionD11Device51_right
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_right_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_right_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_right_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_right_3]
  exact w17ProjectionD11Device51_right_4
private def cML_w17ProjectionD11Device51_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w17ProjectionD11Device51_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_w17ProjectionD11Device51_left : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w17ProjectionD11Device51_left : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device51_left : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w17ProjectionD11Device51_left := by decide +kernel
private theorem rl_w17ProjectionD11Device51_left : buildRInf 0 140 200 1 = rIL_w17ProjectionD11Device51_left := by decide +kernel
private theorem w17ProjectionD11Device51_left_0 : pluckerChunk 71 22 22 9 93 0 11 cML_w17ProjectionD11Device51_left rIL_w17ProjectionD11Device51_left 140 26 89 0 0 = (98300, 295464) := by decide +kernel
private theorem w17ProjectionD11Device51_left_1 : pluckerChunk 71 22 22 9 93 0 11 cML_w17ProjectionD11Device51_left rIL_w17ProjectionD11Device51_left 140 26 63 98300 295464 = (266120, 2629241) := by decide +kernel
private theorem w17ProjectionD11Device51_left_2 : pluckerChunk 71 22 22 9 93 0 11 cML_w17ProjectionD11Device51_left rIL_w17ProjectionD11Device51_left 140 26 37 266120 2629241 = (341912, 5460013) := by decide +kernel
private theorem w17ProjectionD11Device51_left_3 : pluckerChunk 71 22 22 9 93 0 11 cML_w17ProjectionD11Device51_left rIL_w17ProjectionD11Device51_left 140 26 11 341912 5460013 = (348248, 5821264) := by decide +kernel
private theorem w17ProjectionD11Device51_left_4 : pluckerChunk 71 22 22 9 93 0 11 cML_w17ProjectionD11Device51_left rIL_w17ProjectionD11Device51_left 140 11 0 348248 5821264 = (348248, 5821264) := by decide +kernel
private theorem w17ProjectionD11Device51_left : pluckerUGFast 71 22 22 9 93 0 = (348248, 5821264) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device51_left root_w17ProjectionD11Device51_left cm_w17ProjectionD11Device51_left rl_w17ProjectionD11Device51_left
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_left_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_left_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_left_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device51_left_3]
  exact w17ProjectionD11Device51_left_4
theorem w17ProjectionD11Device51_ok : proved 2751 2900 w17ProjectionD11Device51 := by
  change skewCheck 2751 2900 211 0 ⟨52,71,22,22,9,5,64⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device51_count w17ProjectionD11Device51_rank w17ProjectionD11Device51_left w17ProjectionD11Device51_right (by decide +kernel)

def w17ProjectionD11Device52 : Device := ⟨⟨39,53,16,16,6,2,83⟩, 211, 0⟩
private theorem w17ProjectionD11Device52_count : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem w17ProjectionD11Device52_rank_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem w17ProjectionD11Device52_rank : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device52_rank_0
private def cML_w17ProjectionD11Device52_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w17ProjectionD11Device52_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_w17ProjectionD11Device52_right : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_w17ProjectionD11Device52_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device52_right : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_w17ProjectionD11Device52_right := by decide +kernel
private theorem rl_w17ProjectionD11Device52_right : buildRInf 2 77 200 1 = rIL_w17ProjectionD11Device52_right := by decide +kernel
private theorem w17ProjectionD11Device52_right_0 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device52_right rIL_w17ProjectionD11Device52_right 77 26 59 0 0 = (48695, 315255) := by decide +kernel
private theorem w17ProjectionD11Device52_right_1 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device52_right rIL_w17ProjectionD11Device52_right 77 26 33 48695 315255 = (89450, 1249396) := by decide +kernel
private theorem w17ProjectionD11Device52_right_2 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device52_right rIL_w17ProjectionD11Device52_right 77 26 7 89450 1249396 = (91994, 1356685) := by decide +kernel
private theorem w17ProjectionD11Device52_right_3 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device52_right rIL_w17ProjectionD11Device52_right 77 7 0 91994 1356685 = (91994, 1356685) := by decide +kernel
private theorem w17ProjectionD11Device52_right : pluckerUGFast 53 16 16 6 69 2 = (91994, 1356685) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device52_right root_w17ProjectionD11Device52_right cm_w17ProjectionD11Device52_right rl_w17ProjectionD11Device52_right
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device52_right_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device52_right_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device52_right_2]
  exact w17ProjectionD11Device52_right_3
private def cML_w17ProjectionD11Device52_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w17ProjectionD11Device52_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w17ProjectionD11Device52_left : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_w17ProjectionD11Device52_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device52_left : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_w17ProjectionD11Device52_left := by decide +kernel
private theorem rl_w17ProjectionD11Device52_left : buildRInf 0 77 200 1 = rIL_w17ProjectionD11Device52_left := by decide +kernel
private theorem w17ProjectionD11Device52_left_0 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device52_left rIL_w17ProjectionD11Device52_left 77 26 59 0 0 = (51940, 202467) := by decide +kernel
private theorem w17ProjectionD11Device52_left_1 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device52_left rIL_w17ProjectionD11Device52_left 77 26 33 51940 202467 = (101411, 1141052) := by decide +kernel
private theorem w17ProjectionD11Device52_left_2 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device52_left rIL_w17ProjectionD11Device52_left 77 26 7 101411 1141052 = (107360, 1371795) := by decide +kernel
private theorem w17ProjectionD11Device52_left_3 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device52_left rIL_w17ProjectionD11Device52_left 77 7 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem w17ProjectionD11Device52_left : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device52_left root_w17ProjectionD11Device52_left cm_w17ProjectionD11Device52_left rl_w17ProjectionD11Device52_left
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device52_left_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device52_left_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device52_left_2]
  exact w17ProjectionD11Device52_left_3
theorem w17ProjectionD11Device52_ok : proved 2751 2900 w17ProjectionD11Device52 := by
  change skewCheck 2751 2900 211 0 ⟨39,53,16,16,6,2,83⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device52_count w17ProjectionD11Device52_rank w17ProjectionD11Device52_left w17ProjectionD11Device52_right (by decide +kernel)

def w17ProjectionD11Device53 : Device := ⟨⟨32,44,13,13,5,0,73⟩, 211, 0⟩
private theorem w17ProjectionD11Device53_count : triStatsFast 44 13 13 5 = (2079, 52236, 16846) := by decide +kernel
private theorem w17ProjectionD11Device53_rank_0 : triRankChunk 32 13 13 5 45 0 0 = 19749 := by decide +kernel
private theorem w17ProjectionD11Device53_rank : triRankFastB 32 44 13 13 5 = 19749 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device53_rank_0
private def cML_w17ProjectionD11Device53_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w17ProjectionD11Device53_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w17ProjectionD11Device53_right : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_w17ProjectionD11Device53_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device53_right : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_w17ProjectionD11Device53_right := by decide +kernel
private theorem rl_w17ProjectionD11Device53_right : buildRInf 0 54 200 1 = rIL_w17ProjectionD11Device53_right := by decide +kernel
private theorem w17ProjectionD11Device53_right_0 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device53_right rIL_w17ProjectionD11Device53_right 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem w17ProjectionD11Device53_right_1 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device53_right rIL_w17ProjectionD11Device53_right 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem w17ProjectionD11Device53_right_2 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device53_right rIL_w17ProjectionD11Device53_right 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem w17ProjectionD11Device53_right : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device53_right root_w17ProjectionD11Device53_right cm_w17ProjectionD11Device53_right rl_w17ProjectionD11Device53_right
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device53_right_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device53_right_1]
  exact w17ProjectionD11Device53_right_2
private def cML_w17ProjectionD11Device53_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w17ProjectionD11Device53_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w17ProjectionD11Device53_left : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_w17ProjectionD11Device53_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device53_left : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_w17ProjectionD11Device53_left := by decide +kernel
private theorem rl_w17ProjectionD11Device53_left : buildRInf 0 54 200 1 = rIL_w17ProjectionD11Device53_left := by decide +kernel
private theorem w17ProjectionD11Device53_left_0 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device53_left rIL_w17ProjectionD11Device53_left 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem w17ProjectionD11Device53_left_1 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device53_left rIL_w17ProjectionD11Device53_left 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem w17ProjectionD11Device53_left_2 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device53_left rIL_w17ProjectionD11Device53_left 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem w17ProjectionD11Device53_left : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device53_left root_w17ProjectionD11Device53_left cm_w17ProjectionD11Device53_left rl_w17ProjectionD11Device53_left
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device53_left_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device53_left_1]
  exact w17ProjectionD11Device53_left_2
theorem w17ProjectionD11Device53_ok : proved 2751 2900 w17ProjectionD11Device53 := by
  change skewCheck 2751 2900 211 0 ⟨32,44,13,13,5,0,73⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device53_count w17ProjectionD11Device53_rank w17ProjectionD11Device53_left w17ProjectionD11Device53_right (by decide +kernel)

def w17ProjectionD11Device54 : Device := ⟨⟨31,43,12,12,4,0,144⟩, 229, 0⟩
private theorem w17ProjectionD11Device54_count : triStatsFast 43 12 12 4 = (1710, 41700, 12530) := by decide +kernel
private theorem w17ProjectionD11Device54_rank_0 : triRankChunk 31 12 12 4 44 0 0 = 15730 := by decide +kernel
private theorem w17ProjectionD11Device54_rank : triRankFastB 31 43 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device54_rank_0
private def cML_w17ProjectionD11Device54_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD11Device54_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device54_right : cFastB 12 12 4 55 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD11Device54_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device54_right : buildCMid 12 12 4 55 (nmin (43 + 1) 12) 0 = cML_w17ProjectionD11Device54_right := by decide +kernel
private theorem rl_w17ProjectionD11Device54_right : buildRInf 0 45 200 1 = rIL_w17ProjectionD11Device54_right := by decide +kernel
private theorem w17ProjectionD11Device54_right_0 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device54_right rIL_w17ProjectionD11Device54_right 45 26 41 0 0 = (27323, 140045) := by decide +kernel
private theorem w17ProjectionD11Device54_right_1 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device54_right rIL_w17ProjectionD11Device54_right 45 26 15 27323 140045 = (41550, 445723) := by decide +kernel
private theorem w17ProjectionD11Device54_right_2 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device54_right rIL_w17ProjectionD11Device54_right 45 15 0 41550 445723 = (41592, 447415) := by decide +kernel
private theorem w17ProjectionD11Device54_right : pluckerUGFast 43 12 12 4 55 0 = (41592, 447415) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device54_right root_w17ProjectionD11Device54_right cm_w17ProjectionD11Device54_right rl_w17ProjectionD11Device54_right
  rw [show 12 + 55 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device54_right_0]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device54_right_1]
  exact w17ProjectionD11Device54_right_2
private def cML_w17ProjectionD11Device54_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD11Device54_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device54_left : cFastB 12 12 4 55 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD11Device54_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device54_left : buildCMid 12 12 4 55 (nmin (43 + 1) 12) 0 = cML_w17ProjectionD11Device54_left := by decide +kernel
private theorem rl_w17ProjectionD11Device54_left : buildRInf 0 45 200 1 = rIL_w17ProjectionD11Device54_left := by decide +kernel
private theorem w17ProjectionD11Device54_left_0 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device54_left rIL_w17ProjectionD11Device54_left 45 26 41 0 0 = (27323, 140045) := by decide +kernel
private theorem w17ProjectionD11Device54_left_1 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device54_left rIL_w17ProjectionD11Device54_left 45 26 15 27323 140045 = (41550, 445723) := by decide +kernel
private theorem w17ProjectionD11Device54_left_2 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device54_left rIL_w17ProjectionD11Device54_left 45 15 0 41550 445723 = (41592, 447415) := by decide +kernel
private theorem w17ProjectionD11Device54_left : pluckerUGFast 43 12 12 4 55 0 = (41592, 447415) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device54_left root_w17ProjectionD11Device54_left cm_w17ProjectionD11Device54_left rl_w17ProjectionD11Device54_left
  rw [show 12 + 55 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device54_left_0]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device54_left_1]
  exact w17ProjectionD11Device54_left_2
theorem w17ProjectionD11Device54_ok : proved 2751 2900 w17ProjectionD11Device54 := by
  change skewCheck 2751 2900 229 0 ⟨31,43,12,12,4,0,144⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device54_count w17ProjectionD11Device54_rank w17ProjectionD11Device54_left w17ProjectionD11Device54_right (by decide +kernel)

def w17ProjectionD11Device55 : Device := ⟨⟨54,74,21,21,8,14,464⟩, 229, 0⟩
private theorem w17ProjectionD11Device55_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem w17ProjectionD11Device55_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem w17ProjectionD11Device55_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem w17ProjectionD11Device55_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device55_rank_0]
  exact w17ProjectionD11Device55_rank_1
private def cML_w17ProjectionD11Device55_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device55_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_w17ProjectionD11Device55_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device55_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device55_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w17ProjectionD11Device55_right := by decide +kernel
private theorem rl_w17ProjectionD11Device55_right : buildRInf 14 126 200 1 = rIL_w17ProjectionD11Device55_right := by decide +kernel
private theorem w17ProjectionD11Device55_right_0 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device55_right rIL_w17ProjectionD11Device55_right 126 26 90 0 0 = (76453, 1344513) := by decide +kernel
private theorem w17ProjectionD11Device55_right_1 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device55_right rIL_w17ProjectionD11Device55_right 126 26 64 76453 1344513 = (173485, 4566576) := by decide +kernel
private theorem w17ProjectionD11Device55_right_2 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device55_right rIL_w17ProjectionD11Device55_right 126 26 38 173485 4566576 = (191461, 5546578) := by decide +kernel
private theorem w17ProjectionD11Device55_right_3 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device55_right rIL_w17ProjectionD11Device55_right 126 26 12 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem w17ProjectionD11Device55_right_4 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device55_right rIL_w17ProjectionD11Device55_right 126 12 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem w17ProjectionD11Device55_right : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device55_right root_w17ProjectionD11Device55_right cm_w17ProjectionD11Device55_right rl_w17ProjectionD11Device55_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_right_3]
  exact w17ProjectionD11Device55_right_4
private def cML_w17ProjectionD11Device55_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device55_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w17ProjectionD11Device55_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device55_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device55_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w17ProjectionD11Device55_left := by decide +kernel
private theorem rl_w17ProjectionD11Device55_left : buildRInf 0 126 200 1 = rIL_w17ProjectionD11Device55_left := by decide +kernel
private theorem w17ProjectionD11Device55_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device55_left rIL_w17ProjectionD11Device55_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem w17ProjectionD11Device55_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device55_left rIL_w17ProjectionD11Device55_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem w17ProjectionD11Device55_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device55_left rIL_w17ProjectionD11Device55_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem w17ProjectionD11Device55_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device55_left rIL_w17ProjectionD11Device55_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem w17ProjectionD11Device55_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device55_left rIL_w17ProjectionD11Device55_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem w17ProjectionD11Device55_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device55_left root_w17ProjectionD11Device55_left cm_w17ProjectionD11Device55_left rl_w17ProjectionD11Device55_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device55_left_3]
  exact w17ProjectionD11Device55_left_4
theorem w17ProjectionD11Device55_ok : proved 2751 2900 w17ProjectionD11Device55 := by
  change skewCheck 2751 2900 229 0 ⟨54,74,21,21,8,14,464⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device55_count w17ProjectionD11Device55_rank w17ProjectionD11Device55_left w17ProjectionD11Device55_right (by decide +kernel)

def w17ProjectionD11Device56 : Device := ⟨⟨38,52,15,15,5,1,80⟩, 211, 0⟩
private theorem w17ProjectionD11Device56_count : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem w17ProjectionD11Device56_rank_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem w17ProjectionD11Device56_rank : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device56_rank_0
private def cML_w17ProjectionD11Device56_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w17ProjectionD11Device56_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_w17ProjectionD11Device56_right : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_w17ProjectionD11Device56_right : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device56_right : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_w17ProjectionD11Device56_right := by decide +kernel
private theorem rl_w17ProjectionD11Device56_right : buildRInf 1 66 200 1 = rIL_w17ProjectionD11Device56_right := by decide +kernel
private theorem w17ProjectionD11Device56_right_0 : pluckerChunk 52 15 15 5 67 1 8 cML_w17ProjectionD11Device56_right rIL_w17ProjectionD11Device56_right 66 26 56 0 0 = (44121, 247920) := by decide +kernel
private theorem w17ProjectionD11Device56_right_1 : pluckerChunk 52 15 15 5 67 1 8 cML_w17ProjectionD11Device56_right rIL_w17ProjectionD11Device56_right 66 26 30 44121 247920 = (79299, 1031053) := by decide +kernel
private theorem w17ProjectionD11Device56_right_2 : pluckerChunk 52 15 15 5 67 1 8 cML_w17ProjectionD11Device56_right rIL_w17ProjectionD11Device56_right 66 26 4 79299 1031053 = (81557, 1124599) := by decide +kernel
private theorem w17ProjectionD11Device56_right_3 : pluckerChunk 52 15 15 5 67 1 8 cML_w17ProjectionD11Device56_right rIL_w17ProjectionD11Device56_right 66 4 0 81557 1124599 = (81557, 1124599) := by decide +kernel
private theorem w17ProjectionD11Device56_right : pluckerUGFast 52 15 15 5 67 1 = (81557, 1124599) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device56_right root_w17ProjectionD11Device56_right cm_w17ProjectionD11Device56_right rl_w17ProjectionD11Device56_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device56_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device56_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device56_right_2]
  exact w17ProjectionD11Device56_right_3
private def cML_w17ProjectionD11Device56_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w17ProjectionD11Device56_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w17ProjectionD11Device56_left : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_w17ProjectionD11Device56_left : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device56_left : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_w17ProjectionD11Device56_left := by decide +kernel
private theorem rl_w17ProjectionD11Device56_left : buildRInf 0 66 200 1 = rIL_w17ProjectionD11Device56_left := by decide +kernel
private theorem w17ProjectionD11Device56_left_0 : pluckerChunk 52 15 15 5 67 0 8 cML_w17ProjectionD11Device56_left rIL_w17ProjectionD11Device56_left 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem w17ProjectionD11Device56_left_1 : pluckerChunk 52 15 15 5 67 0 8 cML_w17ProjectionD11Device56_left rIL_w17ProjectionD11Device56_left 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem w17ProjectionD11Device56_left_2 : pluckerChunk 52 15 15 5 67 0 8 cML_w17ProjectionD11Device56_left rIL_w17ProjectionD11Device56_left 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem w17ProjectionD11Device56_left_3 : pluckerChunk 52 15 15 5 67 0 8 cML_w17ProjectionD11Device56_left rIL_w17ProjectionD11Device56_left 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem w17ProjectionD11Device56_left : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device56_left root_w17ProjectionD11Device56_left cm_w17ProjectionD11Device56_left rl_w17ProjectionD11Device56_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device56_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device56_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device56_left_2]
  exact w17ProjectionD11Device56_left_3
theorem w17ProjectionD11Device56_ok : proved 2751 2900 w17ProjectionD11Device56 := by
  change skewCheck 2751 2900 211 0 ⟨38,52,15,15,5,1,80⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device56_count w17ProjectionD11Device56_rank w17ProjectionD11Device56_left w17ProjectionD11Device56_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device57 : Device := ⟨⟨32,44,12,12,5,0,84⟩, 211, 0⟩
private theorem w17ProjectionD11Device57_count : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel
private theorem w17ProjectionD11Device57_rank_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
private theorem w17ProjectionD11Device57_rank : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device57_rank_0
private def cML_w17ProjectionD11Device57_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_w17ProjectionD11Device57_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device57_right : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_w17ProjectionD11Device57_right : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device57_right : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_w17ProjectionD11Device57_right := by decide +kernel
private theorem rl_w17ProjectionD11Device57_right : buildRInf 0 48 200 1 = rIL_w17ProjectionD11Device57_right := by decide +kernel
private theorem w17ProjectionD11Device57_right_0 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device57_right rIL_w17ProjectionD11Device57_right 48 26 42 0 0 = (29793, 148931) := by decide +kernel
private theorem w17ProjectionD11Device57_right_1 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device57_right rIL_w17ProjectionD11Device57_right 48 26 16 29793 148931 = (46485, 508195) := by decide +kernel
private theorem w17ProjectionD11Device57_right_2 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device57_right rIL_w17ProjectionD11Device57_right 48 16 0 46485 508195 = (46604, 512957) := by decide +kernel
private theorem w17ProjectionD11Device57_right : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device57_right root_w17ProjectionD11Device57_right cm_w17ProjectionD11Device57_right rl_w17ProjectionD11Device57_right
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device57_right_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device57_right_1]
  exact w17ProjectionD11Device57_right_2
private def cML_w17ProjectionD11Device57_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_w17ProjectionD11Device57_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device57_left : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_w17ProjectionD11Device57_left : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device57_left : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_w17ProjectionD11Device57_left := by decide +kernel
private theorem rl_w17ProjectionD11Device57_left : buildRInf 0 48 200 1 = rIL_w17ProjectionD11Device57_left := by decide +kernel
private theorem w17ProjectionD11Device57_left_0 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device57_left rIL_w17ProjectionD11Device57_left 48 26 42 0 0 = (29793, 148931) := by decide +kernel
private theorem w17ProjectionD11Device57_left_1 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device57_left rIL_w17ProjectionD11Device57_left 48 26 16 29793 148931 = (46485, 508195) := by decide +kernel
private theorem w17ProjectionD11Device57_left_2 : pluckerChunk 44 12 12 5 56 0 6 cML_w17ProjectionD11Device57_left rIL_w17ProjectionD11Device57_left 48 16 0 46485 508195 = (46604, 512957) := by decide +kernel
private theorem w17ProjectionD11Device57_left : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device57_left root_w17ProjectionD11Device57_left cm_w17ProjectionD11Device57_left rl_w17ProjectionD11Device57_left
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device57_left_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device57_left_1]
  exact w17ProjectionD11Device57_left_2
theorem w17ProjectionD11Device57_ok : proved 2751 2900 w17ProjectionD11Device57 := by
  change skewCheck 2751 2900 211 0 ⟨32,44,12,12,5,0,84⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device57_count w17ProjectionD11Device57_rank w17ProjectionD11Device57_left w17ProjectionD11Device57_right (by decide +kernel)

def w17ProjectionD11Device58 : Device := ⟨⟨46,63,18,18,7,8,246⟩, 229, 0⟩
private theorem w17ProjectionD11Device58_count : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem w17ProjectionD11Device58_rank_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem w17ProjectionD11Device58_rank : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device58_rank_0
private def cML_w17ProjectionD11Device58_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device58_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88]
private theorem cMF_w17ProjectionD11Device58_right : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device58_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device58_right : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w17ProjectionD11Device58_right := by decide +kernel
private theorem rl_w17ProjectionD11Device58_right : buildRInf 8 96 200 1 = rIL_w17ProjectionD11Device58_right := by decide +kernel
private theorem w17ProjectionD11Device58_right_0 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device58_right rIL_w17ProjectionD11Device58_right 96 26 73 0 0 = (60239, 745960) := by decide +kernel
private theorem w17ProjectionD11Device58_right_1 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device58_right rIL_w17ProjectionD11Device58_right 96 26 47 60239 745960 = (119077, 2466588) := by decide +kernel
private theorem w17ProjectionD11Device58_right_2 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device58_right rIL_w17ProjectionD11Device58_right 96 26 21 119077 2466588 = (124793, 2747711) := by decide +kernel
private theorem w17ProjectionD11Device58_right_3 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device58_right rIL_w17ProjectionD11Device58_right 96 21 0 124793 2747711 = (124793, 2747711) := by decide +kernel
private theorem w17ProjectionD11Device58_right : pluckerUGFast 63 18 18 7 81 8 = (124793, 2747711) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device58_right root_w17ProjectionD11Device58_right cm_w17ProjectionD11Device58_right rl_w17ProjectionD11Device58_right
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device58_right_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device58_right_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device58_right_2]
  exact w17ProjectionD11Device58_right_3
private def cML_w17ProjectionD11Device58_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device58_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w17ProjectionD11Device58_left : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device58_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device58_left : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w17ProjectionD11Device58_left := by decide +kernel
private theorem rl_w17ProjectionD11Device58_left : buildRInf 0 96 200 1 = rIL_w17ProjectionD11Device58_left := by decide +kernel
private theorem w17ProjectionD11Device58_left_0 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device58_left rIL_w17ProjectionD11Device58_left 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem w17ProjectionD11Device58_left_1 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device58_left rIL_w17ProjectionD11Device58_left 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem w17ProjectionD11Device58_left_2 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device58_left rIL_w17ProjectionD11Device58_left 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem w17ProjectionD11Device58_left_3 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device58_left rIL_w17ProjectionD11Device58_left 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
private theorem w17ProjectionD11Device58_left : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device58_left root_w17ProjectionD11Device58_left cm_w17ProjectionD11Device58_left rl_w17ProjectionD11Device58_left
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device58_left_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device58_left_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device58_left_2]
  exact w17ProjectionD11Device58_left_3
theorem w17ProjectionD11Device58_ok : proved 2751 2900 w17ProjectionD11Device58 := by
  change skewCheck 2751 2900 229 0 ⟨46,63,18,18,7,8,246⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device58_count w17ProjectionD11Device58_rank w17ProjectionD11Device58_left w17ProjectionD11Device58_right (by decide +kernel)

def w17ProjectionD11Device59 : Device := ⟨⟨40,55,16,16,6,5,323⟩, 229, 0⟩
private theorem w17ProjectionD11Device59_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem w17ProjectionD11Device59_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem w17ProjectionD11Device59_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device59_rank_0
private def cML_w17ProjectionD11Device59_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w17ProjectionD11Device59_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_w17ProjectionD11Device59_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w17ProjectionD11Device59_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device59_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w17ProjectionD11Device59_right := by decide +kernel
private theorem rl_w17ProjectionD11Device59_right : buildRInf 5 77 200 1 = rIL_w17ProjectionD11Device59_right := by decide +kernel
private theorem w17ProjectionD11Device59_right_0 : pluckerChunk 55 16 16 6 71 5 8 cML_w17ProjectionD11Device59_right rIL_w17ProjectionD11Device59_right 77 26 61 0 0 = (46840, 464786) := by decide +kernel
private theorem w17ProjectionD11Device59_right_1 : pluckerChunk 55 16 16 6 71 5 8 cML_w17ProjectionD11Device59_right rIL_w17ProjectionD11Device59_right 77 26 35 46840 464786 = (82890, 1440044) := by decide +kernel
private theorem w17ProjectionD11Device59_right_2 : pluckerChunk 55 16 16 6 71 5 8 cML_w17ProjectionD11Device59_right rIL_w17ProjectionD11Device59_right 77 26 9 82890 1440044 = (84120, 1497042) := by decide +kernel
private theorem w17ProjectionD11Device59_right_3 : pluckerChunk 55 16 16 6 71 5 8 cML_w17ProjectionD11Device59_right rIL_w17ProjectionD11Device59_right 77 9 0 84120 1497042 = (84120, 1497042) := by decide +kernel
private theorem w17ProjectionD11Device59_right : pluckerUGFast 55 16 16 6 71 5 = (84120, 1497042) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device59_right root_w17ProjectionD11Device59_right cm_w17ProjectionD11Device59_right rl_w17ProjectionD11Device59_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device59_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device59_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device59_right_2]
  exact w17ProjectionD11Device59_right_3
private def cML_w17ProjectionD11Device59_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w17ProjectionD11Device59_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w17ProjectionD11Device59_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w17ProjectionD11Device59_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device59_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w17ProjectionD11Device59_left := by decide +kernel
private theorem rl_w17ProjectionD11Device59_left : buildRInf 0 77 200 1 = rIL_w17ProjectionD11Device59_left := by decide +kernel
private theorem w17ProjectionD11Device59_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_w17ProjectionD11Device59_left rIL_w17ProjectionD11Device59_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem w17ProjectionD11Device59_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_w17ProjectionD11Device59_left rIL_w17ProjectionD11Device59_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem w17ProjectionD11Device59_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_w17ProjectionD11Device59_left rIL_w17ProjectionD11Device59_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem w17ProjectionD11Device59_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_w17ProjectionD11Device59_left rIL_w17ProjectionD11Device59_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem w17ProjectionD11Device59_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device59_left root_w17ProjectionD11Device59_left cm_w17ProjectionD11Device59_left rl_w17ProjectionD11Device59_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device59_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device59_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device59_left_2]
  exact w17ProjectionD11Device59_left_3
theorem w17ProjectionD11Device59_ok : proved 2751 2900 w17ProjectionD11Device59 := by
  change skewCheck 2751 2900 229 0 ⟨40,55,16,16,6,5,323⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device59_count w17ProjectionD11Device59_rank w17ProjectionD11Device59_left w17ProjectionD11Device59_right (by decide +kernel)

def w17ProjectionD11Device60 : Device := ⟨⟨59,81,23,23,8,15,201⟩, 354, 0⟩
private theorem w17ProjectionD11Device60_count : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem w17ProjectionD11Device60_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem w17ProjectionD11Device60_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem w17ProjectionD11Device60_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device60_rank_0]
  exact w17ProjectionD11Device60_rank_1
private def cML_w17ProjectionD11Device60_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_w17ProjectionD11Device60_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem cMF_w17ProjectionD11Device60_right : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_w17ProjectionD11Device60_right : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device60_right : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_w17ProjectionD11Device60_right := by decide +kernel
private theorem rl_w17ProjectionD11Device60_right : buildRInf 15 144 200 1 = rIL_w17ProjectionD11Device60_right := by decide +kernel
private theorem w17ProjectionD11Device60_right_0 : pluckerChunk 81 23 23 8 104 15 12 cML_w17ProjectionD11Device60_right rIL_w17ProjectionD11Device60_right 144 26 101 0 0 = (89352, 1629689) := by decide +kernel
private theorem w17ProjectionD11Device60_right_1 : pluckerChunk 81 23 23 8 104 15 12 cML_w17ProjectionD11Device60_right rIL_w17ProjectionD11Device60_right 144 26 75 89352 1629689 = (224968, 6099479) := by decide +kernel
private theorem w17ProjectionD11Device60_right_2 : pluckerChunk 81 23 23 8 104 15 12 cML_w17ProjectionD11Device60_right rIL_w17ProjectionD11Device60_right 144 26 49 224968 6099479 = (264536, 8315178) := by decide +kernel
private theorem w17ProjectionD11Device60_right_3 : pluckerChunk 81 23 23 8 104 15 12 cML_w17ProjectionD11Device60_right rIL_w17ProjectionD11Device60_right 144 26 23 264536 8315178 = (264553, 8316519) := by decide +kernel
private theorem w17ProjectionD11Device60_right_4 : pluckerChunk 81 23 23 8 104 15 12 cML_w17ProjectionD11Device60_right rIL_w17ProjectionD11Device60_right 144 23 0 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem w17ProjectionD11Device60_right : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device60_right root_w17ProjectionD11Device60_right cm_w17ProjectionD11Device60_right rl_w17ProjectionD11Device60_right
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_right_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_right_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_right_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_right_3]
  exact w17ProjectionD11Device60_right_4
private def cML_w17ProjectionD11Device60_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_w17ProjectionD11Device60_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_w17ProjectionD11Device60_left : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_w17ProjectionD11Device60_left : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_w17ProjectionD11Device60_left : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_w17ProjectionD11Device60_left := by decide +kernel
private theorem rl_w17ProjectionD11Device60_left : buildRInf 0 144 200 1 = rIL_w17ProjectionD11Device60_left := by decide +kernel
private theorem w17ProjectionD11Device60_left_0 : pluckerChunk 81 23 23 8 104 0 12 cML_w17ProjectionD11Device60_left rIL_w17ProjectionD11Device60_left 144 26 101 0 0 = (114211, 344138) := by decide +kernel
private theorem w17ProjectionD11Device60_left_1 : pluckerChunk 81 23 23 8 104 0 12 cML_w17ProjectionD11Device60_left rIL_w17ProjectionD11Device60_left 144 26 75 114211 344138 = (324320, 3211804) := by decide +kernel
private theorem w17ProjectionD11Device60_left_2 : pluckerChunk 81 23 23 8 104 0 12 cML_w17ProjectionD11Device60_left rIL_w17ProjectionD11Device60_left 144 26 49 324320 3211804 = (440436, 7578868) := by decide +kernel
private theorem w17ProjectionD11Device60_left_3 : pluckerChunk 81 23 23 8 104 0 12 cML_w17ProjectionD11Device60_left rIL_w17ProjectionD11Device60_left 144 26 23 440436 7578868 = (466072, 9100510) := by decide +kernel
private theorem w17ProjectionD11Device60_left_4 : pluckerChunk 81 23 23 8 104 0 12 cML_w17ProjectionD11Device60_left rIL_w17ProjectionD11Device60_left 144 23 0 466072 9100510 = (466072, 9100510) := by decide +kernel
private theorem w17ProjectionD11Device60_left : pluckerUGFast 81 23 23 8 104 0 = (466072, 9100510) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device60_left root_w17ProjectionD11Device60_left cm_w17ProjectionD11Device60_left rl_w17ProjectionD11Device60_left
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_left_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_left_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_left_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device60_left_3]
  exact w17ProjectionD11Device60_left_4
theorem w17ProjectionD11Device60_ok : proved 2751 2900 w17ProjectionD11Device60 := by
  change skewCheck 2751 2900 354 0 ⟨59,81,23,23,8,15,201⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device60_count w17ProjectionD11Device60_rank w17ProjectionD11Device60_left w17ProjectionD11Device60_right (by decide +kernel)

def w17ProjectionD11Device61 : Device := ⟨⟨113,154,49,49,21,35,106⟩, 354, 0⟩
private theorem w17ProjectionD11Device61_count : triStatsFast 154 49 49 21 = (83259, 7395696, 2612610) := by decide +kernel
private theorem w17ProjectionD11Device61_rank_0 : triRankChunk 113 49 49 21 70 85 0 = 427966 := by decide +kernel
private theorem w17ProjectionD11Device61_rank_1 : triRankChunk 113 49 49 21 70 15 427966 = 2664641 := by decide +kernel
private theorem w17ProjectionD11Device61_rank_2 : triRankChunk 113 49 49 21 15 0 2664641 = 2734341 := by decide +kernel
private theorem w17ProjectionD11Device61_rank : triRankFastB 113 154 49 49 21 = 2734341 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device61_rank_0]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device61_rank_1]
  exact w17ProjectionD11Device61_rank_2
private def cML_w17ProjectionD11Device61_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_w17ProjectionD11Device61_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_w17ProjectionD11Device61_right : cFastB 49 49 21 203 49 49 = 638 := by decide +kernel
private theorem root_w17ProjectionD11Device61_right : Nat.sqrt 638 = 25 := by decide +kernel
private theorem cm_w17ProjectionD11Device61_right : buildCMid 49 49 21 203 (nmin (154 + 1) 49) 0 = cML_w17ProjectionD11Device61_right := by decide +kernel
private theorem rl_w17ProjectionD11Device61_right : buildRInf 35 638 200 1 = rIL_w17ProjectionD11Device61_right := by decide +kernel
private theorem w17ProjectionD11Device61_right_0 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 226 0 0 = (186508, 7057420) := by decide +kernel
private theorem w17ProjectionD11Device61_right_1 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 200 186508 7057420 = (1210195, 48719226) := by decide +kernel
private theorem w17ProjectionD11Device61_right_2 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 174 1210195 48719226 = (2428400, 117816748) := by decide +kernel
private theorem w17ProjectionD11Device61_right_3 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 148 2428400 117816748 = (3215290, 182764293) := by decide +kernel
private theorem w17ProjectionD11Device61_right_4 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 122 3215290 182764293 = (3571807, 221232902) := by decide +kernel
private theorem w17ProjectionD11Device61_right_5 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 96 3571807 221232902 = (3608635, 226061503) := by decide +kernel
private theorem w17ProjectionD11Device61_right_6 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 70 3608635 226061503 = (3608635, 226061503) := by decide +kernel
private theorem w17ProjectionD11Device61_right_7 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 44 3608635 226061503 = (3608635, 226061503) := by decide +kernel
private theorem w17ProjectionD11Device61_right_8 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 26 18 3608635 226061503 = (3608635, 226061503) := by decide +kernel
private theorem w17ProjectionD11Device61_right_9 : pluckerChunk 154 49 49 21 203 35 25 cML_w17ProjectionD11Device61_right rIL_w17ProjectionD11Device61_right 638 18 0 3608635 226061503 = (3608635, 226061503) := by decide +kernel
private theorem w17ProjectionD11Device61_right : pluckerUGFast 154 49 49 21 203 35 = (3608635, 226061503) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device61_right root_w17ProjectionD11Device61_right cm_w17ProjectionD11Device61_right rl_w17ProjectionD11Device61_right
  rw [show 49 + 203 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_0]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_1]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_2]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_3]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_4]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_5]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_6]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_7]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_right_8]
  exact w17ProjectionD11Device61_right_9
private def cML_w17ProjectionD11Device61_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_w17ProjectionD11Device61_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem cMF_w17ProjectionD11Device61_left : cFastB 49 49 21 203 49 49 = 638 := by decide +kernel
private theorem root_w17ProjectionD11Device61_left : Nat.sqrt 638 = 25 := by decide +kernel
private theorem cm_w17ProjectionD11Device61_left : buildCMid 49 49 21 203 (nmin (154 + 1) 49) 0 = cML_w17ProjectionD11Device61_left := by decide +kernel
private theorem rl_w17ProjectionD11Device61_left : buildRInf 0 638 200 1 = rIL_w17ProjectionD11Device61_left := by decide +kernel
private theorem w17ProjectionD11Device61_left_0 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 226 0 0 = (247023, 699915) := by decide +kernel
private theorem w17ProjectionD11Device61_left_1 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 200 247023 699915 = (1653480, 8439078) := by decide +kernel
private theorem w17ProjectionD11Device61_left_2 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 174 1653480 8439078 = (3583297, 35666715) := by decide +kernel
private theorem w17ProjectionD11Device61_left_3 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 148 3583297 35666715 = (5166603, 90081081) := by decide +kernel
private theorem w17ProjectionD11Device61_left_4 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 122 5166603 90081081 = (6322615, 159182490) := by decide +kernel
private theorem w17ProjectionD11Device61_left_5 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 96 6322615 159182490 = (7047340, 220900051) := by decide +kernel
private theorem w17ProjectionD11Device61_left_6 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 70 7047340 220900051 = (7355440, 254616998) := by decide +kernel
private theorem w17ProjectionD11Device61_left_7 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 44 7355440 254616998 = (7392928, 259537204) := by decide +kernel
private theorem w17ProjectionD11Device61_left_8 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 26 18 7392928 259537204 = (7392928, 259537204) := by decide +kernel
private theorem w17ProjectionD11Device61_left_9 : pluckerChunk 154 49 49 21 203 0 25 cML_w17ProjectionD11Device61_left rIL_w17ProjectionD11Device61_left 638 18 0 7392928 259537204 = (7392928, 259537204) := by decide +kernel
private theorem w17ProjectionD11Device61_left : pluckerUGFast 154 49 49 21 203 0 = (7392928, 259537204) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device61_left root_w17ProjectionD11Device61_left cm_w17ProjectionD11Device61_left rl_w17ProjectionD11Device61_left
  rw [show 49 + 203 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_0]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_1]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_2]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_3]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_4]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_5]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_6]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_7]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device61_left_8]
  exact w17ProjectionD11Device61_left_9
theorem w17ProjectionD11Device61_ok : proved 2751 2900 w17ProjectionD11Device61 := by
  change skewCheck 2751 2900 354 0 ⟨113,154,49,49,21,35,106⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device61_count w17ProjectionD11Device61_rank w17ProjectionD11Device61_left w17ProjectionD11Device61_right (by decide +kernel)

def w17ProjectionD11Device62 : Device := ⟨⟨97,133,39,39,15,27,108⟩, 354, 0⟩
private theorem w17ProjectionD11Device62_count : triStatsFast 133 39 39 15 = (45800, 3477600, 1129440) := by decide +kernel
private theorem w17ProjectionD11Device62_rank_0 : triRankChunk 97 39 39 15 70 64 0 = 294517 := by decide +kernel
private theorem w17ProjectionD11Device62_rank_1 : triRankChunk 97 39 39 15 64 0 294517 = 1301556 := by decide +kernel
private theorem w17ProjectionD11Device62_rank : triRankFastB 97 133 39 39 15 = 1301556 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device62_rank_0]
  exact w17ProjectionD11Device62_rank_1
private def cML_w17ProjectionD11Device62_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_w17ProjectionD11Device62_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_w17ProjectionD11Device62_right : cFastB 39 39 15 172 39 39 = 400 := by decide +kernel
private theorem root_w17ProjectionD11Device62_right : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_w17ProjectionD11Device62_right : buildCMid 39 39 15 172 (nmin (133 + 1) 39) 0 = cML_w17ProjectionD11Device62_right := by decide +kernel
private theorem rl_w17ProjectionD11Device62_right : buildRInf 27 400 200 1 = rIL_w17ProjectionD11Device62_right := by decide +kernel
private theorem w17ProjectionD11Device62_right_0 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 185 0 0 = (164031, 4895232) := by decide +kernel
private theorem w17ProjectionD11Device62_right_1 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 159 164031 4895232 = (881726, 30391034) := by decide +kernel
private theorem w17ProjectionD11Device62_right_2 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 133 881726 30391034 = (1468130, 64110070) := by decide +kernel
private theorem w17ProjectionD11Device62_right_3 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 107 1468130 64110070 = (1784134, 90330913) := by decide +kernel
private theorem w17ProjectionD11Device62_right_4 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 81 1784134 90330913 = (1850474, 97363391) := by decide +kernel
private theorem w17ProjectionD11Device62_right_5 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 55 1850474 97363391 = (1850474, 97363391) := by decide +kernel
private theorem w17ProjectionD11Device62_right_6 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 29 1850474 97363391 = (1850474, 97363391) := by decide +kernel
private theorem w17ProjectionD11Device62_right_7 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 26 3 1850474 97363391 = (1850474, 97363391) := by decide +kernel
private theorem w17ProjectionD11Device62_right_8 : pluckerChunk 133 39 39 15 172 27 20 cML_w17ProjectionD11Device62_right rIL_w17ProjectionD11Device62_right 400 3 0 1850474 97363391 = (1850474, 97363391) := by decide +kernel
private theorem w17ProjectionD11Device62_right : pluckerUGFast 133 39 39 15 172 27 = (1850474, 97363391) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device62_right root_w17ProjectionD11Device62_right cm_w17ProjectionD11Device62_right rl_w17ProjectionD11Device62_right
  rw [show 39 + 172 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_0]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_1]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_2]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_3]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_4]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_5]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_6]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_right_7]
  exact w17ProjectionD11Device62_right_8
private def cML_w17ProjectionD11Device62_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_w17ProjectionD11Device62_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380]
private theorem cMF_w17ProjectionD11Device62_left : cFastB 39 39 15 172 39 39 = 400 := by decide +kernel
private theorem root_w17ProjectionD11Device62_left : Nat.sqrt 400 = 20 := by decide +kernel
private theorem cm_w17ProjectionD11Device62_left : buildCMid 39 39 15 172 (nmin (133 + 1) 39) 0 = cML_w17ProjectionD11Device62_left := by decide +kernel
private theorem rl_w17ProjectionD11Device62_left : buildRInf 0 400 200 1 = rIL_w17ProjectionD11Device62_left := by decide +kernel
private theorem w17ProjectionD11Device62_left_0 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 185 0 0 = (210714, 597750) := by decide +kernel
private theorem w17ProjectionD11Device62_left_1 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 159 210714 597750 = (1188794, 7053864) := by decide +kernel
private theorem w17ProjectionD11Device62_left_2 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 133 1188794 7053864 = (2152826, 27620476) := by decide +kernel
private theorem w17ProjectionD11Device62_left_3 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 107 2152826 27620476 = (2856646, 59910396) := by decide +kernel
private theorem w17ProjectionD11Device62_left_4 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 81 2856646 59910396 = (3290066, 90807756) := by decide +kernel
private theorem w17ProjectionD11Device62_left_5 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 55 3290066 90807756 = (3459950, 107003973) := by decide +kernel
private theorem w17ProjectionD11Device62_left_6 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 29 3459950 107003973 = (3472206, 108428596) := by decide +kernel
private theorem w17ProjectionD11Device62_left_7 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 26 3 3472206 108428596 = (3472206, 108428596) := by decide +kernel
private theorem w17ProjectionD11Device62_left_8 : pluckerChunk 133 39 39 15 172 0 20 cML_w17ProjectionD11Device62_left rIL_w17ProjectionD11Device62_left 400 3 0 3472206 108428596 = (3472206, 108428596) := by decide +kernel
private theorem w17ProjectionD11Device62_left : pluckerUGFast 133 39 39 15 172 0 = (3472206, 108428596) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device62_left root_w17ProjectionD11Device62_left cm_w17ProjectionD11Device62_left rl_w17ProjectionD11Device62_left
  rw [show 39 + 172 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_0]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_1]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_2]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_3]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_4]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_5]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_6]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device62_left_7]
  exact w17ProjectionD11Device62_left_8
theorem w17ProjectionD11Device62_ok : proved 2751 2900 w17ProjectionD11Device62 := by
  change skewCheck 2751 2900 354 0 ⟨97,133,39,39,15,27,108⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device62_count w17ProjectionD11Device62_rank w17ProjectionD11Device62_left w17ProjectionD11Device62_right (by decide +kernel)

def w17ProjectionD11Device63 : Device := ⟨⟨70,95,30,30,13,10,60⟩, 354, 0⟩
private theorem w17ProjectionD11Device63_count : triStatsFast 95 30 30 13 = (20412, 1117221, 391125) := by decide +kernel
private theorem w17ProjectionD11Device63_rank_0 : triRankChunk 70 30 30 13 70 26 0 = 275355 := by decide +kernel
private theorem w17ProjectionD11Device63_rank_1 : triRankChunk 70 30 30 13 26 0 275355 = 420259 := by decide +kernel
private theorem w17ProjectionD11Device63_rank : triRankFastB 70 95 30 30 13 = 420259 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device63_rank_0]
  exact w17ProjectionD11Device63_rank_1
private def cML_w17ProjectionD11Device63_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w17ProjectionD11Device63_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem cMF_w17ProjectionD11Device63_right : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem root_w17ProjectionD11Device63_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w17ProjectionD11Device63_right : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_w17ProjectionD11Device63_right := by decide +kernel
private theorem rl_w17ProjectionD11Device63_right : buildRInf 10 252 200 1 = rIL_w17ProjectionD11Device63_right := by decide +kernel
private theorem w17ProjectionD11Device63_right_0 : pluckerChunk 95 30 30 13 125 10 15 cML_w17ProjectionD11Device63_right rIL_w17ProjectionD11Device63_right 252 26 129 0 0 = (127722, 1641450) := by decide +kernel
private theorem w17ProjectionD11Device63_right_1 : pluckerChunk 95 30 30 13 125 10 15 cML_w17ProjectionD11Device63_right rIL_w17ProjectionD11Device63_right 252 26 103 127722 1641450 = (500718, 9970807) := by decide +kernel
private theorem w17ProjectionD11Device63_right_2 : pluckerChunk 95 30 30 13 125 10 15 cML_w17ProjectionD11Device63_right rIL_w17ProjectionD11Device63_right 252 26 77 500718 9970807 = (714412, 20009329) := by decide +kernel
private theorem w17ProjectionD11Device63_right_3 : pluckerChunk 95 30 30 13 125 10 15 cML_w17ProjectionD11Device63_right rIL_w17ProjectionD11Device63_right 252 26 51 714412 20009329 = (765689, 23577465) := by decide +kernel
private theorem w17ProjectionD11Device63_right_4 : pluckerChunk 95 30 30 13 125 10 15 cML_w17ProjectionD11Device63_right rIL_w17ProjectionD11Device63_right 252 26 25 765689 23577465 = (765689, 23577465) := by decide +kernel
private theorem w17ProjectionD11Device63_right_5 : pluckerChunk 95 30 30 13 125 10 15 cML_w17ProjectionD11Device63_right rIL_w17ProjectionD11Device63_right 252 25 0 765689 23577465 = (765689, 23577465) := by decide +kernel
private theorem w17ProjectionD11Device63_right : pluckerUGFast 95 30 30 13 125 10 = (765689, 23577465) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device63_right root_w17ProjectionD11Device63_right cm_w17ProjectionD11Device63_right rl_w17ProjectionD11Device63_right
  rw [show 30 + 125 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_right_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_right_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_right_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_right_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_right_4]
  exact w17ProjectionD11Device63_right_5
private def cML_w17ProjectionD11Device63_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w17ProjectionD11Device63_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240]
private theorem cMF_w17ProjectionD11Device63_left : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem root_w17ProjectionD11Device63_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w17ProjectionD11Device63_left : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_w17ProjectionD11Device63_left := by decide +kernel
private theorem rl_w17ProjectionD11Device63_left : buildRInf 0 252 200 1 = rIL_w17ProjectionD11Device63_left := by decide +kernel
private theorem w17ProjectionD11Device63_left_0 : pluckerChunk 95 30 30 13 125 0 15 cML_w17ProjectionD11Device63_left rIL_w17ProjectionD11Device63_left 252 26 129 0 0 = (145012, 412880) := by decide +kernel
private theorem w17ProjectionD11Device63_left_1 : pluckerChunk 95 30 30 13 125 0 15 cML_w17ProjectionD11Device63_left rIL_w17ProjectionD11Device63_left 252 26 103 145012 412880 = (607102, 4521672) := by decide +kernel
private theorem w17ProjectionD11Device63_left_2 : pluckerChunk 95 30 30 13 125 0 15 cML_w17ProjectionD11Device63_left rIL_w17ProjectionD11Device63_left 252 26 77 607102 4521672 = (935768, 14249718) := by decide +kernel
private theorem w17ProjectionD11Device63_left_3 : pluckerChunk 95 30 30 13 125 0 15 cML_w17ProjectionD11Device63_left rIL_w17ProjectionD11Device63_left 252 26 51 935768 14249718 = (1094412, 22855007) := by decide +kernel
private theorem w17ProjectionD11Device63_left_4 : pluckerChunk 95 30 30 13 125 0 15 cML_w17ProjectionD11Device63_left rIL_w17ProjectionD11Device63_left 252 26 25 1094412 22855007 = (1116984, 24549470) := by decide +kernel
private theorem w17ProjectionD11Device63_left_5 : pluckerChunk 95 30 30 13 125 0 15 cML_w17ProjectionD11Device63_left rIL_w17ProjectionD11Device63_left 252 25 0 1116984 24549470 = (1116984, 24549470) := by decide +kernel
private theorem w17ProjectionD11Device63_left : pluckerUGFast 95 30 30 13 125 0 = (1116984, 24549470) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device63_left root_w17ProjectionD11Device63_left cm_w17ProjectionD11Device63_left rl_w17ProjectionD11Device63_left
  rw [show 30 + 125 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_left_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_left_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_left_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_left_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device63_left_4]
  exact w17ProjectionD11Device63_left_5
theorem w17ProjectionD11Device63_ok : proved 2751 2900 w17ProjectionD11Device63 := by
  change skewCheck 2751 2900 354 0 ⟨70,95,30,30,13,10,60⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device63_count w17ProjectionD11Device63_rank w17ProjectionD11Device63_left w17ProjectionD11Device63_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device64 : Device := ⟨⟨60,82,25,25,10,9,68⟩, 354, 0⟩
private theorem w17ProjectionD11Device64_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w17ProjectionD11Device64_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w17ProjectionD11Device64_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w17ProjectionD11Device64_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device64_rank_0]
  exact w17ProjectionD11Device64_rank_1
private def cML_w17ProjectionD11Device64_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device64_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_w17ProjectionD11Device64_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device64_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device64_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device64_right := by decide +kernel
private theorem rl_w17ProjectionD11Device64_right : buildRInf 9 176 200 1 = rIL_w17ProjectionD11Device64_right := by decide +kernel
private theorem w17ProjectionD11Device64_right_0 : pluckerChunk 82 25 25 10 107 9 13 cML_w17ProjectionD11Device64_right rIL_w17ProjectionD11Device64_right 176 26 106 0 0 = (106131, 1263224) := by decide +kernel
private theorem w17ProjectionD11Device64_right_1 : pluckerChunk 82 25 25 10 107 9 13 cML_w17ProjectionD11Device64_right rIL_w17ProjectionD11Device64_right 176 26 80 106131 1263224 = (309408, 6344613) := by decide +kernel
private theorem w17ProjectionD11Device64_right_2 : pluckerChunk 82 25 25 10 107 9 13 cML_w17ProjectionD11Device64_right rIL_w17ProjectionD11Device64_right 176 26 54 309408 6344613 = (393791, 10517764) := by decide +kernel
private theorem w17ProjectionD11Device64_right_3 : pluckerChunk 82 25 25 10 107 9 13 cML_w17ProjectionD11Device64_right rIL_w17ProjectionD11Device64_right 176 26 28 393791 10517764 = (397646, 10787099) := by decide +kernel
private theorem w17ProjectionD11Device64_right_4 : pluckerChunk 82 25 25 10 107 9 13 cML_w17ProjectionD11Device64_right rIL_w17ProjectionD11Device64_right 176 26 2 397646 10787099 = (397646, 10787099) := by decide +kernel
private theorem w17ProjectionD11Device64_right_5 : pluckerChunk 82 25 25 10 107 9 13 cML_w17ProjectionD11Device64_right rIL_w17ProjectionD11Device64_right 176 2 0 397646 10787099 = (397646, 10787099) := by decide +kernel
private theorem w17ProjectionD11Device64_right : pluckerUGFast 82 25 25 10 107 9 = (397646, 10787099) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device64_right root_w17ProjectionD11Device64_right cm_w17ProjectionD11Device64_right rl_w17ProjectionD11Device64_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_right_4]
  exact w17ProjectionD11Device64_right_5
private def cML_w17ProjectionD11Device64_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w17ProjectionD11Device64_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_w17ProjectionD11Device64_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w17ProjectionD11Device64_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w17ProjectionD11Device64_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w17ProjectionD11Device64_left := by decide +kernel
private theorem rl_w17ProjectionD11Device64_left : buildRInf 0 176 200 1 = rIL_w17ProjectionD11Device64_left := by decide +kernel
private theorem w17ProjectionD11Device64_left_0 : pluckerChunk 82 25 25 10 107 0 13 cML_w17ProjectionD11Device64_left rIL_w17ProjectionD11Device64_left 176 26 106 0 0 = (121613, 349557) := by decide +kernel
private theorem w17ProjectionD11Device64_left_1 : pluckerChunk 82 25 25 10 107 0 13 cML_w17ProjectionD11Device64_left rIL_w17ProjectionD11Device64_left 176 26 80 121613 349557 = (387636, 3483920) := by decide +kernel
private theorem w17ProjectionD11Device64_left_2 : pluckerChunk 82 25 25 10 107 0 13 cML_w17ProjectionD11Device64_left rIL_w17ProjectionD11Device64_left 176 26 54 387636 3483920 = (541894, 8883262) := by decide +kernel
private theorem w17ProjectionD11Device64_left_3 : pluckerChunk 82 25 25 10 107 0 13 cML_w17ProjectionD11Device64_left rIL_w17ProjectionD11Device64_left 176 26 28 541894 8883262 = (582962, 11242212) := by decide +kernel
private theorem w17ProjectionD11Device64_left_4 : pluckerChunk 82 25 25 10 107 0 13 cML_w17ProjectionD11Device64_left rIL_w17ProjectionD11Device64_left 176 26 2 582962 11242212 = (583055, 11249487) := by decide +kernel
private theorem w17ProjectionD11Device64_left_5 : pluckerChunk 82 25 25 10 107 0 13 cML_w17ProjectionD11Device64_left rIL_w17ProjectionD11Device64_left 176 2 0 583055 11249487 = (583055, 11249487) := by decide +kernel
private theorem w17ProjectionD11Device64_left : pluckerUGFast 82 25 25 10 107 0 = (583055, 11249487) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device64_left root_w17ProjectionD11Device64_left cm_w17ProjectionD11Device64_left rl_w17ProjectionD11Device64_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device64_left_4]
  exact w17ProjectionD11Device64_left_5
theorem w17ProjectionD11Device64_ok : proved 2751 2900 w17ProjectionD11Device64 := by
  change skewCheck 2751 2900 354 0 ⟨60,82,25,25,10,9,68⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device64_count w17ProjectionD11Device64_rank w17ProjectionD11Device64_left w17ProjectionD11Device64_right (by decide +kernel)

def w17ProjectionD11Device65 : Device := ⟨⟨52,71,21,21,8,7,79⟩, 354, 0⟩
private theorem w17ProjectionD11Device65_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w17ProjectionD11Device65_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w17ProjectionD11Device65_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w17ProjectionD11Device65_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device65_rank_0]
  exact w17ProjectionD11Device65_rank_1
private def cML_w17ProjectionD11Device65_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device65_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_w17ProjectionD11Device65_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device65_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device65_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device65_right := by decide +kernel
private theorem rl_w17ProjectionD11Device65_right : buildRInf 7 126 200 1 = rIL_w17ProjectionD11Device65_right := by decide +kernel
private theorem w17ProjectionD11Device65_right_0 : pluckerChunk 71 21 21 8 92 7 11 cML_w17ProjectionD11Device65_right rIL_w17ProjectionD11Device65_right 126 26 87 0 0 = (82832, 872008) := by decide +kernel
private theorem w17ProjectionD11Device65_right_1 : pluckerChunk 71 21 21 8 92 7 11 cML_w17ProjectionD11Device65_right rIL_w17ProjectionD11Device65_right 126 26 61 82832 872008 = (193852, 3772269) := by decide +kernel
private theorem w17ProjectionD11Device65_right_2 : pluckerChunk 71 21 21 8 92 7 11 cML_w17ProjectionD11Device65_right rIL_w17ProjectionD11Device65_right 126 26 35 193852 3772269 = (222027, 5137194) := by decide +kernel
private theorem w17ProjectionD11Device65_right_3 : pluckerChunk 71 21 21 8 92 7 11 cML_w17ProjectionD11Device65_right rIL_w17ProjectionD11Device65_right 126 26 9 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem w17ProjectionD11Device65_right_4 : pluckerChunk 71 21 21 8 92 7 11 cML_w17ProjectionD11Device65_right rIL_w17ProjectionD11Device65_right 126 9 0 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem w17ProjectionD11Device65_right : pluckerUGFast 71 21 21 8 92 7 = (222027, 5137194) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device65_right root_w17ProjectionD11Device65_right cm_w17ProjectionD11Device65_right rl_w17ProjectionD11Device65_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_right_3]
  exact w17ProjectionD11Device65_right_4
private def cML_w17ProjectionD11Device65_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device65_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w17ProjectionD11Device65_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device65_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device65_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w17ProjectionD11Device65_left := by decide +kernel
private theorem rl_w17ProjectionD11Device65_left : buildRInf 0 126 200 1 = rIL_w17ProjectionD11Device65_left := by decide +kernel
private theorem w17ProjectionD11Device65_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device65_left rIL_w17ProjectionD11Device65_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w17ProjectionD11Device65_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device65_left rIL_w17ProjectionD11Device65_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w17ProjectionD11Device65_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device65_left rIL_w17ProjectionD11Device65_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w17ProjectionD11Device65_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device65_left rIL_w17ProjectionD11Device65_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w17ProjectionD11Device65_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w17ProjectionD11Device65_left rIL_w17ProjectionD11Device65_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w17ProjectionD11Device65_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device65_left root_w17ProjectionD11Device65_left cm_w17ProjectionD11Device65_left rl_w17ProjectionD11Device65_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device65_left_3]
  exact w17ProjectionD11Device65_left_4
theorem w17ProjectionD11Device65_ok : proved 2751 2900 w17ProjectionD11Device65 := by
  change skewCheck 2751 2900 354 0 ⟨52,71,21,21,8,7,79⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device65_count w17ProjectionD11Device65_rank w17ProjectionD11Device65_left w17ProjectionD11Device65_right (by decide +kernel)

def w17ProjectionD11Device66 : Device := ⟨⟨44,60,18,18,7,3,62⟩, 319, 0⟩
private theorem w17ProjectionD11Device66_count : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem w17ProjectionD11Device66_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem w17ProjectionD11Device66_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device66_rank_0
private def cML_w17ProjectionD11Device66_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device66_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92]
private theorem cMF_w17ProjectionD11Device66_right : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device66_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device66_right : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w17ProjectionD11Device66_right := by decide +kernel
private theorem rl_w17ProjectionD11Device66_right : buildRInf 3 96 200 1 = rIL_w17ProjectionD11Device66_right := by decide +kernel
private theorem w17ProjectionD11Device66_right_0 : pluckerChunk 60 18 18 7 78 3 9 cML_w17ProjectionD11Device66_right rIL_w17ProjectionD11Device66_right 96 26 70 0 0 = (63555, 446917) := by decide +kernel
private theorem w17ProjectionD11Device66_right_1 : pluckerChunk 60 18 18 7 78 3 9 cML_w17ProjectionD11Device66_right rIL_w17ProjectionD11Device66_right 96 26 44 63555 446917 = (130552, 1996648) := by decide +kernel
private theorem w17ProjectionD11Device66_right_2 : pluckerChunk 60 18 18 7 78 3 9 cML_w17ProjectionD11Device66_right rIL_w17ProjectionD11Device66_right 96 26 18 130552 1996648 = (140381, 2425278) := by decide +kernel
private theorem w17ProjectionD11Device66_right_3 : pluckerChunk 60 18 18 7 78 3 9 cML_w17ProjectionD11Device66_right rIL_w17ProjectionD11Device66_right 96 18 0 140381 2425278 = (140381, 2425278) := by decide +kernel
private theorem w17ProjectionD11Device66_right : pluckerUGFast 60 18 18 7 78 3 = (140381, 2425278) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device66_right root_w17ProjectionD11Device66_right cm_w17ProjectionD11Device66_right rl_w17ProjectionD11Device66_right
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device66_right_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device66_right_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device66_right_2]
  exact w17ProjectionD11Device66_right_3
private def cML_w17ProjectionD11Device66_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device66_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w17ProjectionD11Device66_left : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device66_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device66_left : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w17ProjectionD11Device66_left := by decide +kernel
private theorem rl_w17ProjectionD11Device66_left : buildRInf 0 96 200 1 = rIL_w17ProjectionD11Device66_left := by decide +kernel
private theorem w17ProjectionD11Device66_left_0 : pluckerChunk 60 18 18 7 78 0 9 cML_w17ProjectionD11Device66_left rIL_w17ProjectionD11Device66_left 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem w17ProjectionD11Device66_left_1 : pluckerChunk 60 18 18 7 78 0 9 cML_w17ProjectionD11Device66_left rIL_w17ProjectionD11Device66_left 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem w17ProjectionD11Device66_left_2 : pluckerChunk 60 18 18 7 78 0 9 cML_w17ProjectionD11Device66_left rIL_w17ProjectionD11Device66_left 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem w17ProjectionD11Device66_left_3 : pluckerChunk 60 18 18 7 78 0 9 cML_w17ProjectionD11Device66_left rIL_w17ProjectionD11Device66_left 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem w17ProjectionD11Device66_left : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device66_left root_w17ProjectionD11Device66_left cm_w17ProjectionD11Device66_left rl_w17ProjectionD11Device66_left
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device66_left_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device66_left_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device66_left_2]
  exact w17ProjectionD11Device66_left_3
theorem w17ProjectionD11Device66_ok : proved 2751 2900 w17ProjectionD11Device66 := by
  change skewCheck 2751 2900 319 0 ⟨44,60,18,18,7,3,62⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device66_count w17ProjectionD11Device66_rank w17ProjectionD11Device66_left w17ProjectionD11Device66_right (by decide +kernel)

def w17ProjectionD11Device67 : Device := ⟨⟨39,53,16,16,6,2,71⟩, 354, 0⟩
private theorem w17ProjectionD11Device67_count : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem w17ProjectionD11Device67_rank_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem w17ProjectionD11Device67_rank : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device67_rank_0
private def cML_w17ProjectionD11Device67_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w17ProjectionD11Device67_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_w17ProjectionD11Device67_right : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_w17ProjectionD11Device67_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device67_right : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_w17ProjectionD11Device67_right := by decide +kernel
private theorem rl_w17ProjectionD11Device67_right : buildRInf 2 77 200 1 = rIL_w17ProjectionD11Device67_right := by decide +kernel
private theorem w17ProjectionD11Device67_right_0 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device67_right rIL_w17ProjectionD11Device67_right 77 26 59 0 0 = (48695, 315255) := by decide +kernel
private theorem w17ProjectionD11Device67_right_1 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device67_right rIL_w17ProjectionD11Device67_right 77 26 33 48695 315255 = (89450, 1249396) := by decide +kernel
private theorem w17ProjectionD11Device67_right_2 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device67_right rIL_w17ProjectionD11Device67_right 77 26 7 89450 1249396 = (91994, 1356685) := by decide +kernel
private theorem w17ProjectionD11Device67_right_3 : pluckerChunk 53 16 16 6 69 2 8 cML_w17ProjectionD11Device67_right rIL_w17ProjectionD11Device67_right 77 7 0 91994 1356685 = (91994, 1356685) := by decide +kernel
private theorem w17ProjectionD11Device67_right : pluckerUGFast 53 16 16 6 69 2 = (91994, 1356685) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device67_right root_w17ProjectionD11Device67_right cm_w17ProjectionD11Device67_right rl_w17ProjectionD11Device67_right
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device67_right_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device67_right_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device67_right_2]
  exact w17ProjectionD11Device67_right_3
private def cML_w17ProjectionD11Device67_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w17ProjectionD11Device67_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w17ProjectionD11Device67_left : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_w17ProjectionD11Device67_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w17ProjectionD11Device67_left : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_w17ProjectionD11Device67_left := by decide +kernel
private theorem rl_w17ProjectionD11Device67_left : buildRInf 0 77 200 1 = rIL_w17ProjectionD11Device67_left := by decide +kernel
private theorem w17ProjectionD11Device67_left_0 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device67_left rIL_w17ProjectionD11Device67_left 77 26 59 0 0 = (51940, 202467) := by decide +kernel
private theorem w17ProjectionD11Device67_left_1 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device67_left rIL_w17ProjectionD11Device67_left 77 26 33 51940 202467 = (101411, 1141052) := by decide +kernel
private theorem w17ProjectionD11Device67_left_2 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device67_left rIL_w17ProjectionD11Device67_left 77 26 7 101411 1141052 = (107360, 1371795) := by decide +kernel
private theorem w17ProjectionD11Device67_left_3 : pluckerChunk 53 16 16 6 69 0 8 cML_w17ProjectionD11Device67_left rIL_w17ProjectionD11Device67_left 77 7 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem w17ProjectionD11Device67_left : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device67_left root_w17ProjectionD11Device67_left cm_w17ProjectionD11Device67_left rl_w17ProjectionD11Device67_left
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device67_left_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device67_left_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device67_left_2]
  exact w17ProjectionD11Device67_left_3
theorem w17ProjectionD11Device67_ok : proved 2751 2900 w17ProjectionD11Device67 := by
  change skewCheck 2751 2900 354 0 ⟨39,53,16,16,6,2,71⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device67_count w17ProjectionD11Device67_rank w17ProjectionD11Device67_left w17ProjectionD11Device67_right (by decide +kernel)

def w17ProjectionD11Device68 : Device := ⟨⟨36,49,14,14,5,1,79⟩, 354, 0⟩
private theorem w17ProjectionD11Device68_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem w17ProjectionD11Device68_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem w17ProjectionD11Device68_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device68_rank_0
private def cML_w17ProjectionD11Device68_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w17ProjectionD11Device68_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_w17ProjectionD11Device68_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w17ProjectionD11Device68_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device68_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w17ProjectionD11Device68_right := by decide +kernel
private theorem rl_w17ProjectionD11Device68_right : buildRInf 1 60 200 1 = rIL_w17ProjectionD11Device68_right := by decide +kernel
private theorem w17ProjectionD11Device68_right_0 : pluckerChunk 49 14 14 5 63 1 7 cML_w17ProjectionD11Device68_right rIL_w17ProjectionD11Device68_right 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem w17ProjectionD11Device68_right_1 : pluckerChunk 49 14 14 5 63 1 7 cML_w17ProjectionD11Device68_right rIL_w17ProjectionD11Device68_right 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem w17ProjectionD11Device68_right_2 : pluckerChunk 49 14 14 5 63 1 7 cML_w17ProjectionD11Device68_right rIL_w17ProjectionD11Device68_right 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
private theorem w17ProjectionD11Device68_right : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device68_right root_w17ProjectionD11Device68_right cm_w17ProjectionD11Device68_right rl_w17ProjectionD11Device68_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device68_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device68_right_1]
  exact w17ProjectionD11Device68_right_2
private def cML_w17ProjectionD11Device68_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w17ProjectionD11Device68_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w17ProjectionD11Device68_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w17ProjectionD11Device68_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device68_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w17ProjectionD11Device68_left := by decide +kernel
private theorem rl_w17ProjectionD11Device68_left : buildRInf 0 60 200 1 = rIL_w17ProjectionD11Device68_left := by decide +kernel
private theorem w17ProjectionD11Device68_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w17ProjectionD11Device68_left rIL_w17ProjectionD11Device68_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w17ProjectionD11Device68_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w17ProjectionD11Device68_left rIL_w17ProjectionD11Device68_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w17ProjectionD11Device68_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w17ProjectionD11Device68_left rIL_w17ProjectionD11Device68_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w17ProjectionD11Device68_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device68_left root_w17ProjectionD11Device68_left cm_w17ProjectionD11Device68_left rl_w17ProjectionD11Device68_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device68_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device68_left_1]
  exact w17ProjectionD11Device68_left_2
theorem w17ProjectionD11Device68_ok : proved 2751 2900 w17ProjectionD11Device68 := by
  change skewCheck 2751 2900 354 0 ⟨36,49,14,14,5,1,79⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device68_count w17ProjectionD11Device68_rank w17ProjectionD11Device68_left w17ProjectionD11Device68_right (by decide +kernel)

def w17ProjectionD11Device69 : Device := ⟨⟨32,44,13,13,5,0,64⟩, 354, 0⟩
private theorem w17ProjectionD11Device69_count : triStatsFast 44 13 13 5 = (2079, 52236, 16846) := by decide +kernel
private theorem w17ProjectionD11Device69_rank_0 : triRankChunk 32 13 13 5 45 0 0 = 19749 := by decide +kernel
private theorem w17ProjectionD11Device69_rank : triRankFastB 32 44 13 13 5 = 19749 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device69_rank_0
private def cML_w17ProjectionD11Device69_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w17ProjectionD11Device69_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w17ProjectionD11Device69_right : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_w17ProjectionD11Device69_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device69_right : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_w17ProjectionD11Device69_right := by decide +kernel
private theorem rl_w17ProjectionD11Device69_right : buildRInf 0 54 200 1 = rIL_w17ProjectionD11Device69_right := by decide +kernel
private theorem w17ProjectionD11Device69_right_0 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device69_right rIL_w17ProjectionD11Device69_right 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem w17ProjectionD11Device69_right_1 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device69_right rIL_w17ProjectionD11Device69_right 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem w17ProjectionD11Device69_right_2 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device69_right rIL_w17ProjectionD11Device69_right 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem w17ProjectionD11Device69_right : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device69_right root_w17ProjectionD11Device69_right cm_w17ProjectionD11Device69_right rl_w17ProjectionD11Device69_right
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device69_right_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device69_right_1]
  exact w17ProjectionD11Device69_right_2
private def cML_w17ProjectionD11Device69_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w17ProjectionD11Device69_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w17ProjectionD11Device69_left : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_w17ProjectionD11Device69_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device69_left : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_w17ProjectionD11Device69_left := by decide +kernel
private theorem rl_w17ProjectionD11Device69_left : buildRInf 0 54 200 1 = rIL_w17ProjectionD11Device69_left := by decide +kernel
private theorem w17ProjectionD11Device69_left_0 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device69_left rIL_w17ProjectionD11Device69_left 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem w17ProjectionD11Device69_left_1 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device69_left rIL_w17ProjectionD11Device69_left 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem w17ProjectionD11Device69_left_2 : pluckerChunk 44 13 13 5 57 0 7 cML_w17ProjectionD11Device69_left rIL_w17ProjectionD11Device69_left 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem w17ProjectionD11Device69_left : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device69_left root_w17ProjectionD11Device69_left cm_w17ProjectionD11Device69_left rl_w17ProjectionD11Device69_left
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device69_left_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device69_left_1]
  exact w17ProjectionD11Device69_left_2
theorem w17ProjectionD11Device69_ok : proved 2751 2900 w17ProjectionD11Device69 := by
  change skewCheck 2751 2900 354 0 ⟨32,44,13,13,5,0,64⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device69_count w17ProjectionD11Device69_rank w17ProjectionD11Device69_left w17ProjectionD11Device69_right (by decide +kernel)

def w17ProjectionD11Device70 : Device := ⟨⟨33,45,13,13,4,0,93⟩, 354, 0⟩
private theorem w17ProjectionD11Device70_count : triStatsFast 45 13 13 4 = (1975, 50600, 15485) := by decide +kernel
private theorem w17ProjectionD11Device70_rank_0 : triRankChunk 33 13 13 4 46 0 0 = 19650 := by decide +kernel
private theorem w17ProjectionD11Device70_rank : triRankFastB 33 45 13 13 4 = 19650 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device70_rank_0
private def cML_w17ProjectionD11Device70_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w17ProjectionD11Device70_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w17ProjectionD11Device70_right : cFastB 13 13 4 58 13 13 = 50 := by decide +kernel
private theorem root_w17ProjectionD11Device70_right : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device70_right : buildCMid 13 13 4 58 (nmin (45 + 1) 13) 0 = cML_w17ProjectionD11Device70_right := by decide +kernel
private theorem rl_w17ProjectionD11Device70_right : buildRInf 0 50 200 1 = rIL_w17ProjectionD11Device70_right := by decide +kernel
private theorem w17ProjectionD11Device70_right_0 : pluckerChunk 45 13 13 4 58 0 7 cML_w17ProjectionD11Device70_right rIL_w17ProjectionD11Device70_right 50 26 45 0 0 = (31224, 151843) := by decide +kernel
private theorem w17ProjectionD11Device70_right_1 : pluckerChunk 45 13 13 4 58 0 7 cML_w17ProjectionD11Device70_right rIL_w17ProjectionD11Device70_right 50 26 19 31224 151843 = (50102, 551756) := by decide +kernel
private theorem w17ProjectionD11Device70_right_2 : pluckerChunk 45 13 13 4 58 0 7 cML_w17ProjectionD11Device70_right rIL_w17ProjectionD11Device70_right 50 19 0 50102 551756 = (50344, 561403) := by decide +kernel
private theorem w17ProjectionD11Device70_right : pluckerUGFast 45 13 13 4 58 0 = (50344, 561403) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device70_right root_w17ProjectionD11Device70_right cm_w17ProjectionD11Device70_right rl_w17ProjectionD11Device70_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device70_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device70_right_1]
  exact w17ProjectionD11Device70_right_2
private def cML_w17ProjectionD11Device70_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w17ProjectionD11Device70_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w17ProjectionD11Device70_left : cFastB 13 13 4 58 13 13 = 50 := by decide +kernel
private theorem root_w17ProjectionD11Device70_left : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device70_left : buildCMid 13 13 4 58 (nmin (45 + 1) 13) 0 = cML_w17ProjectionD11Device70_left := by decide +kernel
private theorem rl_w17ProjectionD11Device70_left : buildRInf 0 50 200 1 = rIL_w17ProjectionD11Device70_left := by decide +kernel
private theorem w17ProjectionD11Device70_left_0 : pluckerChunk 45 13 13 4 58 0 7 cML_w17ProjectionD11Device70_left rIL_w17ProjectionD11Device70_left 50 26 45 0 0 = (31224, 151843) := by decide +kernel
private theorem w17ProjectionD11Device70_left_1 : pluckerChunk 45 13 13 4 58 0 7 cML_w17ProjectionD11Device70_left rIL_w17ProjectionD11Device70_left 50 26 19 31224 151843 = (50102, 551756) := by decide +kernel
private theorem w17ProjectionD11Device70_left_2 : pluckerChunk 45 13 13 4 58 0 7 cML_w17ProjectionD11Device70_left rIL_w17ProjectionD11Device70_left 50 19 0 50102 551756 = (50344, 561403) := by decide +kernel
private theorem w17ProjectionD11Device70_left : pluckerUGFast 45 13 13 4 58 0 = (50344, 561403) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device70_left root_w17ProjectionD11Device70_left cm_w17ProjectionD11Device70_left rl_w17ProjectionD11Device70_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device70_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device70_left_1]
  exact w17ProjectionD11Device70_left_2
theorem w17ProjectionD11Device70_ok : proved 2751 2900 w17ProjectionD11Device70 := by
  change skewCheck 2751 2900 354 0 ⟨33,45,13,13,4,0,93⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device70_count w17ProjectionD11Device70_rank w17ProjectionD11Device70_left w17ProjectionD11Device70_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device71 : Device := ⟨⟨31,42,12,12,4,0,123⟩, 354, 0⟩
private theorem w17ProjectionD11Device71_count : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem w17ProjectionD11Device71_rank_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem w17ProjectionD11Device71_rank : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device71_rank_0
private def cML_w17ProjectionD11Device71_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD11Device71_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device71_right : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD11Device71_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device71_right : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_w17ProjectionD11Device71_right := by decide +kernel
private theorem rl_w17ProjectionD11Device71_right : buildRInf 0 45 200 1 = rIL_w17ProjectionD11Device71_right := by decide +kernel
private theorem w17ProjectionD11Device71_right_0 : pluckerChunk 42 12 12 4 54 0 6 cML_w17ProjectionD11Device71_right rIL_w17ProjectionD11Device71_right 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem w17ProjectionD11Device71_right_1 : pluckerChunk 42 12 12 4 54 0 6 cML_w17ProjectionD11Device71_right rIL_w17ProjectionD11Device71_right 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem w17ProjectionD11Device71_right_2 : pluckerChunk 42 12 12 4 54 0 6 cML_w17ProjectionD11Device71_right rIL_w17ProjectionD11Device71_right 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
private theorem w17ProjectionD11Device71_right : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device71_right root_w17ProjectionD11Device71_right cm_w17ProjectionD11Device71_right rl_w17ProjectionD11Device71_right
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device71_right_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device71_right_1]
  exact w17ProjectionD11Device71_right_2
private def cML_w17ProjectionD11Device71_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD11Device71_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device71_left : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD11Device71_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device71_left : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_w17ProjectionD11Device71_left := by decide +kernel
private theorem rl_w17ProjectionD11Device71_left : buildRInf 0 45 200 1 = rIL_w17ProjectionD11Device71_left := by decide +kernel
private theorem w17ProjectionD11Device71_left_0 : pluckerChunk 42 12 12 4 54 0 6 cML_w17ProjectionD11Device71_left rIL_w17ProjectionD11Device71_left 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem w17ProjectionD11Device71_left_1 : pluckerChunk 42 12 12 4 54 0 6 cML_w17ProjectionD11Device71_left rIL_w17ProjectionD11Device71_left 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem w17ProjectionD11Device71_left_2 : pluckerChunk 42 12 12 4 54 0 6 cML_w17ProjectionD11Device71_left rIL_w17ProjectionD11Device71_left 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
private theorem w17ProjectionD11Device71_left : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device71_left root_w17ProjectionD11Device71_left cm_w17ProjectionD11Device71_left rl_w17ProjectionD11Device71_left
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device71_left_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device71_left_1]
  exact w17ProjectionD11Device71_left_2
theorem w17ProjectionD11Device71_ok : proved 2751 2900 w17ProjectionD11Device71 := by
  change skewCheck 2751 2900 354 0 ⟨31,42,12,12,4,0,123⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device71_count w17ProjectionD11Device71_rank w17ProjectionD11Device71_left w17ProjectionD11Device71_right (by decide +kernel)

def w17ProjectionD11Device72 : Device := ⟨⟨30,41,11,11,4,0,166⟩, 354, 0⟩
private theorem w17ProjectionD11Device72_count : triStatsFast 41 11 11 4 = (1460, 33800, 9930) := by decide +kernel
private theorem w17ProjectionD11Device72_rank_0 : triRankChunk 30 11 11 4 42 0 0 = 13330 := by decide +kernel
private theorem w17ProjectionD11Device72_rank : triRankFastB 30 41 11 11 4 = 13330 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device72_rank_0
private def cML_w17ProjectionD11Device72_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_w17ProjectionD11Device72_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_w17ProjectionD11Device72_right : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_w17ProjectionD11Device72_right : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device72_right : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_w17ProjectionD11Device72_right := by decide +kernel
private theorem rl_w17ProjectionD11Device72_right : buildRInf 0 40 200 1 = rIL_w17ProjectionD11Device72_right := by decide +kernel
private theorem w17ProjectionD11Device72_right_0 : pluckerChunk 41 11 11 4 52 0 6 cML_w17ProjectionD11Device72_right rIL_w17ProjectionD11Device72_right 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem w17ProjectionD11Device72_right_1 : pluckerChunk 41 11 11 4 52 0 6 cML_w17ProjectionD11Device72_right rIL_w17ProjectionD11Device72_right 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem w17ProjectionD11Device72_right_2 : pluckerChunk 41 11 11 4 52 0 6 cML_w17ProjectionD11Device72_right rIL_w17ProjectionD11Device72_right 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem w17ProjectionD11Device72_right : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device72_right root_w17ProjectionD11Device72_right cm_w17ProjectionD11Device72_right rl_w17ProjectionD11Device72_right
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device72_right_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device72_right_1]
  exact w17ProjectionD11Device72_right_2
private def cML_w17ProjectionD11Device72_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_w17ProjectionD11Device72_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_w17ProjectionD11Device72_left : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_w17ProjectionD11Device72_left : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device72_left : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_w17ProjectionD11Device72_left := by decide +kernel
private theorem rl_w17ProjectionD11Device72_left : buildRInf 0 40 200 1 = rIL_w17ProjectionD11Device72_left := by decide +kernel
private theorem w17ProjectionD11Device72_left_0 : pluckerChunk 41 11 11 4 52 0 6 cML_w17ProjectionD11Device72_left rIL_w17ProjectionD11Device72_left 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem w17ProjectionD11Device72_left_1 : pluckerChunk 41 11 11 4 52 0 6 cML_w17ProjectionD11Device72_left rIL_w17ProjectionD11Device72_left 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem w17ProjectionD11Device72_left_2 : pluckerChunk 41 11 11 4 52 0 6 cML_w17ProjectionD11Device72_left rIL_w17ProjectionD11Device72_left 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem w17ProjectionD11Device72_left : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device72_left root_w17ProjectionD11Device72_left cm_w17ProjectionD11Device72_left rl_w17ProjectionD11Device72_left
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device72_left_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device72_left_1]
  exact w17ProjectionD11Device72_left_2
theorem w17ProjectionD11Device72_ok : proved 2751 2900 w17ProjectionD11Device72 := by
  change skewCheck 2751 2900 354 0 ⟨30,41,11,11,4,0,166⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device72_count w17ProjectionD11Device72_rank w17ProjectionD11Device72_left w17ProjectionD11Device72_right (by decide +kernel)

def w17ProjectionD11Device73 : Device := ⟨⟨54,74,21,21,8,14,260⟩, 354, 0⟩
private theorem w17ProjectionD11Device73_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem w17ProjectionD11Device73_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem w17ProjectionD11Device73_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem w17ProjectionD11Device73_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD11Device73_rank_0]
  exact w17ProjectionD11Device73_rank_1
private def cML_w17ProjectionD11Device73_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device73_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_w17ProjectionD11Device73_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device73_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device73_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w17ProjectionD11Device73_right := by decide +kernel
private theorem rl_w17ProjectionD11Device73_right : buildRInf 14 126 200 1 = rIL_w17ProjectionD11Device73_right := by decide +kernel
private theorem w17ProjectionD11Device73_right_0 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device73_right rIL_w17ProjectionD11Device73_right 126 26 90 0 0 = (76453, 1344513) := by decide +kernel
private theorem w17ProjectionD11Device73_right_1 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device73_right rIL_w17ProjectionD11Device73_right 126 26 64 76453 1344513 = (173485, 4566576) := by decide +kernel
private theorem w17ProjectionD11Device73_right_2 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device73_right rIL_w17ProjectionD11Device73_right 126 26 38 173485 4566576 = (191461, 5546578) := by decide +kernel
private theorem w17ProjectionD11Device73_right_3 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device73_right rIL_w17ProjectionD11Device73_right 126 26 12 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem w17ProjectionD11Device73_right_4 : pluckerChunk 74 21 21 8 95 14 11 cML_w17ProjectionD11Device73_right rIL_w17ProjectionD11Device73_right 126 12 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem w17ProjectionD11Device73_right : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device73_right root_w17ProjectionD11Device73_right cm_w17ProjectionD11Device73_right rl_w17ProjectionD11Device73_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_right_3]
  exact w17ProjectionD11Device73_right_4
private def cML_w17ProjectionD11Device73_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w17ProjectionD11Device73_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w17ProjectionD11Device73_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w17ProjectionD11Device73_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w17ProjectionD11Device73_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w17ProjectionD11Device73_left := by decide +kernel
private theorem rl_w17ProjectionD11Device73_left : buildRInf 0 126 200 1 = rIL_w17ProjectionD11Device73_left := by decide +kernel
private theorem w17ProjectionD11Device73_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device73_left rIL_w17ProjectionD11Device73_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem w17ProjectionD11Device73_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device73_left rIL_w17ProjectionD11Device73_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem w17ProjectionD11Device73_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device73_left rIL_w17ProjectionD11Device73_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem w17ProjectionD11Device73_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device73_left rIL_w17ProjectionD11Device73_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem w17ProjectionD11Device73_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_w17ProjectionD11Device73_left rIL_w17ProjectionD11Device73_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem w17ProjectionD11Device73_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device73_left root_w17ProjectionD11Device73_left cm_w17ProjectionD11Device73_left rl_w17ProjectionD11Device73_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device73_left_3]
  exact w17ProjectionD11Device73_left_4
theorem w17ProjectionD11Device73_ok : proved 2751 2900 w17ProjectionD11Device73 := by
  change skewCheck 2751 2900 354 0 ⟨54,74,21,21,8,14,260⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device73_count w17ProjectionD11Device73_rank w17ProjectionD11Device73_left w17ProjectionD11Device73_right (by decide +kernel)

def w17ProjectionD11Device74 : Device := ⟨⟨43,59,17,17,6,2,61⟩, 354, 0⟩
private theorem w17ProjectionD11Device74_count : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem w17ProjectionD11Device74_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem w17ProjectionD11Device74_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device74_rank_0
private def cML_w17ProjectionD11Device74_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w17ProjectionD11Device74_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_w17ProjectionD11Device74_right : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w17ProjectionD11Device74_right : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device74_right : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w17ProjectionD11Device74_right := by decide +kernel
private theorem rl_w17ProjectionD11Device74_right : buildRInf 2 84 200 1 = rIL_w17ProjectionD11Device74_right := by decide +kernel
private theorem w17ProjectionD11Device74_right_0 : pluckerChunk 59 17 17 6 76 2 9 cML_w17ProjectionD11Device74_right rIL_w17ProjectionD11Device74_right 84 26 67 0 0 = (58836, 366903) := by decide +kernel
private theorem w17ProjectionD11Device74_right_1 : pluckerChunk 59 17 17 6 76 2 9 cML_w17ProjectionD11Device74_right rIL_w17ProjectionD11Device74_right 84 26 41 58836 366903 = (117409, 1692228) := by decide +kernel
private theorem w17ProjectionD11Device74_right_2 : pluckerChunk 59 17 17 6 76 2 9 cML_w17ProjectionD11Device74_right rIL_w17ProjectionD11Device74_right 84 26 15 117409 1692228 = (125992, 2061644) := by decide +kernel
private theorem w17ProjectionD11Device74_right_3 : pluckerChunk 59 17 17 6 76 2 9 cML_w17ProjectionD11Device74_right rIL_w17ProjectionD11Device74_right 84 15 0 125992 2061644 = (125992, 2061644) := by decide +kernel
private theorem w17ProjectionD11Device74_right : pluckerUGFast 59 17 17 6 76 2 = (125992, 2061644) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device74_right root_w17ProjectionD11Device74_right cm_w17ProjectionD11Device74_right rl_w17ProjectionD11Device74_right
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device74_right_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device74_right_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device74_right_2]
  exact w17ProjectionD11Device74_right_3
private def cML_w17ProjectionD11Device74_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w17ProjectionD11Device74_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w17ProjectionD11Device74_left : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w17ProjectionD11Device74_left : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device74_left : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w17ProjectionD11Device74_left := by decide +kernel
private theorem rl_w17ProjectionD11Device74_left : buildRInf 0 84 200 1 = rIL_w17ProjectionD11Device74_left := by decide +kernel
private theorem w17ProjectionD11Device74_left_0 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device74_left rIL_w17ProjectionD11Device74_left 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem w17ProjectionD11Device74_left_1 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device74_left rIL_w17ProjectionD11Device74_left 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem w17ProjectionD11Device74_left_2 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device74_left rIL_w17ProjectionD11Device74_left 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem w17ProjectionD11Device74_left_3 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device74_left rIL_w17ProjectionD11Device74_left 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem w17ProjectionD11Device74_left : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device74_left root_w17ProjectionD11Device74_left cm_w17ProjectionD11Device74_left rl_w17ProjectionD11Device74_left
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device74_left_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device74_left_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device74_left_2]
  exact w17ProjectionD11Device74_left_3
theorem w17ProjectionD11Device74_ok : proved 2751 2900 w17ProjectionD11Device74 := by
  change skewCheck 2751 2900 354 0 ⟨43,59,17,17,6,2,61⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device74_count w17ProjectionD11Device74_rank w17ProjectionD11Device74_left w17ProjectionD11Device74_right (by decide +kernel)

def w17ProjectionD11Device75 : Device := ⟨⟨46,63,18,18,7,8,176⟩, 354, 0⟩
private theorem w17ProjectionD11Device75_count : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem w17ProjectionD11Device75_rank_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem w17ProjectionD11Device75_rank : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device75_rank_0
private def cML_w17ProjectionD11Device75_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device75_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88]
private theorem cMF_w17ProjectionD11Device75_right : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device75_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device75_right : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w17ProjectionD11Device75_right := by decide +kernel
private theorem rl_w17ProjectionD11Device75_right : buildRInf 8 96 200 1 = rIL_w17ProjectionD11Device75_right := by decide +kernel
private theorem w17ProjectionD11Device75_right_0 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device75_right rIL_w17ProjectionD11Device75_right 96 26 73 0 0 = (60239, 745960) := by decide +kernel
private theorem w17ProjectionD11Device75_right_1 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device75_right rIL_w17ProjectionD11Device75_right 96 26 47 60239 745960 = (119077, 2466588) := by decide +kernel
private theorem w17ProjectionD11Device75_right_2 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device75_right rIL_w17ProjectionD11Device75_right 96 26 21 119077 2466588 = (124793, 2747711) := by decide +kernel
private theorem w17ProjectionD11Device75_right_3 : pluckerChunk 63 18 18 7 81 8 9 cML_w17ProjectionD11Device75_right rIL_w17ProjectionD11Device75_right 96 21 0 124793 2747711 = (124793, 2747711) := by decide +kernel
private theorem w17ProjectionD11Device75_right : pluckerUGFast 63 18 18 7 81 8 = (124793, 2747711) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device75_right root_w17ProjectionD11Device75_right cm_w17ProjectionD11Device75_right rl_w17ProjectionD11Device75_right
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device75_right_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device75_right_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device75_right_2]
  exact w17ProjectionD11Device75_right_3
private def cML_w17ProjectionD11Device75_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w17ProjectionD11Device75_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w17ProjectionD11Device75_left : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w17ProjectionD11Device75_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device75_left : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w17ProjectionD11Device75_left := by decide +kernel
private theorem rl_w17ProjectionD11Device75_left : buildRInf 0 96 200 1 = rIL_w17ProjectionD11Device75_left := by decide +kernel
private theorem w17ProjectionD11Device75_left_0 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device75_left rIL_w17ProjectionD11Device75_left 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem w17ProjectionD11Device75_left_1 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device75_left rIL_w17ProjectionD11Device75_left 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem w17ProjectionD11Device75_left_2 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device75_left rIL_w17ProjectionD11Device75_left 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem w17ProjectionD11Device75_left_3 : pluckerChunk 63 18 18 7 81 0 9 cML_w17ProjectionD11Device75_left rIL_w17ProjectionD11Device75_left 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
private theorem w17ProjectionD11Device75_left : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device75_left root_w17ProjectionD11Device75_left cm_w17ProjectionD11Device75_left rl_w17ProjectionD11Device75_left
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device75_left_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device75_left_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device75_left_2]
  exact w17ProjectionD11Device75_left_3
theorem w17ProjectionD11Device75_ok : proved 2751 2900 w17ProjectionD11Device75 := by
  change skewCheck 2751 2900 354 0 ⟨46,63,18,18,7,8,176⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device75_count w17ProjectionD11Device75_rank w17ProjectionD11Device75_left w17ProjectionD11Device75_right (by decide +kernel)

def w17ProjectionD11Device76 : Device := ⟨⟨33,45,13,13,5,1,114⟩, 354, 0⟩
private theorem w17ProjectionD11Device76_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem w17ProjectionD11Device76_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem w17ProjectionD11Device76_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device76_rank_0
private def cML_w17ProjectionD11Device76_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w17ProjectionD11Device76_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_w17ProjectionD11Device76_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w17ProjectionD11Device76_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device76_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w17ProjectionD11Device76_right := by decide +kernel
private theorem rl_w17ProjectionD11Device76_right : buildRInf 1 54 200 1 = rIL_w17ProjectionD11Device76_right := by decide +kernel
private theorem w17ProjectionD11Device76_right_0 : pluckerChunk 45 13 13 5 58 1 7 cML_w17ProjectionD11Device76_right rIL_w17ProjectionD11Device76_right 54 26 45 0 0 = (31878, 196574) := by decide +kernel
private theorem w17ProjectionD11Device76_right_1 : pluckerChunk 45 13 13 5 58 1 7 cML_w17ProjectionD11Device76_right rIL_w17ProjectionD11Device76_right 54 26 19 31878 196574 = (49640, 598663) := by decide +kernel
private theorem w17ProjectionD11Device76_right_2 : pluckerChunk 45 13 13 5 58 1 7 cML_w17ProjectionD11Device76_right rIL_w17ProjectionD11Device76_right 54 19 0 49640 598663 = (49719, 601944) := by decide +kernel
private theorem w17ProjectionD11Device76_right : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device76_right root_w17ProjectionD11Device76_right cm_w17ProjectionD11Device76_right rl_w17ProjectionD11Device76_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device76_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device76_right_1]
  exact w17ProjectionD11Device76_right_2
private def cML_w17ProjectionD11Device76_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w17ProjectionD11Device76_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w17ProjectionD11Device76_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w17ProjectionD11Device76_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w17ProjectionD11Device76_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w17ProjectionD11Device76_left := by decide +kernel
private theorem rl_w17ProjectionD11Device76_left : buildRInf 0 54 200 1 = rIL_w17ProjectionD11Device76_left := by decide +kernel
private theorem w17ProjectionD11Device76_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_w17ProjectionD11Device76_left rIL_w17ProjectionD11Device76_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem w17ProjectionD11Device76_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_w17ProjectionD11Device76_left rIL_w17ProjectionD11Device76_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem w17ProjectionD11Device76_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_w17ProjectionD11Device76_left rIL_w17ProjectionD11Device76_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem w17ProjectionD11Device76_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device76_left root_w17ProjectionD11Device76_left cm_w17ProjectionD11Device76_left rl_w17ProjectionD11Device76_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device76_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device76_left_1]
  exact w17ProjectionD11Device76_left_2
theorem w17ProjectionD11Device76_ok : proved 2751 2900 w17ProjectionD11Device76 := by
  change skewCheck 2751 2900 354 0 ⟨33,45,13,13,5,1,114⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device76_count w17ProjectionD11Device76_rank w17ProjectionD11Device76_left w17ProjectionD11Device76_right (by decide +kernel)

def w17ProjectionD11Device77 : Device := ⟨⟨31,43,12,12,4,0,118⟩, 354, 0⟩
private theorem w17ProjectionD11Device77_count : triStatsFast 43 12 12 4 = (1710, 41700, 12530) := by decide +kernel
private theorem w17ProjectionD11Device77_rank_0 : triRankChunk 31 12 12 4 44 0 0 = 15730 := by decide +kernel
private theorem w17ProjectionD11Device77_rank : triRankFastB 31 43 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device77_rank_0
private def cML_w17ProjectionD11Device77_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD11Device77_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device77_right : cFastB 12 12 4 55 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD11Device77_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device77_right : buildCMid 12 12 4 55 (nmin (43 + 1) 12) 0 = cML_w17ProjectionD11Device77_right := by decide +kernel
private theorem rl_w17ProjectionD11Device77_right : buildRInf 0 45 200 1 = rIL_w17ProjectionD11Device77_right := by decide +kernel
private theorem w17ProjectionD11Device77_right_0 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device77_right rIL_w17ProjectionD11Device77_right 45 26 41 0 0 = (27323, 140045) := by decide +kernel
private theorem w17ProjectionD11Device77_right_1 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device77_right rIL_w17ProjectionD11Device77_right 45 26 15 27323 140045 = (41550, 445723) := by decide +kernel
private theorem w17ProjectionD11Device77_right_2 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device77_right rIL_w17ProjectionD11Device77_right 45 15 0 41550 445723 = (41592, 447415) := by decide +kernel
private theorem w17ProjectionD11Device77_right : pluckerUGFast 43 12 12 4 55 0 = (41592, 447415) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device77_right root_w17ProjectionD11Device77_right cm_w17ProjectionD11Device77_right rl_w17ProjectionD11Device77_right
  rw [show 12 + 55 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device77_right_0]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device77_right_1]
  exact w17ProjectionD11Device77_right_2
private def cML_w17ProjectionD11Device77_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD11Device77_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD11Device77_left : cFastB 12 12 4 55 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD11Device77_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD11Device77_left : buildCMid 12 12 4 55 (nmin (43 + 1) 12) 0 = cML_w17ProjectionD11Device77_left := by decide +kernel
private theorem rl_w17ProjectionD11Device77_left : buildRInf 0 45 200 1 = rIL_w17ProjectionD11Device77_left := by decide +kernel
private theorem w17ProjectionD11Device77_left_0 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device77_left rIL_w17ProjectionD11Device77_left 45 26 41 0 0 = (27323, 140045) := by decide +kernel
private theorem w17ProjectionD11Device77_left_1 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device77_left rIL_w17ProjectionD11Device77_left 45 26 15 27323 140045 = (41550, 445723) := by decide +kernel
private theorem w17ProjectionD11Device77_left_2 : pluckerChunk 43 12 12 4 55 0 6 cML_w17ProjectionD11Device77_left rIL_w17ProjectionD11Device77_left 45 15 0 41550 445723 = (41592, 447415) := by decide +kernel
private theorem w17ProjectionD11Device77_left : pluckerUGFast 43 12 12 4 55 0 = (41592, 447415) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device77_left root_w17ProjectionD11Device77_left cm_w17ProjectionD11Device77_left rl_w17ProjectionD11Device77_left
  rw [show 12 + 55 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device77_left_0]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device77_left_1]
  exact w17ProjectionD11Device77_left_2
theorem w17ProjectionD11Device77_ok : proved 2751 2900 w17ProjectionD11Device77 := by
  change skewCheck 2751 2900 354 0 ⟨31,43,12,12,4,0,118⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device77_count w17ProjectionD11Device77_rank w17ProjectionD11Device77_left w17ProjectionD11Device77_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD11Device78 : Device := ⟨⟨43,59,17,17,6,5,140⟩, 319, 0⟩
private theorem w17ProjectionD11Device78_count : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem w17ProjectionD11Device78_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem w17ProjectionD11Device78_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD11Device78_rank_0
private def cML_w17ProjectionD11Device78_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w17ProjectionD11Device78_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_w17ProjectionD11Device78_right : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w17ProjectionD11Device78_right : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device78_right : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w17ProjectionD11Device78_right := by decide +kernel
private theorem rl_w17ProjectionD11Device78_right : buildRInf 5 84 200 1 = rIL_w17ProjectionD11Device78_right := by decide +kernel
private theorem w17ProjectionD11Device78_right_0 : pluckerChunk 59 17 17 6 76 5 9 cML_w17ProjectionD11Device78_right rIL_w17ProjectionD11Device78_right 84 26 67 0 0 = (54416, 524182) := by decide +kernel
private theorem w17ProjectionD11Device78_right_1 : pluckerChunk 59 17 17 6 76 5 9 cML_w17ProjectionD11Device78_right rIL_w17ProjectionD11Device78_right 84 26 41 54416 524182 = (103296, 1832944) := by decide +kernel
private theorem w17ProjectionD11Device78_right_2 : pluckerChunk 59 17 17 6 76 5 9 cML_w17ProjectionD11Device78_right rIL_w17ProjectionD11Device78_right 84 26 15 103296 1832944 = (107322, 2020042) := by decide +kernel
private theorem w17ProjectionD11Device78_right_3 : pluckerChunk 59 17 17 6 76 5 9 cML_w17ProjectionD11Device78_right rIL_w17ProjectionD11Device78_right 84 15 0 107322 2020042 = (107322, 2020042) := by decide +kernel
private theorem w17ProjectionD11Device78_right : pluckerUGFast 59 17 17 6 76 5 = (107322, 2020042) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device78_right root_w17ProjectionD11Device78_right cm_w17ProjectionD11Device78_right rl_w17ProjectionD11Device78_right
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device78_right_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device78_right_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device78_right_2]
  exact w17ProjectionD11Device78_right_3
private def cML_w17ProjectionD11Device78_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w17ProjectionD11Device78_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w17ProjectionD11Device78_left : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w17ProjectionD11Device78_left : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w17ProjectionD11Device78_left : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w17ProjectionD11Device78_left := by decide +kernel
private theorem rl_w17ProjectionD11Device78_left : buildRInf 0 84 200 1 = rIL_w17ProjectionD11Device78_left := by decide +kernel
private theorem w17ProjectionD11Device78_left_0 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device78_left rIL_w17ProjectionD11Device78_left 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem w17ProjectionD11Device78_left_1 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device78_left rIL_w17ProjectionD11Device78_left 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem w17ProjectionD11Device78_left_2 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device78_left rIL_w17ProjectionD11Device78_left 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem w17ProjectionD11Device78_left_3 : pluckerChunk 59 17 17 6 76 0 9 cML_w17ProjectionD11Device78_left rIL_w17ProjectionD11Device78_left 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem w17ProjectionD11Device78_left : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD11Device78_left root_w17ProjectionD11Device78_left cm_w17ProjectionD11Device78_left rl_w17ProjectionD11Device78_left
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device78_left_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device78_left_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD11Device78_left_2]
  exact w17ProjectionD11Device78_left_3
theorem w17ProjectionD11Device78_ok : proved 2751 2900 w17ProjectionD11Device78 := by
  change skewCheck 2751 2900 319 0 ⟨43,59,17,17,6,5,140⟩ = true
  exact skewCheck_of_vals w17ProjectionD11Device78_count w17ProjectionD11Device78_rank w17ProjectionD11Device78_left w17ProjectionD11Device78_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece11
